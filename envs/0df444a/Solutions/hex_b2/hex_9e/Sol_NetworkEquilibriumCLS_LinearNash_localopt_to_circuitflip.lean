-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.localopt_to_circuitflip
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:23:39.542963+00:00
-- url     : https://prove2.me/submissions/907264ef-b593-401d-b8b4-ccf5dc0b8014

import Theorems.hex_53.hex_34.Thm_NetworkEquilibriumCLS_LinearNash_FlipEmbed_core
import Theorems.hex_a0.hex_c3.Thm_NetworkEquilibriumCLS_LinearNash_FlipEmbed_construction
import Definitions.hex_11.hex_b0.Def_ConstrSOSP_LocalOpt
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FlipEmbed ConstrSOSP

theorem MH_bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = (if b then 1 else 0) + 2 * bitsVal l := rfl

theorem MH_testBit_bitsVal (l : List Bool) : ∀ i (hi : i < l.length), (bitsVal l).testBit i = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b l ih =>
    intro i hi
    rw [MH_bitsVal_cons]
    have hb : (if b then 1 else 0) + 2 * bitsVal l = Nat.bit b (bitsVal l) := by
      cases b <;> simp [Nat.bit] <;> ring
    rw [hb]
    cases i with
    | zero => simp
    | succ i => rw [Nat.testBit_bit_succ]; simp only [List.getElem_cons_succ]; exact ih i (by simp at hi; omega)

theorem MH_nodeBits_nodeOf (l : List Bool) : nodeBits l.length (nodeOf l) = l := by
  apply List.ext_getElem
  · simp [nodeBits]
  · intro i h1 h2
    simp only [nodeBits, List.getElem_ofFn]
    have : nodeOf l - 1 = bitsVal l := by unfold nodeOf bitsVal; omega
    rw [this]; exact MH_testBit_bitsVal l i h2

theorem MH_eval_length (C : Circuit) (x : List Bool) : (C.eval x).length = C.outs.length := by
  simp [Circuit.eval]

theorem MH_flipBit_length (s : List Bool) (j : ℕ) : (flipBit s j).length = s.length := by
  simp [flipBit]

theorem solution : CardinalMatching.SearchReduces ConstrSOSP.LocalOpt circuitFlipSearch := by
  obtain ⟨f, h, hf, hh, H⟩ := construction
  refine ⟨f, h, hf, hh, ?_⟩
  rintro x ⟨p, g, hp, hg, hn, rfl⟩
  obtain ⟨⟨C, hC, hfx⟩, hall, hdec⟩ := H p g hp hg hn
  refine ⟨⟨C, hC, hfx⟩, ?_⟩
  rintro t ⟨C', hC', hx', htl, hopt⟩
  obtain ⟨hCn, hV⟩ := hall C' hx'
  have htl' : t.length = 2 * p.n + 1 := by rw [htl, hCn]
  rw [hdec _ t htl']
  have hpo : p.outs.length = p.n := hp.2.1
  have hgo : g.outs.length = p.n := by rw [hg.2.1, hn]
  have hP : ∀ y, bitsVal (p.eval y) < 2 ^ p.n := by
    intro y
    have := MH_eval_length p y
    rw [← hpo, ← this]
    clear this
    induction (p.eval y) with
    | nil => simp [bitsVal]
    | cons b l ih => rw [MH_bitsVal_cons, List.length_cons, pow_succ]; split_ifs <;> omega
  have hG : ∀ y, (g.eval y).length = p.n := by intro y; rw [MH_eval_length, hgo]
  have key := core (n := p.n) (P := fun y => bitsVal (p.eval y)) (G := g.eval) hP hG t htl' (by
    intro j hj
    rw [← hV _ (by rw [MH_flipBit_length, htl']), ← hV t htl']
    exact hopt j (by omega))
  have hul : (uL p.n t).length = p.n := by simp [uL]
  refine ⟨p, g, hp, hg, hn, rfl, hul, ?_⟩
  simp only [Circuit.app]
  have e1 : nodeBits p.n (nodeOf (uL p.n t)) = uL p.n t := by
    have := MH_nodeBits_nodeOf (uL p.n t); rwa [hul] at this
  have e2 : nodeBits g.n (nodeOf (uL p.n t)) = uL p.n t := by rw [← hn]; exact e1
  have e3 : nodeBits p.n (nodeOf (g.eval (uL p.n t))) = g.eval (uL p.n t) := by
    have := MH_nodeBits_nodeOf (g.eval (uL p.n t)); rwa [hG] at this
  rw [e1, e2, e3]
  unfold nodeOf
  show 1 + bitsVal _ ≤ 1 + bitsVal _
  omega
