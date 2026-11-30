-- Prove2me | solution 1 for SPGT.S58.appearance_strip
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:12.133023+00:00
-- url     : https://prove2.me/submissions/8e3736ba-1038-4f93-9edd-cfd7bebe639f

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem COORD_chain_zip {α : Type*} (R : α → α → Prop) : ∀ l : List α, l.IsChain R → ∀ x ∈ l.zip l.tail, R x.1 x.2
  | [], _, x, hx => by simp at hx
  | [_], _, x, hx => by simp at hx
  | a :: b :: t, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact COORD_chain_zip R (b :: t) h.2 x hx

theorem COORD_cyc_adj {α : Type*} (R : α → α → Prop) (c : List α) (hc : c ≠ [])
    (h : (c ++ c.take 1).IsChain R) : ∀ x ∈ c.zip (c.tail ++ c.take 1), R x.1 x.2 := by
  intro x hx
  apply COORD_chain_zip R _ h
  have hl : c.length = (c.tail ++ c.take 1).length := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hc; simp
  have : (c ++ c.take 1).tail = (c.tail ++ c.take 1) ++ [] := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hc; simp
  rw [this, List.zip_append hl]
  exact List.mem_append_left _ hx

theorem COORD_cyc_sum {α M : Type*} [AddCommMonoid M] (f : α → M) (c : List α) :
    ((c.zip (c.tail ++ c.take 1)).map (fun x => f x.1 + f x.2)).sum = 2 • (c.map f).sum := by
  rcases c with _ | ⟨a, t⟩
  · simp
  have hl : (a :: t).length = ((a :: t).tail ++ (a :: t).take 1).length := by simp
  rw [List.sum_map_add]
  have h1 : (List.map (fun x => f x.1) ((a :: t).zip ((a :: t).tail ++ (a :: t).take 1))) = (a :: t).map f := by
    have := congrArg (List.map f) (List.map_fst_zip hl.le)
    simpa [List.map_map, Function.comp_def] using this
  have h2 : (List.map (fun x => f x.2) ((a :: t).zip ((a :: t).tail ++ (a :: t).take 1))) = (t ++ [a]).map f := by
    have := congrArg (List.map f) (List.map_snd_zip hl.ge)
    simpa [List.map_map, Function.comp_def] using this
  rw [h1, h2, two_nsmul]
  congr 1
  simp [add_comm]

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) :
    IsStripSystem J G (fun u v => appS R u v) (appN J R) ∧
      IsChoiceOfRungs J G (fun u v => appS R u v) (appN J R) R := by
  obtain ⟨h1, h2, h3, h4, col, hcol⟩ := hR
  have memN : ∀ u v, J.Adj u v → ∀ z ∈ R u v, (z ∈ appN J R u ↔ (R u v).head? = some z) := by
    intro u v huv z hz
    constructor
    · rintro ⟨w, huw, hh⟩
      by_cases hvw : v = w
      · subst hvw; exact hh
      · exfalso
        have hne : s(u, v) ≠ s(u, w) := by
          intro he
          rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
          · exact hvw h
          · exact huw.ne h
        exact h2 u v u w huv huw hne z hz (List.mem_of_head? hh)
    · intro hh; exact ⟨v, huv, hh⟩
  have memN' : ∀ u v, J.Adj u v → ∀ z ∈ R u v, (z ∈ appN J R v ↔ (R u v).getLast? = some z) := by
    intro u v huv z hz
    have hz' : z ∈ R v u := by rw [(h1 u v huv).2]; exact List.mem_reverse.mpr hz
    rw [memN v u huv.symm z hz', (h1 u v huv).2, List.head?_reverse]
  have rung : ∀ u v, J.Adj u v → IsRung G (fun u v => appS R u v) (appN J R) u v (R u v) := by
    intro u v huv
    exact ⟨(h1 u v huv).1, fun z hz => hz, fun z hz => memN u v huv z hz,
      fun z hz => memN' u v huv z hz⟩
  have choice : IsChoiceOfRungs J G (fun u v => appS R u v) (appN J R) R :=
    fun u v huv => ⟨rung u v huv, (h1 u v huv).2⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, choice⟩
  · intro u v huv
    ext z
    simp only [appS, Set.mem_ofPred_eq]
    rw [(h1 v u huv.symm).2, List.mem_reverse]
  · intro u v w x huv hwx hne
    exact Set.disjoint_left.mpr fun y hy hy' => h2 u v w x huv hwx hne y hy hy'
  · rintro u z ⟨w, huw, hh⟩
    exact ⟨w, huw, List.mem_of_head? hh⟩
  · intro u v huv z hz
    exact ⟨R u v, rung u v huv, hz⟩
  · intro u v w x huv hwx a b c d y hy z hz
    exact h3 u v w x huv hwx a b c d y hy z hz
  · intro u v w huv huw hvw y hy z hz
    rw [h4 u v w huv huw hvw y hy z hz, memN u v huv y hy, memN u w huw z hz]
  · refine ⟨R, fun u v huv => ⟨rung u v huv, (h1 u v huv).2⟩, ?_⟩
    intro cl hcl
    obtain ⟨h3c, -, hch⟩ := hcl
    have hne : cl ≠ [] := by
      intro h; rw [h] at h3c; simp at h3c
    have hadj := COORD_cyc_adj J.Adj cl hne hch
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast [Nat.cast_list_sum, List.map_map]
    have hpt : ∀ x ∈ cl.zip (cl.tail ++ cl.take 1),
        ((Nat.cast ∘ fun x : W × W => (R x.1 x.2).length - 1) x : ZMod 2) =
          (col x.1 + col x.2) + (-1) := by
      intro x hx
      have hxa := hadj x hx
      have hpos : 1 ≤ (R x.1 x.2).length :=
        List.length_pos_iff.mpr (h1 x.1 x.2 hxa).1.1
      simp only [Function.comp_apply]
      rw [Nat.cast_sub hpos, hcol x.1 x.2 hxa]
      push_cast; ring
    rw [List.map_congr_left hpt, List.sum_map_add, COORD_cyc_sum col cl]
    have hlen : (cl.zip (cl.tail ++ cl.take 1)).length = cl.length := by
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne; simp
    rw [List.map_const', List.sum_replicate, hlen]
    have h2z : (2 : ℕ) • (List.map col cl).sum = 0 := by
      rw [two_nsmul]; exact CharTwo.add_self_eq_zero _
    rw [h2z, zero_add, nsmul_eq_mul, mul_neg, mul_one, ZMod.neg_eq_self_mod_two]
