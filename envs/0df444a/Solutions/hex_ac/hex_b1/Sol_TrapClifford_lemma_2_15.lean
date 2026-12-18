-- Prove2me | solution 1 for TrapClifford.lemma_2_15
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T23:17:09.676078+00:00
-- url     : https://prove2.me/submissions/d810f42b-1dd9-4cef-a0a3-d1254ab168e4

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

open TrapClifford

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace L215

/-! ### Word-RAM: memory cells hold either short words or untouched input words -/

lemma step_inv (P : Program) (w r : ℕ) (x : List ℕ) (s : RAMState)
    (hreg : ∀ i, s.reg i < 2 ^ w + 2) (hmem : ∀ i, s.mem i < 2 ^ w + 2 ∨ s.mem i = x.getD i 0) :
    (∀ i, (s.step P w r).reg i < 2 ^ w + 2) ∧
      ∀ i, (s.step P w r).mem i < 2 ^ w + 2 ∨ (s.step P w r).mem i = x.getD i 0 := by
  have hpos : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
  have hmod : ∀ n, n % 2 ^ w < 2 ^ w + 2 := fun n => by have := Nat.mod_lt n hpos; omega
  unfold RAMState.step
  by_cases hh : s.halted = true
  · simp only [hh, if_true]; exact ⟨hreg, hmem⟩
  · simp only [hh, Bool.false_eq_true, if_false]
    rcases hP : P[s.pc]? with _ | ins
    · exact ⟨hreg, hmem⟩
    · cases ins with
      | const d v =>
        refine ⟨fun i => ?_, hmem⟩
        simp only [Function.update_apply]; split_ifs
        · exact hmod _
        · exact hreg i
      | add d a b =>
        refine ⟨fun i => ?_, hmem⟩
        simp only [Function.update_apply]; split_ifs
        · exact hmod _
        · exact hreg i
      | sub d a b =>
        refine ⟨fun i => ?_, hmem⟩
        simp only [Function.update_apply]; split_ifs
        · exact hmod _
        · exact hreg i
      | mul d a b =>
        refine ⟨fun i => ?_, hmem⟩
        simp only [Function.update_apply]; split_ifs
        · exact hmod _
        · exact hreg i
      | div d a b =>
        refine ⟨fun i => ?_, hmem⟩
        simp only [Function.update_apply]; split_ifs
        · exact hmod _
        · exact hreg i
      | lt d a b =>
        refine ⟨fun i => ?_, hmem⟩
        simp only [Function.update_apply]
        split_ifs
        · omega
        · omega
        · exact hreg i
      | load d a =>
        refine ⟨fun i => ?_, hmem⟩
        simp only [Function.update_apply]; split_ifs
        · exact hmod _
        · exact hreg i
      | store a v =>
        refine ⟨hreg, fun i => ?_⟩
        simp only [Function.update_apply]; split_ifs
        · exact Or.inl (hreg v)
        · exact hmem i
      | rand d =>
        refine ⟨fun i => ?_, hmem⟩
        simp only [Function.update_apply]; split_ifs
        · exact hmod _
        · exact hreg i
      | jz c t =>
        by_cases hc : s.reg c = 0
        · simp only [hc, if_true]; exact ⟨hreg, hmem⟩
        · simp only [hc, if_false]; exact ⟨hreg, hmem⟩
      | halt => exact ⟨hreg, hmem⟩

lemma run_inv (P : Program) (w : ℕ) (tape : ℕ → ℕ) (x : List ℕ) (t : ℕ) :
    (∀ i, (run P w tape x t).reg i < 2 ^ w + 2) ∧
      ∀ i, (run P w tape x t).mem i < 2 ^ w + 2 ∨ (run P w tape x t).mem i = x.getD i 0 := by
  induction t with
  | zero =>
    refine ⟨fun i => ?_, fun i => Or.inr rfl⟩
    simp only [run, RAMState.init]; positivity
  | succ t ih => exact step_inv P w _ x _ ih.1 ih.2

/-- A long word in the output of a run is a word of the input. -/
lemma output_long_word (P : Program) (w : ℕ) (tape : ℕ → ℕ) (x : List ℕ) (t : ℕ) (W : ℕ)
    (hW : W ∈ (run P w tape x t).output) (hlong : 2 ^ w + 2 ≤ W) : W ∈ x := by
  unfold RAMState.output at hW
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hW
  rcases (run_inv P w tape x t).2 ((run P w tape x t).reg 1 + i) with h | h
  · omega
  · rw [h] at hi
    rw [List.getD_eq_getElem?_getD] at hi
    rcases hk : x[(run P w tape x t).reg 1 + i]? with _ | v
    · rw [hk] at hi
      simp only [Option.getD_none] at hi
      rw [← hi] at hlong
      exact absurd hlong (Nat.not_le.mpr (Nat.add_pos_right _ two_pos))
    · rw [hk] at hi; simp only [Option.getD_some] at hi
      rw [← hi]
      exact List.mem_of_getElem? hk

/-! ### Index bounds for constructed circuits -/

section circ

variable {F : Type} [Field F]

/-- The wires read by a gate. -/
def gidx : LGate F → List ℕ
  | .add i j => [i, j]
  | .smul _ i => [i]

/-- Every gate of the construction reads only wires below `next`. -/
def BB (b : Bld F) : Prop := ∀ g ∈ b.gates, ∀ i ∈ gidx g, i < b.next

lemma BB_emit {b : Bld F} (hb : BB b) (g : LGate F) (hg : ∀ i ∈ gidx g, i < b.next) :
    BB (b.emit g).1 ∧ (b.emit g).2 < (b.emit g).1.next ∧ (b.emit g).1.nIn = b.nIn ∧
      (b.emit g).1.gates.length = b.gates.length + 1 := by
  refine ⟨?_, ?_, rfl, by simp [Bld.emit]⟩
  · intro g' hg' i hi
    simp only [Bld.emit, List.mem_append, List.mem_singleton] at hg'
    have hn : (Bld.emit b g).1.next = b.next + 1 := by simp [Bld.emit, Bld.next]; omega
    rw [hn]
    rcases hg' with h | rfl
    · exact Nat.lt_succ_of_lt (hb g' h i hi)
    · exact Nat.lt_succ_of_lt (hg i hi)
  · simp [Bld.emit, Bld.next]

lemma next_emit (b : Bld F) (g : LGate F) : (b.emit g).1.next = b.next + 1 := by
  simp [Bld.emit, Bld.next]; omega

lemma linComb_BB (b : Bld F) (hb : BB b) (hpos : 0 < b.next) (terms : List (F × ℕ))
    (ht : ∀ t ∈ terms, t.2 < b.next) :
    BB (b.linComb terms).1 ∧ (b.linComb terms).2 < (b.linComb terms).1.next ∧
      (b.linComb terms).1.nIn = b.nIn ∧
      (b.linComb terms).1.gates.length ≤ b.gates.length + 2 * terms.length + 1 ∧
      b.gates <+: (b.linComb terms).1.gates := by
  cases terms with
  | nil =>
    obtain ⟨h1, h2, h3, h4⟩ := BB_emit hb (.smul 0 0) (by
      intro i hi; simp [gidx] at hi; subst hi; exact hpos)
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · simp only [Bld.linComb]; rw [h4]; simp
    · simp only [Bld.linComb, Bld.emit]; exact List.prefix_append _ _
  | cons t ts =>
    simp only [Bld.linComb]
    have key : ∀ (rest : List (F × ℕ)) (acc : Bld F × ℕ),
        (∀ t ∈ rest, t.2 < b.next) → BB acc.1 → acc.2 < acc.1.next → acc.1.nIn = b.nIn →
        b.next ≤ acc.1.next → b.gates <+: acc.1.gates →
        let r := rest.foldl (fun (p : Bld F × ℕ) t' =>
            let q := p.1.emit (.smul t'.1 t'.2)
            q.1.emit (.add p.2 q.2)) acc
        BB r.1 ∧ r.2 < r.1.next ∧ r.1.nIn = b.nIn ∧
          r.1.gates.length = acc.1.gates.length + 2 * rest.length ∧ b.gates <+: r.1.gates := by
      intro rest
      induction rest with
      | nil => intro acc _ h1 h2 h3 _ h5; exact ⟨h1, h2, h3, by simp, h5⟩
      | cons t' rest ih =>
        intro acc hr h1 h2 h3 h4 h5
        simp only [List.foldl_cons]
        have ht' : t'.2 < acc.1.next := lt_of_lt_of_le (hr t' (by simp)) h4
        obtain ⟨q1, q2, q3, q4⟩ := BB_emit h1 (.smul t'.1 t'.2) (by
          intro i hi; simp [gidx] at hi; subst hi; exact ht')
        obtain ⟨s1, s2, s3, s4⟩ := BB_emit q1 (.add acc.2 (acc.1.emit (.smul t'.1 t'.2)).2) (by
          intro i hi; simp only [gidx, List.mem_cons, List.mem_nil_iff, or_false] at hi
          rcases hi with rfl | rfl
          · rw [next_emit]; exact Nat.lt_succ_of_lt h2
          · exact q2)
        have := ih _ (fun t ht => hr t (by simp [ht])) s1 s2 (by rw [s3, q3, h3])
          (by rw [next_emit, next_emit]; omega)
          (by
            refine h5.trans ?_
            simp only [Bld.emit]
            exact (List.prefix_append _ _).trans (List.prefix_append _ _))
        simp only at this ⊢
        obtain ⟨a1, a2, a3, a4, a5⟩ := this
        refine ⟨a1, a2, a3, ?_, a5⟩
        rw [a4, s4, q4]; simp; ring
    have ht0 : t.2 < b.next := ht t (by simp)
    obtain ⟨e1, e2, e3, e4⟩ := BB_emit hb (.smul t.1 t.2) (by
      intro i hi; simp [gidx] at hi; subst hi; exact ht0)
    have := key ts (b.emit (.smul t.1 t.2)) (fun t' h => ht t' (by simp [h])) e1 e2 e3
      (by rw [next_emit]; omega) (by simp only [Bld.emit]; exact List.prefix_append _ _)
    simp only at this
    obtain ⟨a1, a2, a3, a4, a5⟩ := this
    refine ⟨a1, a2, a3, ?_, a5⟩
    rw [a4, e4]; simp; ring_nf; omega

lemma linComb_len (b : Bld F) (terms : List (F × ℕ)) :
    (b.linComb terms).1.gates.length = b.gates.length + max 1 (2 * terms.length - 1) := by
  cases terms with
  | nil => simp [Bld.linComb, Bld.emit]
  | cons t ts =>
    simp only [Bld.linComb]
    have key : ∀ (rest : List (F × ℕ)) (acc : Bld F × ℕ),
        (rest.foldl (fun (p : Bld F × ℕ) t' =>
            let q := p.1.emit (.smul t'.1 t'.2)
            q.1.emit (.add p.2 q.2)) acc).1.gates.length = acc.1.gates.length + 2 * rest.length := by
      intro rest
      induction rest with
      | nil => intro acc; simp
      | cons t' rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        simp [Bld.emit]; ring
    rw [key]
    simp [Bld.emit]
    omega

/-- Well-formed circuit: every gate and output reads an existing wire. -/
def WFC (C : LinCircuit F) : Prop :=
  (∀ g ∈ C.gates, ∀ i ∈ gidx g, i < C.nIn + C.gates.length) ∧
    ∀ o ∈ C.outs, o < C.nIn + C.gates.length

lemma dense_spec {a b : ℕ} (A : Matrix (Fin a) (Fin b) F) (hb : 0 < b) :
    (denseCircuit A).nIn = b ∧ (denseCircuit A).gates.length = a * (2 * b - 1) ∧
      WFC (denseCircuit A) ∧ (denseCircuit A).outs.length = a := by
  set step : Bld F × List ℕ → Fin a → Bld F × List ℕ := fun p i =>
    let q := p.1.linComb ((List.finRange b).map fun j => (A i j, (j : ℕ)))
    (q.1, p.2 ++ [q.2]) with hstep
  have hden : denseCircuit A =
      ((List.finRange a).foldl step (⟨b, []⟩, [])).1.finish
        ((List.finRange a).foldl step (⟨b, []⟩, [])).2 := rfl
  have key : ∀ (rows : List (Fin a)) (acc : Bld F × List ℕ),
      BB acc.1 → acc.1.nIn = b → (∀ o ∈ acc.2, o < acc.1.next) →
      BB (rows.foldl step acc).1 ∧ (rows.foldl step acc).1.nIn = b ∧
        (∀ o ∈ (rows.foldl step acc).2, o < (rows.foldl step acc).1.next) ∧
        (rows.foldl step acc).1.gates.length = acc.1.gates.length + rows.length * (2 * b - 1) ∧
        (rows.foldl step acc).2.length = acc.2.length + rows.length := by
    intro rows
    induction rows with
    | nil => intro acc h1 h2 h3; exact ⟨h1, h2, h3, by simp, by simp⟩
    | cons i rows ih =>
      intro acc h1 h2 h3
      simp only [List.foldl_cons]
      have hpos : 0 < acc.1.next := by unfold Bld.next; omega
      obtain ⟨l1, l2, l3, l4, l5⟩ := linComb_BB acc.1 h1 hpos
        ((List.finRange b).map fun j => (A i j, (j : ℕ)))
        (by intro t ht; simp only [List.mem_map, List.mem_finRange, true_and] at ht
            obtain ⟨j, rfl⟩ := ht; unfold Bld.next; simp; omega)
      have hlen := linComb_len acc.1 ((List.finRange b).map fun j => (A i j, (j : ℕ)))
      have := ih (step acc i) l1 (by rw [hstep]; simp only; rw [l3, h2]) (by
        intro o ho
        simp only [hstep, List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · have h := h3 o ho
          obtain ⟨more, hm⟩ := l5
          simp only [hstep, Bld.next] at h ⊢
          rw [l3, ← hm, List.length_append]; omega
        · exact l2)
      obtain ⟨a1, a2, a3, a4, a5⟩ := this
      refine ⟨a1, a2, a3, ?_, ?_⟩
      · rw [a4]
        simp only [hstep, hlen, List.length_map, List.length_finRange, List.length_cons]
        have : max 1 (2 * b - 1) = 2 * b - 1 := by omega
        rw [this]; ring
      · rw [a5]; simp [hstep]; ring
  obtain ⟨k1, k2, k3, k4, k5⟩ := key (List.finRange a) (⟨b, []⟩, [])
    (by intro g hg; simp at hg) rfl (by simp)
  rw [hden]
  refine ⟨k2, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [Bld.finish, k4, List.length_nil, List.length_finRange, zero_add]
  · intro g hg i hi
    exact k1 g hg i hi
  · intro o ho
    exact k3 o ho
  · simp only [Bld.finish, k5, List.length_nil, List.length_finRange, zero_add]

lemma sparse_spec [DecidableEq F] {a b : ℕ} (E : Matrix (Fin a) (Fin b) F) (hb : 0 < b) :
    (sparseCircuit E).nIn = b ∧ (sparseCircuit E).gates.length ≤ a * (2 * b + 1) ∧
      WFC (sparseCircuit E) ∧ (sparseCircuit E).outs.length = a := by
  set step : Bld F × List ℕ → Fin a → Bld F × List ℕ := fun p i =>
    let q := p.1.linComb (((List.finRange b).filter fun j => E i j ≠ 0).map fun j => (E i j, (j : ℕ)))
    (q.1, p.2 ++ [q.2]) with hstep
  have hden : sparseCircuit E =
      ((List.finRange a).foldl step (⟨b, []⟩, [])).1.finish
        ((List.finRange a).foldl step (⟨b, []⟩, [])).2 := rfl
  have key : ∀ (rows : List (Fin a)) (acc : Bld F × List ℕ),
      BB acc.1 → acc.1.nIn = b → (∀ o ∈ acc.2, o < acc.1.next) →
      BB (rows.foldl step acc).1 ∧ (rows.foldl step acc).1.nIn = b ∧
        (∀ o ∈ (rows.foldl step acc).2, o < (rows.foldl step acc).1.next) ∧
        (rows.foldl step acc).1.gates.length ≤ acc.1.gates.length + rows.length * (2 * b + 1) ∧
        (rows.foldl step acc).2.length = acc.2.length + rows.length := by
    intro rows
    induction rows with
    | nil => intro acc h1 h2 h3; exact ⟨h1, h2, h3, by simp, by simp⟩
    | cons i rows ih =>
      intro acc h1 h2 h3
      simp only [List.foldl_cons]
      have hpos : 0 < acc.1.next := by unfold Bld.next; omega
      obtain ⟨l1, l2, l3, l4, l5⟩ := linComb_BB acc.1 h1 hpos
        (((List.finRange b).filter fun j => E i j ≠ 0).map fun j => (E i j, (j : ℕ)))
        (by intro t ht; simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at ht
            obtain ⟨j, _, rfl⟩ := ht; unfold Bld.next; simp; omega)
      have hlen := linComb_len acc.1
        (((List.finRange b).filter fun j => E i j ≠ 0).map fun j => (E i j, (j : ℕ)))
      have hfl : (((List.finRange b).filter fun j => E i j ≠ 0).map
          fun j => (E i j, (j : ℕ))).length ≤ b := by
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      have := ih (step acc i) l1 (by rw [hstep]; simp only; rw [l3, h2]) (by
        intro o ho
        simp only [hstep, List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · have h := h3 o ho
          obtain ⟨more, hm⟩ := l5
          simp only [hstep, Bld.next] at h ⊢
          rw [l3, ← hm, List.length_append]; omega
        · exact l2)
      obtain ⟨a1, a2, a3, a4, a5⟩ := this
      refine ⟨a1, a2, a3, ?_, ?_⟩
      · refine a4.trans ?_
        have : (step acc i).1.gates.length ≤ acc.1.gates.length + (2 * b + 1) := by
          simp only [hstep]; rw [hlen]; omega
        simp only [List.length_cons]
        nlinarith
      · rw [a5]; simp [hstep]; ring
  obtain ⟨k1, k2, k3, k4, k5⟩ := key (List.finRange a) (⟨b, []⟩, [])
    (by intro g hg; simp at hg) rfl (by simp)
  rw [hden]
  refine ⟨k2, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [Bld.finish]
    simpa using k4
  · intro g hg i hi
    exact k1 g hg i hi
  · intro o ho
    exact k3 o ho
  · simp only [Bld.finish, k5, List.length_nil, List.length_finRange, zero_add]

lemma filter_lt_len {d : ℕ} (i : Fin d) :
    ((List.finRange d).filter fun j => decide (i < j)).length = d - 1 - i := by
  have h1 : ((List.finRange d).filter fun j => decide (i < j)).length =
      (Finset.univ.filter fun j : Fin d => i < j).card := by
    rw [Finset.card_def, Finset.filter_val, Finset.val_univ_fin, Multiset.filter_coe,
      Multiset.coe_card]
  rw [h1]
  have : (Finset.univ.filter fun j : Fin d => i < j) = Finset.Ioi i := by
    ext j; simp
  rw [this, Fin.card_Ioi]

lemma backSub_len {d : ℕ} (A : Matrix (Fin d) (Fin d) F) :
    (backSubCircuit A).gates.length = d * (d + 1) := by
  set step : Bld F × (ℕ → ℕ) → Fin d → Bld F × (ℕ → ℕ) := fun p i =>
    let q := p.1.linComb ((1, (i : ℕ)) ::
      (((List.finRange d).filter fun j => i < j).map fun j => (-A i j, p.2 (j : ℕ))))
    let s := q.1.emit (.smul (A i i)⁻¹ q.2)
    (s.1, Function.update p.2 (i : ℕ) s.2) with hstep
  have hb : backSubCircuit A = ((List.finRange d).reverse.foldl step (⟨d, []⟩, fun _ => 0)).1.finish
      ((List.range d).map ((List.finRange d).reverse.foldl step (⟨d, []⟩, fun _ => 0)).2) := rfl
  have key : ∀ (rows : List (Fin d)) (acc : Bld F × (ℕ → ℕ)),
      (rows.foldl step acc).1.gates.length =
        acc.1.gates.length + (rows.map fun i : Fin d => 2 + 2 * (d - 1 - (i : ℕ))).sum := by
    intro rows
    induction rows with
    | nil => intro acc; simp
    | cons i rows ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      have h1 : (step acc i).1.gates.length = acc.1.gates.length + (2 + 2 * (d - 1 - (i : ℕ))) := by
        simp only [hstep]
        rw [show ∀ (b : Bld F) (g : LGate F), (b.emit g).1.gates.length = b.gates.length + 1 from
          fun b g => by simp [Bld.emit], linComb_len]
        simp only [List.length_cons, List.length_map, filter_lt_len]
        omega
      rw [h1, List.map_cons, List.sum_cons]
      ring
  rw [hb]
  simp only [Bld.finish]
  rw [key, List.map_reverse, List.sum_reverse]
  simp only [List.length_nil, zero_add]
  -- ∑_{i<d} (2 + 2(d-1-i)) = d(d+1)
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have : ∀ k : ℕ, ∑ i : Fin k, (2 + 2 * (k - 1 - (i : ℕ))) = k * (k + 1) := by
    intro k
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 + 2 * (k - 1 - i)) k]
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ']
      have e : ∑ x ∈ Finset.range k, (2 + 2 * (k + 1 - 1 - (x + 1))) =
          ∑ x ∈ Finset.range k, (2 + 2 * (k - 1 - x)) :=
        Finset.sum_congr rfl (fun x _ => by congr 2; omega)
      rw [e, ihk]
      have : k + 1 - 1 - 0 = k := by omega
      rw [this]
      ring
  exact this d

lemma embed_gates (b : Bld F) (C : LinCircuit F) (ins : List ℕ) :
    (b.embed C ins).1.gates = b.gates ++ C.gates.map (LGate.remap fun r =>
      if r < C.nIn then ins.getD r 0 else b.next + (r - C.nIn)) := rfl

lemma embed_nIn (b : Bld F) (C : LinCircuit F) (ins : List ℕ) :
    (b.embed C ins).1.nIn = b.nIn := rfl

lemma embed_next (b : Bld F) (C : LinCircuit F) (ins : List ℕ) :
    (b.embed C ins).1.next = b.next + C.gates.length := by
  simp [Bld.embed, Bld.next]; omega

lemma embed_outs (b : Bld F) (C : LinCircuit F) (ins : List ℕ) :
    (b.embed C ins).2 = C.outs.map (fun r =>
      if r < C.nIn then ins.getD r 0 else b.next + (r - C.nIn)) := rfl

lemma gidx_remap (f : ℕ → ℕ) (g : LGate F) : gidx (g.remap f) = (gidx g).map f := by
  cases g <;> rfl

/-- Embedding a well-formed circuit keeps every gate and output below `next`. -/
lemma embed_BB (b : Bld F) (hb : BB b) (hpos : 0 < b.next) (C : LinCircuit F) (hC : WFC C)
    (ins : List ℕ) (hins : ∀ i ∈ ins, i < b.next) :
    BB (b.embed C ins).1 ∧ ∀ o ∈ (b.embed C ins).2, o < (b.embed C ins).1.next := by
  have hf : ∀ r, r < C.nIn + C.gates.length →
      (if r < C.nIn then ins.getD r 0 else b.next + (r - C.nIn)) < b.next + C.gates.length := by
    intro r hr
    split_ifs with h
    · rw [List.getD_eq_getElem?_getD]
      rcases hk : ins[r]? with _ | v
      · simp; omega
      · simp only [Option.getD_some]
        have := hins v (List.mem_of_getElem? hk); omega
    · omega
  refine ⟨?_, ?_⟩
  · intro g hg i hi
    rw [embed_next]
    rw [embed_gates, List.mem_append] at hg
    rcases hg with hg | hg
    · exact lt_of_lt_of_le (hb g hg i hi) (by omega)
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      rw [gidx_remap] at hi
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
      exact hf r (hC.1 g₀ hg₀ r hr)
  · intro o ho
    rw [embed_next]
    rw [embed_outs] at ho
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ho
    exact hf r (hC.2 r hr)

lemma embed_new (b : Bld F) (C : LinCircuit F) (hC : WFC C) (hpos : 0 < b.next)
    (ins : List ℕ) (hins : ∀ i ∈ ins, i < b.next) :
    (∀ g ∈ C.gates.map (LGate.remap fun r =>
      if r < C.nIn then ins.getD r 0 else b.next + (r - C.nIn)),
        ∀ i ∈ gidx g, i < b.next + C.gates.length) ∧
      ∀ o ∈ (b.embed C ins).2, o < b.next + C.gates.length := by
  have hf : ∀ r, r < C.nIn + C.gates.length →
      (if r < C.nIn then ins.getD r 0 else b.next + (r - C.nIn)) < b.next + C.gates.length := by
    intro r hr
    split_ifs with h
    · rw [List.getD_eq_getElem?_getD]
      rcases hk : ins[r]? with _ | v
      · simp; omega
      · simp only [Option.getD_some]
        have := hins v (List.mem_of_getElem? hk); omega
    · omega
  refine ⟨?_, ?_⟩
  · intro g hg i hi
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    rw [gidx_remap] at hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    exact hf r (hC.1 g₀ hg₀ r hr)
  · intro o ho
    rw [embed_outs] at ho
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ho
    exact hf r (hC.2 r hr)

lemma subVec_prefix (b : Bld F) (u v : List ℕ) : b.gates <+: (b.subVec u v).1.gates ∧
    (b.subVec u v).1.nIn = b.nIn := by
  unfold Bld.subVec
  have key : ∀ (l : List (ℕ × ℕ)) (acc : Bld F × List ℕ), b.gates <+: acc.1.gates →
      acc.1.nIn = b.nIn →
      b.gates <+: (l.foldl (fun (p : Bld F × List ℕ) uv =>
        let q := p.1.emit (.smul (-1) uv.2)
        let r := q.1.emit (.add uv.1 q.2)
        (r.1, p.2 ++ [r.2])) acc).1.gates ∧
      (l.foldl (fun (p : Bld F × List ℕ) uv =>
        let q := p.1.emit (.smul (-1) uv.2)
        let r := q.1.emit (.add uv.1 q.2)
        (r.1, p.2 ++ [r.2])) acc).1.nIn = b.nIn := by
    intro l
    induction l with
    | nil => intro acc h1 h2; exact ⟨h1, h2⟩
    | cons x l ih =>
      intro acc h1 h2
      simp only [List.foldl_cons]
      apply ih
      · simp only [Bld.emit]
        exact h1.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
      · simp only [Bld.emit]; exact h2
  exact key _ (b, []) (List.prefix_refl _) rfl

lemma addVec_nil (b : Bld F) (u : List ℕ) : b.addVec u [] = (b, []) := by
  simp [Bld.addVec]

end circ

/-! ### The adversarial builder -/

def Hh (a : ℕ) : ℕ := 2 ^ (2 ^ a) + a

/-- A circulant builder of size `1` whose single gate reads a gigantic wire index. -/
def advH : CircMulBuilder (ZMod 2) := fun a _ =>
  if a = 0 then ⟨0, [], []⟩ else ⟨a, [LGate.smul 0 (Hh a)], []⟩

lemma advH_size : CircMulSize 1 advH := by
  intro a c
  unfold advH LinCircuit.size
  split_ifs with ha
  · simp
  · simp only [List.length_singleton, one_mul]
    have : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
    calc 1 ≤ a := this
      _ = a * 1 := (mul_one a).symm
      _ ≤ a * (Nat.log 2 a + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))

lemma dm_struct (a m : ℕ) (ha : 0 < a) (hm : 0 < m) (c : Fin a → ZMod 2)
    (E : Matrix (Fin (a + a)) (Fin m) (ZMod 2)) :
    (dmCircuit advH c E).nIn = m ∧ (dmCircuit advH c E).outs = [] ∧
      (dmCircuit advH c E).gates.length = (sparseCircuit E).gates.length + 1 ∧
      ∃ G₁ : List (LGate (ZMod 2)),
        (dmCircuit advH c E).gates =
          G₁ ++ [LGate.smul 0 (m + (sparseCircuit E).gates.length + (Hh a - a))] ∧
        G₁.length = (sparseCircuit E).gates.length ∧
        ∀ g ∈ G₁, ∀ i ∈ gidx g, i < m + (sparseCircuit E).gates.length := by
  obtain ⟨sp1, _, sp3, sp4⟩ := sparse_spec E hm
  have hadv : advH a c = ⟨a, [LGate.smul 0 (Hh a)], []⟩ := by
    unfold advH; rw [if_neg (by omega)]
  have hHa : ¬ Hh a < a := Nat.not_lt.mpr (by unfold Hh; exact Nat.le_add_left a _)
  set b₀ : Bld (ZMod 2) := ⟨m, []⟩
  have hb0 : BB b₀ := by intro g hg; simp [b₀] at hg
  have hn0 : 0 < b₀.next := by simp [b₀, Bld.next]; omega
  obtain ⟨e1, e2⟩ := embed_BB b₀ hb0 hn0 (sparseCircuit E) sp3 (List.range m)
    (by intro i hi; simp [b₀, Bld.next] at hi ⊢; omega)
  have hnext1 : (b₀.embed (sparseCircuit E) (List.range m)).1.next =
      m + (sparseCircuit E).gates.length := by
    rw [embed_next]; simp [b₀, Bld.next]
  unfold dmCircuit
  simp only [hadv]
  set p₁ := b₀.embed (sparseCircuit E) (List.range m) with hp₁
  set p₂ := p₁.1.embed ⟨a, [LGate.smul 0 (Hh a)], []⟩ (p₁.2.drop a) with hp₂
  have hp2 : p₂.2 = [] := rfl
  rw [hp2, addVec_nil]
  have hrm : LGate.remap (fun r => if r < a then (p₁.2.drop a).getD r 0 else p₁.1.next + (r - a))
      (LGate.smul (0 : ZMod 2) (Hh a)) = LGate.smul 0 (p₁.1.next + (Hh a - a)) := by
    show LGate.smul 0 (if Hh a < a then _ else _) = _
    rw [if_neg hHa]
  have hg2 : p₂.1.gates = p₁.1.gates ++ [LGate.smul 0 (p₁.1.next + (Hh a - a))] := by
    rw [hp₂, embed_gates]
    simp only [List.map_cons, List.map_nil]
    rw [hrm]
  have hg1 : p₁.1.gates.length = (sparseCircuit E).gates.length := by
    rw [hp₁, embed_gates]; simp [b₀]
  refine ⟨rfl, rfl, ?_, p₁.1.gates, ?_, hg1, ?_⟩
  · show p₂.1.gates.length = _
    rw [hg2, List.length_append, hg1]; rfl
  · show p₂.1.gates = _
    rw [hg2, hnext1]
  · intro g hg i hi
    have := e1 g hg i hi
    rwa [hnext1] at this

lemma fcode_lt (c : ZMod 2) : fcode c < 2 := by
  unfold fcode
  have := (Fintype.equivFin (ZMod 2) c).isLt
  simpa using this

lemma code_words (g : LGate (ZMod 2)) (w : ℕ) (hw : w ∈ g.code) : w ≤ 1 ∨ w ∈ gidx g := by
  cases g with
  | add i j =>
    simp only [LGate.code, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · left; omega
    · right; simp [gidx]
    · right; simp [gidx]
  | smul c i =>
    simp only [LGate.code, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · left; omega
    · left; have := fcode_lt c; omega
    · right; simp [gidx]

lemma inv_contains (d₁ d₂ : ℕ) (h1 : 0 < d₁) (h2 : 0 < d₂) (c : Fin d₁ → ZMod 2)
    (E : Matrix (Fin (d₁ + d₁)) (Fin d₂) (ZMod 2)) (U₁ : Matrix (Fin d₁) (Fin d₁) (ZMod 2))
    (U₂ : Matrix (Fin d₂) (Fin d₂) (ZMod 2)) (D : ℕ → ZMod 2) :
    d₁ + d₂ + d₂ * (d₂ + 1) + (sparseCircuit E).gates.length + (Hh d₁ - d₁) ∈
      ((Alg1Tree.node d₁ d₂ c E (Alg1Tree.leaf d₁ U₁) (Alg1Tree.leaf d₂ U₂)).invCircuit
        advH D).encode := by
  obtain ⟨dn, _, _, G₁, hG, _, _⟩ := dm_struct d₁ d₂ h1 h2 c E
  simp only [Alg1Tree.invCircuit]
  set b₀ : Bld (ZMod 2) := ⟨d₁ + d₂, []⟩
  set C₂ := backSubCircuit (U₂ + Matrix.diagonal fun i : Fin d₂ => D (↑i + d₁)) with hC₂
  set p₁ := b₀.embed C₂ ((List.range d₂).map (· + d₁)) with hp₁
  have hn1 : p₁.1.next = d₁ + d₂ + d₂ * (d₂ + 1) := by
    rw [hp₁, embed_next, hC₂, backSub_len]; simp [b₀, Bld.next]
  set p₂ := p₁.1.embed (dmCircuit advH c E) p₁.2 with hp₂
  have hspec : LGate.smul 0 (d₁ + d₂ + d₂ * (d₂ + 1) + (sparseCircuit E).gates.length +
      (Hh d₁ - d₁)) ∈ p₂.1.gates := by
    rw [hp₂, embed_gates, hG]
    apply List.mem_append_right
    rw [List.map_append]
    apply List.mem_append_right
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    show _ = LGate.smul 0 (if _ < (dmCircuit advH c E).nIn then _ else _)
    rw [dn, if_neg (by unfold Hh; omega), hn1]
    congr 1
    unfold Hh; omega
  set p₃ := p₂.1.subVec (List.range d₁) p₂.2 with hp₃
  have h3 : p₂.1.gates <+: p₃.1.gates := (subVec_prefix _ _ _).1
  set p₄ := p₃.1.embed ((Alg1Tree.leaf d₁ U₁).invCircuit advH D) p₃.2 with hp₄
  have h4 : p₃.1.gates <+: p₄.1.gates := by
    rw [hp₄, embed_gates]; exact List.prefix_append _ _
  have hmem := (h3.trans h4).subset hspec
  simp only [Bld.finish, LinCircuit.encode]
  apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨_, hmem, by simp [LGate.code]⟩

lemma mult_words (d₁ d₂ : ℕ) (h1 : 0 < d₁) (h2 : 0 < d₂) (c : Fin d₁ → ZMod 2)
    (E : Matrix (Fin (d₁ + d₁)) (Fin d₂) (ZMod 2)) (U₁ : Matrix (Fin d₁) (Fin d₁) (ZMod 2))
    (U₂ : Matrix (Fin d₂) (Fin d₂) (ZMod 2)) :
    ∀ w ∈ ((Alg1Tree.node d₁ d₂ c E (Alg1Tree.leaf d₁ U₁) (Alg1Tree.leaf d₂ U₂)).multCircuit
        advH).encode,
      w ≤ d₁ + d₂ + (d₁ * (2 * d₁ - 1) + ((sparseCircuit E).gates.length + 1) +
          d₂ * (2 * d₂ - 1)) ∨
        w = d₁ + d₂ + d₁ * (2 * d₁ - 1) + (sparseCircuit E).gates.length + (Hh d₁ - d₁) := by
  obtain ⟨dn, dout, dlen, G₁, hG, hG1, hGb⟩ := dm_struct d₁ d₂ h1 h2 c E
  obtain ⟨de1, de2, de3, de4⟩ := dense_spec U₁ h1
  obtain ⟨df1, df2, df3, df4⟩ := dense_spec U₂ h2
  simp only [Alg1Tree.multCircuit]
  set b₀ : Bld (ZMod 2) := ⟨d₁ + d₂, []⟩
  set x₂ := (List.range d₂).map (· + d₁) with hx₂
  have hb0 : BB b₀ := by intro g hg; simp [b₀] at hg
  have hn0 : 0 < b₀.next := by simp [b₀, Bld.next]; omega
  set p₁ := b₀.embed (denseCircuit U₁) (List.range d₁) with hp₁
  obtain ⟨q1, q2⟩ := embed_BB b₀ hb0 hn0 _ de3 (List.range d₁)
    (by intro i hi; simp [b₀, Bld.next] at hi ⊢; omega)
  have hn1 : p₁.1.next = d₁ + d₂ + d₁ * (2 * d₁ - 1) := by
    rw [hp₁, embed_next, de2]; simp [b₀, Bld.next]
  set p₂ := p₁.1.embed (dmCircuit advH c E) x₂ with hp₂
  have hp22 : p₂.2 = [] := by rw [hp₂, embed_outs, dout]; rfl
  rw [hp22, addVec_nil]
  have hn2 : p₂.1.next = d₁ + d₂ + d₁ * (2 * d₁ - 1) + ((sparseCircuit E).gates.length + 1) := by
    rw [hp₂, embed_next, dlen, hn1]
  have hx₂b : ∀ i ∈ x₂, i < d₁ + d₂ := by
    intro i hi; simp only [hx₂, List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi; omega
  set p₄ := p₂.1.embed (denseCircuit U₂) x₂ with hp₄
  obtain ⟨r1, r2⟩ := embed_new p₂.1 (denseCircuit U₂) df3 (by omega) x₂
    (by intro i hi; have := hx₂b i hi; rw [hn2]; omega)
  set T := d₁ + d₂ + (d₁ * (2 * d₁ - 1) + ((sparseCircuit E).gates.length + 1) +
    d₂ * (2 * d₂ - 1)) with hT
  set Wm := d₁ + d₂ + d₁ * (2 * d₁ - 1) + (sparseCircuit E).gates.length + (Hh d₁ - d₁) with hWm
  have hn4 : p₄.1.next = T := by rw [hp₄, embed_next, df2, hn2, hT]; ring
  -- every gate index is below `T`, except the special one
  have hgates : ∀ g ∈ p₄.1.gates, ∀ i ∈ gidx g, i < T ∨ i = Wm := by
    intro g hg i hi
    rw [hp₄, embed_gates, hp₂, embed_gates, List.mem_append, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · left; have := q1 g hg i hi; rw [hn1] at this; omega
    · rw [hG, List.map_append, List.mem_append] at hg
      rcases hg with hg | hg
      · left
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        rw [gidx_remap] at hi
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
        have hrb := hGb g₀ hg₀ r hr
        rw [dn]
        split_ifs with hlt
        · rw [List.getD_eq_getElem?_getD]
          rcases hk : x₂[r]? with _ | v
          · simp; omega
          · simp only [Option.getD_some]
            have := hx₂b v (List.mem_of_getElem? hk); omega
        · rw [hn1]; omega
      · right
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hg
        subst hg
        rw [gidx_remap] at hi
        simp only [gidx, List.map_cons, List.map_nil, List.mem_singleton] at hi
        rw [hi]
        show (if _ < (dmCircuit advH c E).nIn then _ else _) = Wm
        rw [dn, if_neg (by unfold Hh; omega), hn1, hWm]
        unfold Hh; omega
    · left; have := r1 g hg i hi; rw [hn2] at this; omega
  have hnIn4 : p₄.1.nIn = d₁ + d₂ := by
    rw [hp₄, embed_nIn, hp₂, embed_nIn, hp₁, embed_nIn]
  have hlen4 : p₄.1.nIn + p₄.1.gates.length = T := hn4
  intro w hw
  simp only [Bld.finish, LinCircuit.encode, List.mem_cons, List.mem_append, List.nil_append] at hw
  rcases hw with rfl | rfl | rfl | hw | hw
  · left; omega
  · left; omega
  · left
    rw [hp₄, embed_outs, List.length_map, df4]; omega
  · obtain ⟨g, hg, hwg⟩ := List.mem_flatMap.mp hw
    rcases code_words g w hwg with h | h
    · left; omega
    · rcases hgates g hg w h with h' | h'
      · left; omega
      · right; exact h'
  · left
    have := r2 w hw
    rw [hn2] at this; omega

lemma encVec_small {a : ℕ} (v : Fin a → ZMod 2) : ∀ w ∈ encVec v, w ≤ 1 := by
  intro w hw
  simp only [encVec, List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  have := fcode_lt (v i); omega

lemma encMat_small {a b : ℕ} (M : Matrix (Fin a) (Fin b) (ZMod 2)) : ∀ w ∈ encMat M, w ≤ 1 := by
  intro w hw
  simp only [encMat, List.mem_flatten, List.mem_ofFn] at hw
  obtain ⟨l, ⟨i, rfl⟩, hw⟩ := hw
  simp only [List.mem_ofFn] at hw
  obtain ⟨j, rfl⟩ := hw
  have := fcode_lt (M i j); omega

lemma encSparse_small {a b : ℕ} (E : Matrix (Fin a) (Fin b) (ZMod 2)) :
    ∀ w ∈ encSparse E, w ≤ a * b + a + b + 1 := by
  intro w hw
  simp only [encSparse, List.mem_cons, List.mem_flatMap] at hw
  rcases hw with rfl | ⟨q, hq, hw⟩
  · rw [List.length_flatMap]
    have : ∀ i : Fin a, (((List.finRange b).filter fun j => E i j ≠ 0).map
        fun j => (i, j)).length ≤ b := by
      intro i; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    have hs : (List.map (fun i => (((List.finRange b).filter fun j => E i j ≠ 0).map
        fun j => (i, j)).length) (List.finRange a)).sum ≤ a * b := by
      have := List.sum_le_card_nsmul (List.map (fun i => (((List.finRange b).filter
        fun j => E i j ≠ 0).map fun j => (i, j)).length) (List.finRange a)) b (by
          intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact this i)
      simpa using this
    omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have := q.1.isLt; omega
    · have := q.2.isLt; omega
    · have := fcode_lt (E q.1 q.2); omega

lemma tree_words (d₁ d₂ : ℕ) (c : Fin d₁ → ZMod 2) (E : Matrix (Fin (d₁ + d₁)) (Fin d₂) (ZMod 2))
    (U₁ : Matrix (Fin d₁) (Fin d₁) (ZMod 2)) (U₂ : Matrix (Fin d₂) (Fin d₂) (ZMod 2)) :
    ∀ w ∈ (Alg1Tree.node d₁ d₂ c E (Alg1Tree.leaf d₁ U₁) (Alg1Tree.leaf d₂ U₂)).encode,
      w ≤ (d₁ + d₁) * d₂ + (d₁ + d₁) + d₂ + d₁ + 1 := by
  intro w hw
  simp only [Alg1Tree.encode, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with ((((((rfl | rfl | rfl) | hw) | hw) | (rfl | rfl) | hw) | (rfl | rfl) | hw))
  all_goals first
    | omega
    | (have := encVec_small c w hw; omega)
    | (have := encSparse_small E w hw; omega)
    | (have := encMat_small U₁ w hw; omega)
    | (have := encMat_small U₂ w hw; omega)

lemma supp_struct (n : ℕ) (hn4 : 4 ≤ n) (heven : n % 2 = 0) (t : Alg1Tree (ZMod 2))
    (ht : t ∈ (alg1 (F := ZMod 2) n 3 (n / 2) n).support) :
    ∃ (c : Fin (n - n / 2) → ZMod 2) (E : Matrix (Fin ((n - n / 2) + (n - n / 2))) (Fin (n / 2)) (ZMod 2))
      (U₁ : Matrix (Fin (n - n / 2)) (Fin (n - n / 2)) (ZMod 2))
      (U₂ : Matrix (Fin (n / 2)) (Fin (n / 2)) (ZMod 2)),
      t = Alg1Tree.node (n - n / 2) (n / 2) c E (Alg1Tree.leaf (n - n / 2) U₁)
        (Alg1Tree.leaf (n / 2) U₂) := by
  rw [alg1, dif_neg (by omega)] at ht
  rw [PMF.mem_support_bind_iff] at ht
  obtain ⟨cc, _, ht⟩ := ht
  rw [PMF.mem_support_bind_iff] at ht
  obtain ⟨E, _, ht⟩ := ht
  rw [PMF.mem_support_bind_iff] at ht
  obtain ⟨t₁, ht₁, ht⟩ := ht
  rw [PMF.mem_support_map_iff] at ht
  obtain ⟨t₂, ht₂, rfl⟩ := ht
  rw [alg1, dif_pos (Or.inl (by omega))] at ht₁
  rw [alg1, dif_pos (Or.inl (by omega))] at ht₂
  rw [PMF.mem_support_map_iff] at ht₁ ht₂
  obtain ⟨U₁, _, rfl⟩ := ht₁
  obtain ⟨U₂, _, rfl⟩ := ht₂
  exact ⟨cc, E, U₁, U₂, rfl⟩

lemma two_mul_le_two_pow (L : ℕ) : 2 * L ≤ 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · rw [pow_succ]; have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega

lemma sq_le_four_pow (L : ℕ) (hL : 2 ≤ L) : (L + 2) ^ 2 ≤ 4 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    calc (L + 1 + 2) ^ 2 ≤ 4 * (L + 2) ^ 2 := by nlinarith
      _ ≤ 4 * 4 ^ L := by omega
      _ = 4 ^ (L + 1) := by ring

lemma four_pow_big (m : ℕ) (hm : 8 ≤ m) : 20 * m ^ 2 + 20 < 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc 20 * (m + 1) ^ 2 + 20 ≤ 4 * (20 * m ^ 2 + 20) := by nlinarith
      _ < 4 * 4 ^ m := by omega
      _ = 4 ^ (m + 1) := by ring

lemma cube_le_pow (L : ℕ) (hL : 20 ≤ L) : 16 * (L + 1) ^ 3 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have hL2 : 20 * 20 ≤ L * L := Nat.mul_le_mul hL hL
    have h6 : 6 * L + 6 ≤ L ^ 3 := by
      have e : L ^ 3 = L * L * L := by ring
      rw [e]; nlinarith
    calc 16 * (L + 1 + 1) ^ 3 ≤ 2 * (16 * (L + 1) ^ 3) := by nlinarith
      _ ≤ 2 * 2 ^ L := by omega
      _ = 2 ^ (L + 1) := by ring

lemma b_bound : ∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 (n : ℝ) ^ 3⌉₊ ≤ n / 2 ∧ n / 2 ≤ n := by
  refine ⟨2 ^ 20, fun n hn => ⟨?_, Nat.div_le_self _ _⟩⟩
  set L := Nat.log 2 n with hL
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hL20 : 20 ≤ L := by
    rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) hn
  have hpow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog : Real.logb 2 (n : ℝ) < L + 1 := by
    have h1 : (n : ℝ) < 2 ^ (L + 1 : ℕ) := by exact_mod_cast hlt
    have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn0) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    push_cast at h2; exact h2
  have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn0)
  have hcube : 8 * Real.logb 2 (n : ℝ) ^ 3 ≤ ((8 * (L + 1) ^ 3 : ℕ) : ℝ) := by
    push_cast
    have := pow_le_pow_left₀ hlog0 hlog.le 3
    linarith
  calc ⌈8 * Real.logb 2 (n : ℝ) ^ 3⌉₊ ≤ 8 * (L + 1) ^ 3 := Nat.ceil_le.mpr hcube
    _ ≤ 2 ^ L / 2 := by
      have := cube_le_pow L hL20
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    _ ≤ n / 2 := Nat.div_le_div_right hpow

end L215

/-- **Disproof of Lemma 2.15 as formalized.** Clause (1) quantifies over every circulant builder of
size `O(a log² a)`, with no correctness or well-formedness condition. The builder `advH` emits one
gate reading the wire `2^{2^a} + a`. A word RAM stores only words below `2^w + 2`, so a huge word in
its output must be an input word in the same memory cell. The huge index in `C_inv,U*` differs from
every word of the input (which contains it only shifted by `m(m-2)`), so no machine meets clause (1). -/
theorem solution : ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : ℕ), 2 < c →
    (∀ (K : ℕ) (circMul : CircMulBuilder F), CircMulSize K circMul →
      ∃ (P : Machine) (C₀ : ℕ), ∀ b : ℕ → ℕ,
        (∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ c⌉₊ ≤ b n ∧ b n ≤ n) →
        ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ, IsPow2 n →
          ∀ D : Fin n → F, (∀ i, D i ≠ 0) →
            1 - μ n ≤ ((alg1 n c (b n) n).toOuterMeasure {t |
              P.probWithin n ([n, b n] ++ t.encode ++ (t.multCircuit circMul).encode ++ encVec D)
                ⌊(C₀ : ℝ) * (n * Real.logb 2 n ^ (c + 1) + n * b n)⌋₊
                (· = (t.invCircuit circMul (diagExt D)).encode) = 1}).toReal) ∧
    (∃ (K : ℕ) (circMul : CircMulBuilder F) (P : Machine) (C₀ : ℕ),
      CircMulCorrect circMul ∧ CircMulSize K circMul ∧
      ∀ b : ℕ → ℕ, (∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ c⌉₊ ≤ b n ∧ b n ≤ n) →
        (∀ n : ℕ, IsPow2 n → ∀ (t : Alg1Tree F) (D : Fin n → F),
          prob P.prog (wordSize P.κ n) [n, b n]
              (· = t.encode ++ encVec D ++ (t.multStarCircuit circMul (diagExt D)).encode ++
                (t.invCircuit circMul (diagExt D)).encode) = alg3 n c (b n) (t, D)) ∧
        ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ, IsPow2 n →
          1 - μ n ≤ (P.probWithin n [n, b n]
            ⌊(C₀ : ℝ) * (n * Real.logb 2 n ^ (c + 1) + n * b n)⌋₊ (fun _ => True)).toReal)) := by
  intro h
  obtain ⟨P, C₀, hP⟩ := (h (ZMod 2) 3 (by norm_num)).1 1 L215.advH L215.advH_size
  obtain ⟨N, hN⟩ := L215.b_bound
  obtain ⟨μ, hμ, hall⟩ := hP (fun n => n / 2) ⟨N, hN⟩
  obtain ⟨lam₀, hlam⟩ := hμ.2 1 one_pos
  obtain ⟨L, hL⟩ : ∃ L, L = P.κ + N + lam₀ + 20 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ L := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ (L + 1) := ⟨_, rfl⟩
  have hnm : n = 2 * m := by rw [hn, hm, pow_succ]; ring
  have hm8 : 8 ≤ m := by
    have : 2 ^ 3 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hm]; simpa using this
  have hn4 : 4 ≤ n := by omega
  have heven : n % 2 = 0 := by omega
  have hd1 : n - n / 2 = m := by omega
  have hd2 : n / 2 = m := by omega
  have hnlam : lam₀ ≤ n ∧ 2 ≤ n := by
    have : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
    constructor <;> omega
  have key := hall n ⟨L + 1, hn⟩ (fun _ => 1) (fun _ => one_ne_zero)
  -- arithmetic about the huge word
  have h4m : 20 * m ^ 2 + 20 < 2 ^ (2 ^ m) := by
    have h1 := L215.four_pow_big m hm8
    have h2 : 4 ^ m ≤ 2 ^ (2 ^ m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (L215.two_mul_le_two_pow m)
    omega
  have hw : wordSize P.κ n + 2 ≤ 2 ^ m := by
    have hlog : Nat.log 2 n = L + 1 := by rw [hn, Nat.log_pow (by norm_num)]
    unfold wordSize; rw [hlog]
    have h1 := L215.sq_le_four_pow L (by omega)
    have h2 : 4 ^ L ≤ 2 ^ (2 ^ L) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (L215.two_mul_le_two_pow L)
    have h3 : P.κ * (L + 1 + 1) + 2 ≤ (L + 2) ^ 2 := by
      have : P.κ ≤ L := by omega
      nlinarith
    rw [hm]; omega
  have hlongw : 2 ^ wordSize P.κ n + 2 ≤ 2 ^ (2 ^ m) := by
    have h1 : 2 ^ (wordSize P.κ n + 2) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) hw
    have h2 : 2 ^ wordSize P.κ n + 2 ≤ 2 ^ (wordSize P.κ n + 2) := by
      rw [pow_add]; have : 1 ≤ 2 ^ wordSize P.κ n := Nat.one_le_two_pow; omega
    omega
  have hz : ∀ (S : Set (Alg1Tree (ZMod 2))),
      (∀ t ∈ (alg1 (F := ZMod 2) n 3 ((fun n => n / 2) n) n).support, t ∉ S) →
      (alg1 (F := ZMod 2) n 3 ((fun n => n / 2) n) n).toOuterMeasure S = 0 := by
    intro S hS
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    exact hS
  rw [hz _ ?_, ENNReal.toReal_zero] at key
  swap
  · intro t ht hS
    obtain ⟨cc, E, U₁, U₂, rfl⟩ := L215.supp_struct n hn4 heven t ht
    simp only [Set.mem_ofPred_eq] at hS
    set s := (sparseCircuit E).gates.length with hs
    obtain ⟨_, hsl, _, _⟩ := L215.sparse_spec E (by omega)
    set Winv := (n - n / 2) + n / 2 + n / 2 * (n / 2 + 1) + s +
      (L215.Hh (n - n / 2) - (n - n / 2)) with hWinv
    have hHh : L215.Hh (n - n / 2) - (n - n / 2) = 2 ^ (2 ^ m) := by
      rw [hd1]; unfold L215.Hh; omega
    have hWin := L215.inv_contains (n - n / 2) (n / 2) (by omega) (by omega) cc E U₁ U₂
      (diagExt (fun _ : Fin n => (1 : ZMod 2)))
    -- the huge word is not in the input
    have hnotin : Winv ∉ ([n, n / 2] ++ (Alg1Tree.node (n - n / 2) (n / 2) cc E
        (Alg1Tree.leaf (n - n / 2) U₁) (Alg1Tree.leaf (n / 2) U₂)).encode ++
        ((Alg1Tree.node (n - n / 2) (n / 2) cc E (Alg1Tree.leaf (n - n / 2) U₁)
          (Alg1Tree.leaf (n / 2) U₂)).multCircuit L215.advH).encode ++
        encVec (fun _ : Fin n => (1 : ZMod 2))) := by
      intro hx
      have hbig : 20 * m ^ 2 + 20 < Winv := by rw [hWinv, hHh]; omega
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · rw [hx, hnm] at hbig; nlinarith
      · rw [hx, hd2] at hbig; nlinarith
      · have := L215.tree_words _ _ cc E U₁ U₂ Winv hx
        rw [hd1, hd2] at this; nlinarith
      · rcases L215.mult_words _ _ (by omega) (by omega) cc E U₁ U₂ Winv hx with h1 | h1
        · rw [← hs] at h1 hsl
          rw [hd1, hd2] at h1 hsl
          have e1 : m * (2 * m - 1) ≤ 2 * m * m := by
            have := Nat.sub_le (2 * m) 1; nlinarith
          nlinarith
        · rw [← hs] at h1
          rw [hWinv, hHh] at h1
          rw [hd1, hd2] at h1
          have e1 : m * (2 * m - 1) + m = 2 * m * m := by
            rcases m with _ | k
            · omega
            · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
          nlinarith
      · have := L215.encVec_small _ Winv hx; omega
    unfold Machine.probWithin TrapClifford.probWithin at hS
    rw [Finset.card_eq_zero.mpr ?_, Nat.cast_zero, ENNReal.zero_div] at hS
    · exact zero_ne_one hS
    · apply Finset.eq_empty_of_forall_notMem
      intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      obtain ⟨-, hout⟩ := hτ
      have hWo := hout ▸ hWin
      have hlong : 2 ^ wordSize P.κ n + 2 ≤ Winv := by rw [hWinv, hHh]; omega
      exact hnotin (L215.output_long_word _ _ _ _ _ _ hWo hlong)
  have hμn := hlam n hnlam.1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hnlam.2
  have : (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn2
  linarith
