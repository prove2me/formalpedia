-- Prove2me | solution 1 for ReLUSynth.Boolean.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:50:28.23377+00:00
-- url     : https://prove2.me/submissions/f6bba87d-8cca-4dcc-a82b-de0b392c067a

import Mathlib
import Definitions.hex_cf.hex_61.Def_ReLUSynth_Boolean_Calibrated

open ReLUSynth.Boolean

theorem A4_vals_eq {ι α : Type} [Fintype ι] (N : Net ι α) (W : α → ℝ) (x : ι → ℝ) (i : Fin (N.h+1)) :
    N.vals W x i = N.reluAct i (N.preact W x i) := by
  obtain ⟨i, hi⟩ := i
  unfold Net.vals Net.preact
  rw [Net.vertexVal]
  rfl

def A4SM {ι : Type} [DecidableEq ι] (g : (ι → Bool) → ℝ) : Prop :=
  (∀ x y : ι → Bool, x ≤ y → g x ≤ g y) ∧ ∀ (s t : ι) (x : ι → Bool), s ≠ t → 0 ≤ mixedDiff g s t x

section
variable {ι : Type} [DecidableEq ι]

theorem A4SM_const (c : ℝ) : A4SM (ι := ι) (fun _ => c) :=
  ⟨fun _ _ _ => le_rfl, fun _ _ _ _ => by simp [mixedDiff]⟩

theorem A4SM_add {f g : (ι → Bool) → ℝ} (hf : A4SM f) (hg : A4SM g) : A4SM (fun x => f x + g x) := by
  refine ⟨fun x y h => add_le_add (hf.1 x y h) (hg.1 x y h), fun s t x hst => ?_⟩
  have h1 := hf.2 s t x hst
  have h2 := hg.2 s t x hst
  unfold mixedDiff at *
  linarith

theorem A4SM_smul {f : (ι → Bool) → ℝ} (c : ℝ) (hc : 0 ≤ c) (hf : A4SM f) : A4SM (fun x => c * f x) := by
  refine ⟨fun x y h => mul_le_mul_of_nonneg_left (hf.1 x y h) hc, fun s t x hst => ?_⟩
  have h1 := hf.2 s t x hst
  unfold mixedDiff at *
  nlinarith

theorem A4SM_sum {κ : Type} (S : Finset κ) (f : κ → (ι → Bool) → ℝ) (hf : ∀ k ∈ S, A4SM (f k)) :
    A4SM (fun x => ∑ k ∈ S, f k x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using A4SM_const (ι := ι) 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact A4SM_add (hf a (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem A4SM_coord (t : ι) : A4SM (fun x : ι → Bool => boolVec x t) := by
  refine ⟨fun x y h => ?_, fun s u x hsu => ?_⟩
  · have := h t
    unfold boolVec
    cases hx : x t <;> cases hy : y t
    · simp [hx, hy]
    · simp [hx, hy]
    · rw [hx, hy] at this; exact absurd (Bool.le_iff_imp.mp this rfl) (by simp)
    · simp [hx, hy]
  · unfold mixedDiff boolVec
    simp only [Function.update_apply]
    by_cases h1 : t = u
    · subst h1; simp
    · by_cases h2 : t = s
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem A4SM_relu {f : (ι → Bool) → ℝ} (hf : A4SM f) : A4SM (fun x => Net.relu (f x)) := by
  refine ⟨fun x y h => max_le_max le_rfl (hf.1 x y h), fun s t x hst => ?_⟩
  have hm := hf.2 s t x hst
  unfold mixedDiff at *
  set y11 := Function.update (Function.update x s true) t true
  set y10 := Function.update (Function.update x s true) t false
  set y01 := Function.update (Function.update x s false) t true
  set y00 := Function.update (Function.update x s false) t false
  have le1 : y00 ≤ y10 := by
    intro k; simp only [y00, y10, Function.update_apply]; split_ifs <;> simp
  have le2 : y00 ≤ y01 := by
    intro k; simp only [y00, y01, Function.update_apply]; split_ifs <;> simp
  have le3 : y10 ≤ y11 := by
    intro k; simp only [y11, y10, Function.update_apply]; split_ifs <;> simp
  have le4 : y01 ≤ y11 := by
    intro k; simp only [y11, y01, Function.update_apply]; split_ifs <;> simp
  have a1 := hf.1 _ _ le1
  have a2 := hf.1 _ _ le2
  have a3 := hf.1 _ _ le3
  have a4 := hf.1 _ _ le4
  unfold Net.relu
  rcases le_total 0 (f y11) with h11 | h11 <;>
  rcases le_total 0 (f y10) with h10 | h10 <;>
  rcases le_total 0 (f y01) with h01 | h01 <;>
  rcases le_total 0 (f y00) with h00 | h00 <;>
  simp only [max_eq_right, max_eq_left, h11, h10, h01, h00] <;> linarith

end

theorem A4_part1 {ι α : Type} [Fintype ι] [DecidableEq ι] (N : Net ι α) (W : α → ℝ)
    (hW : ∀ (p : Pos ι N.h) (o : α), p.IsEdge → N.occ p = some o → 0 ≤ W o) :
    ∀ i : Fin (N.h+1), A4SM (fun x => N.vals W (boolVec x) i) := by
  have hwt : ∀ p : Pos ι N.h, p.IsEdge → 0 ≤ N.wt W p := by
    intro p hp
    unfold Net.wt
    cases h : N.occ p with
    | none => simp
    | some o => simpa using hW p o hp h
  suffices H : ∀ k (hk : k < N.h + 1), A4SM (fun x => N.vals W (boolVec x) ⟨k, hk⟩) by
    intro i; exact H i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hpre : A4SM (fun x => N.preact W (boolVec x) ⟨k, hk⟩) := by
    unfold Net.preact
    refine A4SM_add (A4SM_add (A4SM_const _) ?_) ?_
    · exact A4SM_sum _ _ fun t _ => A4SM_smul _ (hwt _ trivial) (A4SM_coord t)
    · exact A4SM_sum _ _ fun j _ => A4SM_smul _ (hwt _ trivial) (ih j.val j.isLt _)
  simp only [A4_vals_eq]
  unfold Net.reluAct
  split_ifs
  · exact hpre
  · exact A4SM_relu hpre
theorem A4_geom (k : ℕ) : ∑ i : Fin k, 2 ^ i.val = 2 ^ k - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) k, Nat.geomSum_eq le_rfl]
  simp

theorem A4_qsum (k : ℕ) (a b : Bool) :
    ∑ p : Fin (k+1) × Fin 3, 2 ^ p.1.val *
      (if Function.update (Function.update (fun p : Fin (k+1) × Fin 3 => decide (p.2 = 0))
          (Fin.last k, 0) a) (Fin.last k, 1) b p then 1 else 0) =
      2 ^ k - 1 + 2 ^ k * ((if a then 1 else 0) + (if b then 1 else 0)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_three, Function.update_apply, Prod.mk.injEq]
  have h1 : ∀ i : Fin k, Fin.castSucc i ≠ Fin.last k := fun i => Fin.castSucc_ne_last i
  simp [h1, A4_geom]
  cases a <;> cases b <;> simp <;> ring

theorem A4_query (r : ℕ) (hr : 1 ≤ r) : ∃ (s t : Fin r × Fin 3) (x : Fin r × Fin 3 → Bool), s ≠ t ∧
    mixedDiff (fun y => bitR (queryTarget r y)) s t x = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  refine ⟨(Fin.last k, 0), (Fin.last k, 1), fun p => decide (p.2 = 0), by simp, ?_⟩
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k+1) = 2 * 2 ^ k := by ring
  unfold mixedDiff queryTarget bitR
  simp only [A4_qsum]
  simp only [Bool.false_eq_true, if_true, if_false]
  have e1 : (2 ^ (k+1) - 1 ≤ 2 ^ k - 1 + 2 ^ k * (1 + 1)) := by omega
  have e2 : (2 ^ (k+1) - 1 ≤ 2 ^ k - 1 + 2 ^ k * (1 + 0)) := by omega
  have e3 : (2 ^ (k+1) - 1 ≤ 2 ^ k - 1 + 2 ^ k * (0 + 1)) := by omega
  have e4 : ¬ (2 ^ (k+1) - 1 ≤ 2 ^ k - 1 + 2 ^ k * (0 + 0)) := by omega
  simp only [e1, e2, e3, e4, decide_true, decide_false, if_true]
  norm_num

theorem solution :
    (∀ {ι α : Type} [Fintype ι] [DecidableEq ι] (N : Net ι α) (W : α → ℝ),
      (∀ (p : Pos ι N.h) (o : α), p.IsEdge → N.occ p = some o → 0 ≤ W o) →
      (∀ x y : ι → Bool, x ≤ y → N.eval W (boolVec x) ≤ N.eval W (boolVec y)) ∧
      (∀ (s t : ι) (x : ι → Bool), s ≠ t →
        0 ≤ mixedDiff (fun y => N.eval W (boolVec y)) s t x)) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ {α : Type} (N : Net (Fin r × Fin 3) α) (W : α → ℝ),
      (∀ (p : Pos (Fin r × Fin 3) N.h) (o : α), p.IsEdge → N.occ p = some o → 0 ≤ W o) →
      ¬ ∀ y : Fin r × Fin 3 → Bool, N.eval W (boolVec y) = bitR (queryTarget r y)) := by
  refine ⟨fun N W hW => ?_, fun r hr α N W hW hrep => ?_⟩
  · have H := A4_part1 N W hW N.out
    exact ⟨H.1, H.2⟩
  · obtain ⟨s, t, x, hst, hmd⟩ := A4_query r hr
    have H := (A4_part1 N W hW N.out).2 s t x hst
    have hf : (fun y => N.vals W (boolVec y) N.out) = fun y => bitR (queryTarget r y) :=
      funext hrep
    rw [hf, hmd] at H
    norm_num at H
