-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.classicalSSA
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:15:07.970754+00:00
-- url     : https://prove2.me/submissions/88c17e6f-3598-4a36-8c28-1a6da8da5cb5

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

private lemma scalarStrict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < x * Real.log x - x * Real.log y - (x - y) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx)
    (show y / x ≠ 1 from fun he => hne ((div_eq_one_iff_eq hx.ne').mp he).symm)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hh := mul_lt_mul_of_pos_left h hx
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hh
  linarith

theorem solution {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C] (p : A × (B × C) → ℝ) (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) :
    let ab := fun a b => ∑ c, p (a, (b, c))
    let bc := fun b c => ∑ a, p (a, (b, c))
    let pb := fun b => ∑ a, ∑ c, p (a, (b, c))
    let gap := shannonNats (fun x : A × B => ab x.1 x.2) +
      shannonNats (fun x : B × C => bc x.1 x.2) - shannonNats p - shannonNats pb
    0 ≤ gap ∧
    (gap = 0 ↔ ∀ a b c, p (a, (b, c)) = ab a b * bc b c / pb b) ∧
    (gap = 0 ↔ ∀ a b c, Real.log (p (a, (b, c))) - Real.log (ab a b) =
      Real.log (bc b c) - Real.log (pb b)) ∧
    (gap = 0 ↔ ∀ a b c, p (a, (b, c)) / ab a b = bc b c / pb b) := by
  let u (a : A) (b : B) := ∑ c, p (a,b,c)
  let v (b : B) (c : C) := ∑ a, p (a,b,c)
  let r (b : B) := ∑ a, u a b
  let q (z : A × B × C) := u z.1 z.2.1 * v z.2.1 z.2.2 / r z.2.1
  have hu (a b) : 0 < u a b := Finset.sum_pos (fun c _ => hp _) Finset.univ_nonempty
  have hv (b c) : 0 < v b c := Finset.sum_pos (fun a _ => hp _) Finset.univ_nonempty
  have hr (b) : 0 < r b := Finset.sum_pos (fun a _ => hu a b) Finset.univ_nonempty
  have hq (z) : 0 < q z := div_pos (mul_pos (hu _ _) (hv _ _)) (hr _)
  have qm (a b) : ∑ c, q (a,b,c) = u a b := by
    have h : ∑ c, v b c = r b := Finset.sum_comm
    simp only [q, ← Finset.sum_div, ← Finset.mul_sum, h, mul_div_cancel_right₀ _ (hr b).ne']
  have eq : ∑ z, q z = ∑ z, p z := by
    simp only [Fintype.sum_prod_type, qm]; rfl
  let k z := p z * Real.log (p z) - p z * Real.log (q z) - (p z - q z)
  have kk (z) : 0 ≤ k z ∧ (k z = 0 ↔ p z = q z) := by
    by_cases e : p z = q z
    · simp [k, e]
    have h : 0 < k z := scalarStrict (hp z) (hq z) e
    exact ⟨h.le, iff_of_false h.ne' e⟩
  let g := shannonNats (fun z : A × B => u z.1 z.2) + shannonNats (fun z : B × C => v z.1 z.2)
    - shannonNats p - shannonNats r
  have a1 : ∑ z, p z * Real.log (u z.1 z.2.1) = ∑ z : A × B, u z.1 z.2 * Real.log (u z.1 z.2) := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul]; rfl
  have a2 : ∑ z, p z * Real.log (v z.2.1 z.2.2) = ∑ z : B × C, v z.1 z.2 * Real.log (v z.1 z.2) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]; rfl
  have a3 : ∑ z, p z * Real.log (r z.2.1) = ∑ b, r b * Real.log (r b) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]; rfl
  have qlog (z) : Real.log (q z) = Real.log (u z.1 z.2.1) + Real.log (v z.2.1 z.2.2) - Real.log (r z.2.1) := by
    unfold q
    rw [Real.log_div (mul_pos (hu _ _) (hv _ _)).ne' (hr _).ne', Real.log_mul (hu _ _).ne' (hv _ _).ne']
  have gap : g = ∑ z, k z := by
    simp only [g, shannonNats, k, qlog, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, a1,a2,a3,eq]
    ring
  have zero : g = 0 ↔ ∀ a b c, p (a,b,c) = u a b * v b c / r b := by
    rw [gap, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (kk i).1)]
    exact ⟨fun h a b c => (kk _).2.mp (h (a,b,c) (Finset.mem_univ _)),
      fun h ⟨a,b,c⟩ _ => (kk _).2.mpr (h a b c)⟩
  have rat : g = 0 ↔ ∀ a b c, p (a,b,c) / u a b = v b c / r b := by
    rw [zero]
    exact forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => by
      rw [div_eq_iff (hu a b).ne', mul_comm (_ / _), ← mul_div_assoc]
  have gn : 0 ≤ g := by rw [gap]; exact Finset.sum_nonneg (fun z _ => (kk z).1)
  refine ⟨gn, zero, rat.trans ?_, rat⟩
  exact forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => by
    change _ ↔ Real.log (p (a,b,c)) - Real.log (u a b) = Real.log (v b c) - Real.log (r b)
    rw [← Real.log_div (hp _).ne' (hu _ _).ne', ← Real.log_div (hv _ _).ne' (hr _).ne']
    exact (Real.log_injOn_pos.eq_iff (div_pos (hp _) (hu _ _)) (div_pos (hv _ _) (hr _))).symm

end
