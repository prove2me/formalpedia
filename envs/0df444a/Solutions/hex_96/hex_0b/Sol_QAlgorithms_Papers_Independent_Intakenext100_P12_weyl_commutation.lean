-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P12.weyl_commutation
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T11:33:01.874037+00:00
-- url     : https://prove2.me/submissions/31b9e227-44fa-4a45-abc7-ff254dbe7391

import Definitions.hex_98.hex_19.Def_QAlgorithms_Papers_Independent_Intakenext100_P12
noncomputable section

open scoped BigOperators

open MeasureTheory Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P12


namespace WeylProof
open Real Finset
lemma add (x y : ℝ) : cisPhase x * cisPhase y = cisPhase (x + y) := by
  simp [cisPhase,mul_add,Complex.exp_add]

lemma integral (t : ℝ) : cisPhase (2 * π * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [cisPhase,Complex.exp_eq_one_iff]
  apply exists_congr
  intro k
  push_cast
  constructor
  · intro h
    have h' : (t : ℂ) * (2 * π * Complex.I) = (k : ℂ) * (2 * π * Complex.I) := by
      rw [← h]; ring
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e := mul_right_cancel₀ (by exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) h'
    exact_mod_cast e
  · intro h
    rw [h]; push_cast; ring

lemma commute (N : ℕ) (v w : Phase N → ℝ) (psi : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) :
    schrodingerDisplacement N v (schrodingerDisplacement N w psi) x =
    cisPhase (2 * π * gkpPair N v w) *
      schrodingerDisplacement N w (schrodingerDisplacement N v psi) x := by
  let r := √(2 * π)
  have hr : r^2 = 2 * π := Real.sq_sqrt (by positivity)
  have eq : (fun i => x i + r * v (.inl i) + r * w (.inl i)) =
      (fun i => x i + r * w (.inl i) + r * v (.inl i)) := by
    funext i; ring
  unfold schrodingerDisplacement
  simp only [← mul_assoc,add]
  rw [eq]
  congr 2
  unfold gkpPair QAlgorithms.Papers.Independent.Frontier30.P10.symplecticPair
  simp only [← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [r] at hr ⊢
  linear_combination (v (.inl i) * w (.inr i) - v (.inr i) * w (.inl i)) * hr
end WeylProof

theorem solution (N : ℕ) (hN : 0 < N) (v w : Phase N → ℝ) :
    (∀ psi x, schrodingerDisplacement N v (schrodingerDisplacement N w psi) x =
      cisPhase (2 * Real.pi * gkpPair N v w) * schrodingerDisplacement N w (schrodingerDisplacement N v psi) x) ∧
    ((∀ psi, schrodingerDisplacement N v (schrodingerDisplacement N w psi) = schrodingerDisplacement N w (schrodingerDisplacement N v psi)) ↔
      ∃ k : ℤ, gkpPair N v w = k) := by
  have _h := hN
  refine ⟨WeylProof.commute N v w,?_⟩
  rw [← WeylProof.integral]
  constructor
  · intro h
    let psi : (Fin N → ℝ) → ℂ := fun _ => 1
    have e := WeylProof.commute N v w psi 0
    rw [h psi] at e
    have nz : schrodingerDisplacement N w (schrodingerDisplacement N v psi) 0 ≠ 0 := by
      simp [schrodingerDisplacement,cisPhase,psi,Complex.exp_ne_zero]
    exact (mul_right_cancel₀ nz (e.symm.trans (one_mul _).symm))
  · intro h psi
    funext x
    rw [WeylProof.commute,h,one_mul]

end
