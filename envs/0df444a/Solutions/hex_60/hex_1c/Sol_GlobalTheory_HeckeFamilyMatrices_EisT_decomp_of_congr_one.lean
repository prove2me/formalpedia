-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.decomp_of_congr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:08:23.378894+00:00
-- url     : https://prove2.me/submissions/e35abaf1-06d2-49bf-b4d0-5ff94e4a1e9a

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution (M q : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ) (hq : q.Prime) (hqM : (M : ℤ) ∣ (q : ℤ) - 1)
    (hdet : B.det = q) (h0 : (M : ℤ) ∣ B 0 0 - 1) (h1 : (M : ℤ) ∣ B 1 0) :
    ∃ e : SL(2, ℤ), e ∈ Gamma M ∧ ∃ b : ℤ,
      B = mat e * (if (q : ℤ) ∣ B 0 0 ∧ (q : ℤ) ∣ B 1 0 then !![(q : ℤ), b; 0, 1] else !![1, b; 0, (q : ℤ)]) := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [Matrix.det_fin_two] at hdet
  have aux : ∀ p t : ℤ, IsCoprime p t → (M : ℤ) ∣ p - 1 → (M : ℤ) ∣ t →
      ∃ e : SL(2, ℤ), e ∈ Gamma M ∧ e 0 0 = p ∧ e 1 0 = t := by
    rintro p t ⟨α, β, h⟩ ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨⟨!![p, β * (p - 1); t, α + β * t], by rw [Matrix.det_fin_two_of]; linear_combination h⟩, ?_, rfl, rfl⟩
    have hp : (p : ZMod M) = 1 := by
      rw [show p = 1 + M * x by linarith]; simp
    have ht : (t : ZMod M) = 0 := by rw [hy]; simp
    have hα : (α : ZMod M) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod M)) h
      simpa [hp, ht] using this
    refine Gamma_mem.2 ?_
    simp [hp, ht, hα]
  split_ifs with h
  · obtain ⟨⟨p, hp⟩, ⟨t, ht⟩⟩ := h
    have hc : B 1 1 * p + (-B 0 1) * t = 1 := by
      apply mul_left_cancel₀ hq0
      rw [hp, ht] at hdet
      linear_combination hdet
    obtain ⟨e, he, e0, e1⟩ := aux p t ⟨_, _, hc⟩
      (by rw [show p - 1 = (B 0 0 - 1) - ((q : ℤ) - 1) * p by rw [hp]; ring]
          exact dvd_sub h0 (hqM.mul_right _))
      (by rw [show t = B 1 0 - ((q : ℤ) - 1) * t by rw [ht]; ring]
          exact dvd_sub h1 (hqM.mul_right _))
    have hd : e 0 0 * e 1 1 - e 0 1 * e 1 0 = 1 := by
      have := e.2; rwa [Matrix.det_fin_two] at this
    rw [e0, e1] at hd
    refine ⟨e, he, e 1 1 * B 0 1 - e 0 1 * B 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e0, e1]
    · rw [hp]; ring
    · linear_combination (-B 0 1) * hd - e 0 1 * hc + 2 * e 0 1 * hc
    · rw [ht]; ring
    · linear_combination (-B 1 1) * hd + e 1 1 * hc
  · have hc : IsCoprime (B 0 0) (B 1 0) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hg : ((Int.gcd (B 0 0) (B 1 0) : ℕ) : ℤ) ∣ (q : ℤ) := by
        rw [← hdet]
        exact dvd_sub ((Int.gcd_dvd_left ..).mul_right _) ((Int.gcd_dvd_right ..).mul_left _)
      rcases (Nat.dvd_prime hq).1 (by exact_mod_cast hg) with h2 | h2
      · exact h2
      · exact absurd ⟨h2 ▸ Int.gcd_dvd_left .., h2 ▸ Int.gcd_dvd_right ..⟩ h
    obtain ⟨e, he, e0, e1⟩ := aux _ _ hc h0 h1
    have hd : e 0 0 * e 1 1 - e 0 1 * e 1 0 = 1 := by
      have := e.2; rwa [Matrix.det_fin_two] at this
    rw [e0, e1] at hd
    refine ⟨e, he, e 1 1 * B 0 1 - e 0 1 * B 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e0, e1]
    · linear_combination (-B 0 1) * hd + e 0 1 * hdet
    · linear_combination (-B 1 1) * hd + e 1 1 * hdet
end GlobalTheory.HeckeFamilyMatrices.EisT
