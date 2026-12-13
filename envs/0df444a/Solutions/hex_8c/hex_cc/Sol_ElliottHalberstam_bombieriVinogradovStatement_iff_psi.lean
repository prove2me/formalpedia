-- Prove2me | solution 1 for ElliottHalberstam.bombieriVinogradovStatement_iff_psi
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:03.862549+00:00
-- url     : https://prove2.me/submissions/ffd2d124-1745-4b0a-9ed5-bd49e1c9822a

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_af.hex_95.Thm_ElliottHalberstam_ehLevelPsi_iff_ehLevelTheta
import Theorems.hex_5a.hex_00.Thm_ElliottHalberstam_ehLevel_of_ehLevelTheta
import Theorems.hex_e7.hex_02.Thm_ElliottHalberstam_ehLevelTheta_of_ehLevel

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The sum defining `EH(θ)` is monotone in `θ` (for `x ≥ 1`). -/
theorem sum_E_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℕ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ'⌋₊, E x q ≤ ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ E_nonneg x q
  refine Icc_subset_Icc_right (Nat.floor_le_floor ?_)
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) h

/-- `EH(θ)` implies `EH(θ')` for every `θ' ≤ θ`. -/
theorem EHLevel.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevel θ) : EHLevel θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_E_mono h (by omega)).trans (hb x hx)⟩

theorem EPsi_nonneg (x : ℝ) (q : ℕ) : 0 ≤ EPsi x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem sum_EPsi_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x ^ θ'⌋₊, EPsi x q ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q :=
  sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le hx h)))
    fun q _ _ ↦ EPsi_nonneg x q

theorem EHLevelPsi.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevelPsi θ) : EHLevelPsi θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_EPsi_mono h (by linarith)).trans (hb x hx)⟩

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem ETheta_nonneg (x : ℝ) (q : ℕ) : 0 ≤ ETheta x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem EHLevelTheta.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevelTheta θ) : EHLevelTheta θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  refine ⟨C, hC, fun x hx ↦ le_trans ?_ (hb x hx)⟩
  exact sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le (by linarith) h)))
    fun q _ _ ↦ ETheta_nonneg x q

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution :
    BombieriVinogradovStatement ↔ BombieriVinogradovStatementPsi := by
  constructor
  · intro h θ hθ
    have h1 : max θ (1 / 4) < 1 / 2 := max_lt hθ (by norm_num)
    have h2 : (0 : ℝ) < max θ (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    refine (ehLevelPsi_iff_ehLevelTheta (by linarith)).2 ?_
    exact (ehLevelTheta_of_ehLevel (θ' := (max θ (1 / 4) + 1 / 2) / 2) h2 (by linarith)
      (by linarith) (h _ (by linarith))).mono (le_max_left _ _)
  · intro h θ hθ
    have h1 : max θ (1 / 4) < 1 / 2 := max_lt hθ (by norm_num)
    have h2 : (0 : ℝ) < max θ (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h3 : EHLevelTheta ((max θ (1 / 4) + 1 / 2) / 2) :=
      (ehLevelPsi_iff_ehLevelTheta (by linarith)).1 (h _ (by linarith))
    exact (ehLevel_of_ehLevelTheta h2 (by linarith) (by linarith) h3).mono (le_max_left _ _)
