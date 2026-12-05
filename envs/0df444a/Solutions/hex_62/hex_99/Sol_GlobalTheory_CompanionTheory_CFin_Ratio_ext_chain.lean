-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.ext_chain
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:09.025304+00:00
-- url     : https://prove2.me/submissions/a5fea7b6-4ad6-485d-b4a2-6f4a04d008ed

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Theorems.hex_d2.hex_c3.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_nondeep
import Theorems.hex_f3.hex_73.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_up
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
theorem solution (hc : 0 < c) (ht1 : 1 ≤ t₁) (ht : t ∈ cone r c) (i : ℕ) :
    ∀ k, i + k ≤ r → (∀ j (hj : j < r), i ≤ j → j < i + k → (⟨j, hj⟩ : Fin r) ∉ deep t₁ t) →
    ext t i ≤ (t₁ / (min c 1) ^ r) ^ k * ext t (i + k) ∧
      ext t (i + k) ≤ ((min c 1)⁻¹) ^ k * ext t i := by
  have hc' : 0 < min c 1 := lt_min hc one_pos
  have hR0 : 0 ≤ t₁ / (min c 1) ^ r := div_nonneg (by linarith) (pow_pos hc' r).le
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hk hS
    obtain ⟨h1, h2⟩ := ih (by omega) (fun j hj a b => hS j hj a (by omega))
    have s1 := ext_nondeep hc ht1 ht (j := i + k) (by omega) (hS (i + k) (by omega) (by omega) (by omega))
    have s2 := ext_up hc ht (j := i + k) (by omega)
    show ext t i ≤ (t₁ / (min c 1) ^ r) ^ (k + 1) * ext t (i + k + 1) ∧
      ext t (i + k + 1) ≤ ((min c 1)⁻¹) ^ (k + 1) * ext t i
    constructor
    · calc ext t i ≤ (t₁ / (min c 1) ^ r) ^ k * ext t (i + k) := h1
        _ ≤ (t₁ / (min c 1) ^ r) ^ k * (t₁ / (min c 1) ^ r * ext t (i + k + 1)) :=
          mul_le_mul_of_nonneg_left s1 (pow_nonneg hR0 _)
        _ = _ := by ring
    · calc ext t (i + k + 1) ≤ (min c 1)⁻¹ * ext t (i + k) := s2
        _ ≤ (min c 1)⁻¹ * (((min c 1)⁻¹) ^ k * ext t i) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc'.le)
        _ = _ := by ring
