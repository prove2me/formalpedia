-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.exists_unitary_translate_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:04:03.467272+00:00
-- url     : https://prove2.me/submissions/ff6cce95-006a-455b-8897-5ab49eda847c

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
import Theorems.hex_61.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_gramOf_mul
import Theorems.hex_ae.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_exists_col_ops

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution :
    ∀ (N j : ℕ), j ≤ N → ∀ g : Matrix (Fin N) (Fin N) ℂ, InFlagDomain N j g →
      ∃ u b : Matrix (Fin N) (Fin N) ℂ,
        gramOf (sigForm N j) u = diagonal (fun i => ((sigForm N j i : ℝ) : ℂ)) ∧
        b.BlockTriangular id ∧ IsUnit b.det ∧ u * g = b := by
  intro N j _ g hg
  obtain ⟨c, hc, hcu, hA⟩ := GramSchmidtFlag.exists_col_ops N j g hg N le_rfl
  have hvu : IsUnit (g * c).det := by
    rw [det_mul]
    exact hg.1.mul hcu
  have hv : gramOf (sigForm N j) (g * c) = diagonal (fun i => ((sigForm N j i : ℝ) : ℂ)) := by
    ext i m
    rw [hA i m i.2, diagonal_apply]
  refine ⟨(g * c)⁻¹, c⁻¹, ?_, ?_, isUnit_nonsing_inv_det c hcu, ?_⟩
  · have h1 := GramSchmidtFlag.gramOf_mul (sigForm N j) (g * c) (g * c)⁻¹
    rw [mul_nonsing_inv _ hvu, hv] at h1
    have h2 : gramOf (sigForm N j) (1 : Matrix (Fin N) (Fin N) ℂ) =
        diagonal (fun i => ((sigForm N j i : ℝ) : ℂ)) := by
      simp [gramOf]
    rw [h2] at h1
    exact h1.symm
  · haveI := invertibleOfIsUnitDet c hcu
    exact blockTriangular_inv_of_blockTriangular hc
  · rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul g hg.1, Matrix.mul_one]
end GlobalTheory.CompanionTheory.Ar.PB
