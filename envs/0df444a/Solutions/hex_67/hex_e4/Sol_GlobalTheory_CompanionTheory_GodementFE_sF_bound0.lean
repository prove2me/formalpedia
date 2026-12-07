-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.sF_bound0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:30.956899+00:00
-- url     : https://prove2.me/submissions/ecfe2ce0-8990-4d59-bea2-6a69b191048d

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_psiC
import Theorems.hex_9a.hex_22.Thm_GlobalTheory_CompanionTheory_GodementFE_schw_bound
import Theorems.hex_e4.hex_39.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_sq_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (f : SchwartzMap (Fin 2 → ℂ) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : ℂ, ‖sF f x ξ‖ ≤ C * dd x := by
  obtain ⟨C, hC, hb⟩ := schw_bound f
  have hJ : 0 ≤ ∫ u : ℂ, dd u ^ 2 := integral_nonneg fun u => by positivity
  refine ⟨C * ∫ u : ℂ, dd u ^ 2, by positivity, fun x ξ => ?_⟩
  have h1 : ‖sF f x ξ‖ ≤ ∫ u : ℂ, C * dd x * dd u ^ 2 := by
    refine norm_integral_le_of_norm_le (dd_sq_int.const_mul _) (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_psiC, mul_one]
    calc ‖f ![x, u]‖ ≤ C * (dd x * dd u ^ 2) := hb x u
      _ = _ := by ring
  rw [integral_const_mul] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring
end GlobalTheory.CompanionTheory.GodementFE
