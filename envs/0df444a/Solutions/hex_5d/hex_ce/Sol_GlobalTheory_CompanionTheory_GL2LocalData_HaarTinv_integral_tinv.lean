-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv.integral_tinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:21.390592+00:00
-- url     : https://prove2.me/submissions/8a2b98c3-ed19-4673-8219-1c58770e7e75

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_25.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableTinvIff
import Theorems.hex_b6.hex_a4.Thm_GlobalTheory_CompanionTheory_GL2LocalData_HaarTinv_map_tinv_hG
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : AddChar F Circle)
    (f : GL (Fin 2) F → E) : ∫ g, f (tinv g) ∂LFS.hG ψ = ∫ g, f g ∂LFS.hG ψ := by
  have he : MeasurableEmbedding (tinv : GL (Fin 2) F → GL (Fin 2) F) :=
    (tinvHomeo (F := F)).measurableEmbedding
  conv_rhs => rw [← map_tinv_hG ψ]
  exact (he.integral_map f).symm
end GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv
