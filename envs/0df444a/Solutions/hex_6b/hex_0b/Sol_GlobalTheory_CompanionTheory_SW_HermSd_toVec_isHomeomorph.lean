-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermSd.toVec_isHomeomorph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:41:42.777091+00:00
-- url     : https://prove2.me/submissions/32d009b8-c420-4538-9e58-1ee338e8c844

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_55.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeightStatement
import Definitions.hex_9d.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquivStatement
import Definitions.hex_3c.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasures
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_86.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_TopK_topTens_props
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ)
variable (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
include hcm
namespace GlobalTheory.CompanionTheory.SW.HermSd
theorem _root_.solution {d : ℕ} (b : Module.Basis (Fin d) F E) (n : ℕ) :
    IsHomeomorph (toVec R b n) := by
  obtain ⟨-, -, -, -, -, -, t7, -, -, -⟩ := GlobalTheory.CompanionTheory.SW.TopK.topTens_props F E σ hcm R
  let cK : R ⊗[F] E ≃ₜ (Fin d → R) := (t7 d b).homeomorph _
  let A2 : ({p : Fin n × Fin n // p.1 < p.2} → Fin d → R) ≃ₜ
      ({p : Fin n × Fin n // p.1 < p.2} × Fin d → R) :=
    { (Equiv.curry {p : Fin n × Fin n // p.1 < p.2} (Fin d) R).symm with
      continuous_toFun := continuous_pi fun q => (continuous_apply q.2).comp (continuous_apply q.1)
      continuous_invFun := continuous_pi fun p => continuous_pi fun k => continuous_apply (p, k) }
  let A := ((Homeomorph.refl (Fin n → R)).prodCongr (Homeomorph.piCongrRight fun _ => cK)).trans
    (((Homeomorph.refl (Fin n → R)).prodCongr A2).trans
      (Homeomorph.sumArrowHomeomorphProdArrow).symm)
  have : toVec R b n = A := by
    funext x i
    cases i with
    | inl i => rfl
    | inr q => rfl
  rw [this]
  exact A.isHomeomorph
end GlobalTheory.CompanionTheory.SW.HermSd
