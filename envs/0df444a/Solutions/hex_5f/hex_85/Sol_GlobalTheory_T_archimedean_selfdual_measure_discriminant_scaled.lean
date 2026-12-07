-- Prove2me | solution 1 for GlobalTheory.T.archimedean_selfdual_measure_discriminant_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:06.392023+00:00
-- url     : https://prove2.me/submissions/ae032808-bd3e-47fb-8f49-471e92ecfcc0

import Mathlib
import Definitions.hex_c2.hex_b9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasureDiscriminantScaled
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_9d.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquivStatement
import Definitions.hex_6f.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasureDiscriminantScaledStatement
import Theorems.hex_94.hex_7e.Thm_GlobalTheory_CompanionTheory_SW_selfDual_psiInf_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ laminf : Measure (Ainf F), IsStdInf laminf → SelfDual (Real.toNNReal (Real.sqrt |(discr F : ℝ)|) • laminf) (fun s t => psiInf F (Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar F)) (s * t)) := by
  first | exact @GlobalTheory.CompanionTheory.SW.selfDual_psiInf_std | exact GlobalTheory.CompanionTheory.SW.selfDual_psiInf_std | (intros; apply GlobalTheory.CompanionTheory.SW.selfDual_psiInf_std <;> assumption)
end _root_.GlobalTheory.T
