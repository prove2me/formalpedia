-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell.measurable_tailH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:32:22.968332+00:00
-- url     : https://prove2.me/submissions/77087dc9-503f-40e2-bb55-07d66f83fd34

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_34.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCellOpenIndependent
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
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
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStage GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] {α : Type} [MeasurableSpace α]
  [MeasurableMul₂ (R ⊗[F] E)] [MeasurableAdd₂ (R ⊗[F] E)] [MeasurableSub₂ (R ⊗[F] E)]
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell
theorem _root_.solution {M : ℕ} {x : α → Fin (M + 2) → R ⊗[F] E} (hx : Measurable x) :
    Measurable fun p => tailH (x p) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ.succ).comp hx
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell
