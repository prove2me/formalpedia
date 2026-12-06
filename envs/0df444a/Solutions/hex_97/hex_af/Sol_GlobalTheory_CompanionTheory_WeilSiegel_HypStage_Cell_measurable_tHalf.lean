-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell.measurable_tHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:41:02.888786+00:00
-- url     : https://prove2.me/submissions/5f5a015b-4ece-440b-8ad8-f8a2bb842d91

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_34.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCellOpenIndependent
import Theorems.hex_25.hex_e3.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_Cell_measurable_hR
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_33.hex_4f.Thm_PI_VolStabSW_HasDens_const_mul
import Theorems.hex_f1.hex_54.Thm_PI_VolStabS_HasDens_const_mul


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
theorem _root_.solution (σ : E →ₐ[F] E) (hsig : Measurable (sigR R σ)) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    {x : α → Fin (M + 2) → R ⊗[F] E} (hx : Measurable x) :
    Measurable fun p => tHalf R σ J (x p) :=
  (measurable_hR R σ hsig (hypOne J) hx hx).const_mul _
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell
