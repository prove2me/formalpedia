-- Prove2me | solution 1 for GlobalTheory.Count.PerpStep.sat_inf_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:41.227984+00:00
-- url     : https://prove2.me/submissions/350d7f95-c881-4858-91ba-9924fb5b6161

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_fa.hex_c1.Thm_Formalism_HN_HeightGram_realize_injective
import Theorems.hex_37.hex_fe.Thm_Formalism_HN_PlaceLattice_realize_injective
import Theorems.hex_8a.hex_7e.Thm_Formalism_HN_satR_mem_zl
import Theorems.hex_88.hex_83.Thm_Formalism_HN_shiftInv_zl_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
  [DecidableEq ι] (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
omit [IsTotallyComplex K]
namespace GlobalTheory.Count.PerpStep
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) {A P Q : Submodule (𝓞 K) V}
    (hP : IsSat (Formalism.HermitianLatticesTheory.realize b X) A P) (hQ : IsSat (Formalism.HermitianLatticesTheory.realize b X) A Q) :
    IsSat (Formalism.HermitianLatticesTheory.realize b X) A (P ⊓ Q) := by
  refine ⟨inf_le_left.trans hP.1, shiftInv_zl_mono _ (inf_le_left.trans hP.1), fun x hx hx' => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (satR_mem_zl _ _ _).1 (hP.2.2 x hx
    (Submodule.span_mono (shiftInv_zl_mono _ (inf_le_left : P ⊓ Q ≤ P)) hx'))
  obtain ⟨q, hq, e⟩ := (satR_mem_zl _ _ _).1 (hQ.2.2 _ hx
    (Submodule.span_mono (shiftInv_zl_mono _ (inf_le_right : P ⊓ Q ≤ Q)) hx'))
  obtain rfl := PlaceLattice.realize_injective b X hX e
  exact (satR_mem_zl _ _ _).2 ⟨q, ⟨hp, hq⟩, rfl⟩
end GlobalTheory.Count.PerpStep
