-- Prove2me | solution 1 for GlobalTheory.Count.PerpStep.nd_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:29:52.227981+00:00
-- url     : https://prove2.me/submissions/a43635bd-52fb-45f0-a199-314bccc887ea

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_96.hex_b6.Thm_Formalism_HN_DualPolygon_sat_exists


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
namespace GlobalTheory.Count.PerpStep
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) {A N : Submodule (𝓞 K) V} (hA : A.FG) (h : N ≤ A) :
    ∃ N', N ≤ N' ∧ IsSat (Formalism.HermitianLatticesTheory.realize b X) A N' ∧
      rk (Formalism.HermitianLatticesTheory.realize b X) N' = rk (Formalism.HermitianLatticesTheory.realize b X) N ∧ nd b X N ≤ nd b X N' := by
  obtain ⟨N', h1, h2, h3, h4⟩ := DualPolygon.sat_exists b X hX A hA N h
  refine ⟨N', h1, h2, h3, ?_⟩
  unfold nd
  rw [h3]
  linarith
end GlobalTheory.Count.PerpStep
