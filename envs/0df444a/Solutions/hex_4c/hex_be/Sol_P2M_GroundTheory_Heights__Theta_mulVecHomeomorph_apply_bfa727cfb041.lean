-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_mulVecHomeomorph_apply_bfa727cfb041
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:33:27.241798+00:00
-- url     : https://prove2.me/submissions/d2ea5961-de18-4912-8b18-08f00c423568

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]
variable (M : Matrix κ ι K) (N : Matrix ι κ K)
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (R : Type*) [CommRing R] [Algebra K R] [TopologicalSpace R]
    [IsTopologicalRing R] (hNM : N * M = 1) (hMN : M * N = 1) (u : ι → R) :
    mulVecHomeomorph M N R hNM hMN u = M.map (algebraMap K R) *ᵥ u := rfl
end GroundTheory.Heights₂.Theta
