-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_map_mulVec_eq_086f9a925f74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:57:44.821064+00:00
-- url     : https://prove2.me/submissions/f8e3690e-abde-4e8f-bbb7-c2e78e05967a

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
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (M : Matrix κ ι R)
    (x : ι → R) : (fun k ↦ h ((M *ᵥ x) k)) = M.map h *ᵥ fun i ↦ h (x i) :=
  funext fun k ↦ RingHom.map_mulVec h M x k
end GroundTheory.Heights₂.Theta
