-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_infPartPi_mulVec_85749346d2f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:49:50.599969+00:00
-- url     : https://prove2.me/submissions/52d9b626-0764-4495-9b9d-088552c34bb9

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Theorems.hex_72.hex_e5.Thm_P2M_GroundTheory_Heights__Theta_infPartPi_eq_adeleInfHom_33d292c0846f
import Theorems.hex_8f.hex_fd.Thm_P2M_GroundTheory_Heights__Theta_adeleInfHom_algebraMap_f414cd9a59a1
import Theorems.hex_4a.hex_63.Thm_P2M_GroundTheory_Heights__Theta_map_mulVec_eq_086f9a925f74
import Theorems.hex_d5.hex_da.Thm_P2M_GroundTheory_Heights__Theta_mixedMulVecEquiv_apply_2e56e7f89b5a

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
theorem _root_.solution (hNM : N * M = 1) (hMN : M * N = 1) (x : ι → 𝔸[K]) :
    infPartPi (M.map (algebraMap K 𝔸[K]) *ᵥ x) =
      mixedMulVecEquiv M N hNM hMN (infPartPi x) := by
  have h : (⇑adeleInfHom ∘ ⇑(algebraMap K 𝔸[K])) = mixedEmbedding K :=
    funext adeleInfHom_algebraMap
  rw [infPartPi_eq_adeleInfHom, infPartPi_eq_adeleInfHom, map_mulVec_eq, Matrix.map_map, h,
    mixedMulVecEquiv_apply]
end GroundTheory.Heights₂.Theta
