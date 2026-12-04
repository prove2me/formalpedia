-- Prove2me | solution 1 for GroundTheory.Global.thetaIntegrand_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:28.313451+00:00
-- url     : https://prove2.me/submissions/faa20221-e1e3-4a7b-aa52-edf646aabe53

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Theorems.hex_2c.hex_84.Thm_GroundTheory_Global_adelicTheta_eq
import Theorems.hex_fc.hex_7c.Thm_GroundTheory_Global_toIdele_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) (t : {r : ℝ // 0 < r}) (u : normOneSubgroup K) :
    thetaIntegrand w F χ t⁻¹ u =
      ((t : ℝ) : ℂ) * thetaIntegrand w (adelicFourier K F) χ⁻¹ t u⁻¹ := by
  unfold thetaIntegrand
  have hmod : (ideleModule K (moduleSection w t⁻¹ * (u : IdeleGroup K)) : ℝ) = (t : ℝ)⁻¹ := by
    have hu : ideleModule K (u : IdeleGroup K) = 1 := u.2
    rw [map_mul, hu, mul_one, ideleModule_moduleSection]
    rfl
  have hinv : (moduleSection w t⁻¹ * (u : IdeleGroup K))⁻¹ =
      moduleSection w t * ((u⁻¹ : normOneSubgroup K) : IdeleGroup K) := by
    rw [mul_inv, map_inv, inv_inv, InvMemClass.coe_inv, mul_comm]
  have hχ : (χ.toIdele (u : IdeleGroup K) : ℂ) =
      ((χ⁻¹).toIdele ((u⁻¹ : normOneSubgroup K) : IdeleGroup K) : ℂ) := by
    rw [toIdele_inv, InvMemClass.coe_inv, map_inv, inv_inv]
  rw [adelicTheta_eq hF, hmod, hinv, hχ, Complex.ofReal_inv, inv_inv]
  ring
end GroundTheory.Global
