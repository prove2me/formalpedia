-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.toIdele_eq_cpow_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:04:16.917679+00:00
-- url     : https://prove2.me/submissions/2ab35ce7-12c7-433e-bea5-bf1b787d5cf4

import Mathlib
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Asymptotics
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (t : ℝ)
    (hχ : ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ ((t : ℂ) * I) = 1)
    (x : IdeleGroup K) :
    (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ (((-t : ℝ) : ℂ) * I) := by
  have hm : ((ideleModule K x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (ideleModule K x).2.ne'
  have e : ((-t : ℝ) : ℂ) * I = -((t : ℂ) * I) := by push_cast; ring
  rw [e]
  calc (χ.toIdele x : ℂ) = (χ.toIdele x : ℂ) * (((ideleModule K x : ℝ) : ℂ) ^ ((t : ℂ) * I) *
        ((ideleModule K x : ℝ) : ℂ) ^ (-((t : ℂ) * I))) := by
        rw [← cpow_add _ _ hm, add_neg_cancel, cpow_zero, mul_one]
    _ = _ := by rw [← mul_assoc, hχ x, one_mul]
end GroundTheory.Global.HeckeCharacter
