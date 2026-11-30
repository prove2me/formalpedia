-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.modPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:48:29.310025+00:00
-- url     : https://prove2.me/submissions/5d833b0a-5572-46b8-be82-e713e32cb60f

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Theorems.hex_6e.hex_19.Thm_GroundTheory_Automorphic_GodementSection_infMod_pos
import Theorems.hex_85.hex_ec.Thm_GroundTheory_Automorphic_GodementSection_finMod_pos
import Theorems.hex_ba.hex_d9.Thm_GroundTheory_Automorphic_GodementSection_ideleModule_eq_infMod_mul_finMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (x : IdeleGroup K) (s : ℂ) :
    modPow x s = ((infMod (toInfinite K x) : ℝ) : ℂ) ^ s * ((finMod (toFinite K x) : ℝ) : ℂ) ^ s := by
  rw [modPow, ideleModule_eq_infMod_mul_finMod, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (infMod_pos _).le (finMod_pos _).le s
end GroundTheory.Automorphic.GodementSection
