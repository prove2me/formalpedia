-- Prove2me | solution 1 for GroundTheory.Global.classChar_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:46:58.234478+00:00
-- url     : https://prove2.me/submissions/6c1e43c7-0886-491c-94ff-e951029d18b5

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Theorems.hex_31.hex_ff.Thm_GroundTheory_Global_classChar_toIdele
import Theorems.hex_fa.hex_9f.Thm_GroundTheory_Global_HeckeCharacter_toIdele_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {G : Type*} [CommGroup G] [Finite G] (q : IdeleGroup K →* G)
  (hq : IsOpen (q.ker : Set (IdeleGroup K))) (hK : (IdeleGroup.diagonal K).range ≤ q.ker)
include hq hK
namespace GroundTheory.Global
theorem _root_.solution (hqs : Function.Surjective q) {φ : AddChar (Additive G) ℂ} (hφ : φ ≠ 0) :
    classChar q hq hK φ ≠ 1 := by
  obtain ⟨a, ha⟩ := AddChar.ne_zero_iff.1 hφ
  obtain ⟨x, hx⟩ := hqs (Additive.toMul a)
  intro h1
  apply ha
  have h := classChar_toIdele q hq hK φ x
  rw [HeckeCharacter.toIdele_apply, h1, hx, ofMul_toMul] at h
  rw [← h]
  rfl
end GroundTheory.Global
