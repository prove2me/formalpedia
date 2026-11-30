-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.toIdele_eq_finChar_mul_infChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:35:04.44748+00:00
-- url     : https://prove2.me/submissions/920b0528-5ffe-406d-8d69-88c709a9695e

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Theorems.hex_f9.hex_8a.Thm_GroundTheory_Global_IdeleGroup_ofFinite_mul_ofInfinite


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
theorem _root_.solution (χ : HeckeCharacter K) (x : IdeleGroup K) :
    χ.toIdele x = finChar χ (toFinite K x) * infChar χ (toInfinite K x) := by
  rw [finChar, infChar, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul,
    ofFinite_mul_ofInfinite]
end GroundTheory.Automorphic.GodementSection
