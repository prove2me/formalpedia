-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.continuous_finMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:35:19.308126+00:00
-- url     : https://prove2.me/submissions/855daff5-3d4c-4004-960f-08ef9138d858

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Theorems.hex_02.hex_95.Thm_GroundTheory_Automorphic_GodementSection_finMod_eq
import Theorems.hex_37.hex_55.Thm_GroundTheory_Global_IdeleGroup_continuous_finiteModule
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Global_IdeleGroup_continuous_ofFinite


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
theorem _root_.solution : Continuous (finMod (K := K)) :=
  (continuous_finiteModule.comp continuous_ofFinite).congr fun b ↦ (finMod_eq b).symm
end GroundTheory.Automorphic.GodementSection
