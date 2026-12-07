-- Prove2me | solution 2 for GroundTheory.Automorphic.GodementSection.val_symm_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:36.466622+00:00
-- url     : https://prove2.me/submissions/fdd709d6-512c-4be8-9f8d-de0c7bf7287f

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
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
theorem solution (p : (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (((IdeleGroup.prodEquiv K).symm p : IdeleGroup K) : 𝔸[K]).1 = (p.1 : InfiniteAdeleRing K) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
