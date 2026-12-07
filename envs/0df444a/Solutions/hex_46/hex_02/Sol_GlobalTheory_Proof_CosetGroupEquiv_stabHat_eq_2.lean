-- Prove2me | solution 2 for GlobalTheory.Proof.CosetGroupEquiv.stabHat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:20:20.090404+00:00
-- url     : https://prove2.me/submissions/33f83d32-e53f-4f72-8df3-8bf33f8c560c

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CosetGroupMembership
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassesDoubleCosets
import Definitions.hex_d8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CosetGroupEquiv
import Theorems.hex_35.hex_42.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CosetGroupMembership_stabHat_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.CosetGroupEquiv
open NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
theorem solution (hc : CMData F E) (S : HSpace E) (N : Submodule (𝓞 E) S.V) :
    CosetGroupMembership.stabHat hc S N = ClassesDoubleCosets.stabHat hc S N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
