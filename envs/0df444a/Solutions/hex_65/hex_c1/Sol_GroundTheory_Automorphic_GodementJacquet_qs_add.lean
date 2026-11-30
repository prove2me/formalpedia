-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.qs_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:18:56.356168+00:00
-- url     : https://prove2.me/submissions/50d8d294-17cd-49ff-9b3f-0005d4363c27

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Theorems.hex_71.hex_6d.Thm_GroundTheory_LocalField_residueCard_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (a b : ℂ) : qs F (a + b) = qs F a * qs F b := by
  rw [qs, qs, qs, neg_add, Complex.cpow_add _ _
    (Nat.cast_ne_zero.2 LocalField.residueCard_ne_zero)]
end GroundTheory.Automorphic.GodementJacquet
