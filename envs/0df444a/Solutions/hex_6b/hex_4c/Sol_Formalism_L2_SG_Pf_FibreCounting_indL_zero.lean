-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.indL_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:30:13.390764+00:00
-- url     : https://prove2.me/submissions/6ce23861-fc3c-4c92-98b2-b8c99d916501

import Mathlib
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Definitions.hex_bc.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PerpIffOrth
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_a7.hex_a5.Thm_Formalism_L2_SG_Pf_FibreCounting_indL_mk
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T T' : D.host.E} {F : FlagG (VS D) D.R.rS T} (F0' : FlagG (VS D) D.R.rS T')
variable {F0'}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution (f : (VS D).V →ₗ[D.host.E] (VS D).V) (hP : ∀ y ∈ perpS (VS D) F0'.X, f y ∈ perpS (VS D) F0'.X)
    (hX : ∀ y ∈ F0'.X, f y ∈ F0'.X) (h : ∀ y, f y = 0) : indL F0' f hP hX = 0 := by
  refine LinearMap.ext fun w => ?_
  induction w using Submodule.Quotient.induction_on with
  | H x =>
    rw [indL_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    show f x ∈ F0'.X
    rw [h]; exact zero_mem _
end Formalism.L2.SG.Pf.FibreCounting
