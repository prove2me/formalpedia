-- Prove2me | solution 1 for UpperTheory.V.Cm.infAt_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:04:49.46972+00:00
-- url     : https://prove2.me/submissions/2a04d567-668a-407e-9b1a-c02c7484b3e0

import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_2c.hex_f6.Thm_UpperTheory_V_Cm_infGL_entry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.Cm
theorem _root_.solution (y : GL (Fin a) (Cinf E)) (w : InfinitePlace E) (i j : Fin a) :
    (Reduction.infAt w (infGL E a y) : Matrix (Fin a) (Fin a) w.Completion) i j =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (y.val i j w) :=
  congrFun (infGL_entry y i j) w
end UpperTheory.V.Cm
