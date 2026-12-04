-- Prove2me | solution 1 for GlobalTheory.OntoChain.glCast_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:45.02699+00:00
-- url     : https://prove2.me/submissions/106f61fa-57ef-463f-bb0d-f216b383e8bd

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
variable {k : Type} [Field k] {r n : ℕ}
namespace GlobalTheory.OntoChain
theorem _root_.solution (hr : r = n + 1) (h : GL (Fin (n + 1)) k) (i j : Fin r) :
    (glCast hr h : Matrix (Fin r) (Fin r) k) i j =
      (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.cast hr i) (Fin.cast hr j) := rfl
end GlobalTheory.OntoChain
