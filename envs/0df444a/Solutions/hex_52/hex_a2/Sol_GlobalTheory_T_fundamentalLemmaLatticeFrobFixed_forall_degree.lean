-- Prove2me | solution 1 for GlobalTheory.T.fundamentalLemmaLatticeFrobFixed_forall_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:30:54.161229+00:00
-- url     : https://prove2.me/submissions/c1609f7b-52b4-4c27-be9e-f818338f0b5c

import Mathlib
import Definitions.hex_03.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeFrobFixedForallDegree
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_bb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeFrobFixedForallDegreeStatement
import Theorems.hex_7e.hex_e1.Thm_GlobalTheory_PMon_flAt_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ r : ℕ, FLAt r := by
  first | exact @GlobalTheory.PMon.flAt_all | exact GlobalTheory.PMon.flAt_all | (intros; apply GlobalTheory.PMon.flAt_all <;> assumption)
end _root_.GlobalTheory.T
