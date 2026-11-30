-- Prove2me | solution 1 for GlobalTheory.GroupAlg.ClassSum.coeff_classSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:59:03.632922+00:00
-- url     : https://prove2.me/submissions/21acdfe2-28d5-4f1d-813a-a523757b857e

import Mathlib
import Definitions.hex_7c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GroupAlg GlobalTheory.GroupAlg.ClassSum
open MonoidAlgebra
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.GroupAlg.ClassSum
theorem _root_.solution [DecidableEq (ConjClasses G)] (C : ConjClasses G) (y : G) :
    (classSum C).coeff y = if ConjClasses.mk y = C then 1 else 0 := by
  classical
  simp [classSum, coeff_sum, coeff_single, Finsupp.finset_sum_apply, Finsupp.single_apply]
end GlobalTheory.GroupAlg.ClassSum
