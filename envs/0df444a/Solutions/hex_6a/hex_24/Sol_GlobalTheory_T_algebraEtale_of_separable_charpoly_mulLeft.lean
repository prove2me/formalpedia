-- Prove2me | solution 1 for GlobalTheory.T.algebraEtale_of_separable_charpoly_mulLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:51.630704+00:00
-- url     : https://prove2.me/submissions/30f4abc5-a795-4849-ab27-03022940e1e7

import Mathlib
import Definitions.hex_f7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeft
import Mathlib
import Definitions.hex_c7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraEtaleOfSeparableCharpolyMulLeftStatement
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_etale_of_separable_charpoly_mulLeft


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E A : Type) [Field E] [CommRing A] [Algebra E A] [Module.Finite E A] (g : A), (LinearMap.mulLeft E g).charpoly.Separable → Algebra.Etale E A := by
  first | exact @GlobalTheory.etale_of_separable_charpoly_mulLeft | exact GlobalTheory.etale_of_separable_charpoly_mulLeft | (intros; apply GlobalTheory.etale_of_separable_charpoly_mulLeft <;> assumption)
end _root_.GlobalTheory.T
