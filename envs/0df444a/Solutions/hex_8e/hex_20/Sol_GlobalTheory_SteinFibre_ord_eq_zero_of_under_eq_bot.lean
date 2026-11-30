-- Prove2me | solution 1 for GlobalTheory.SteinFibre.ord_eq_zero_of_under_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:12.096923+00:00
-- url     : https://prove2.me/submissions/1d38e592-42e7-4e13-b9a4-1ed6cd272e6a

import Mathlib
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_SteinFibre_mem_under_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] (z : X)
    (a : Γ(X, ⊤)) (hz : under z = ⊥) (ha : a ≠ 0) :
    Scheme.ord (algebraMap Γ(X, ⊤) X.functionField a) z = 0 := by
  have hu : IsUnit (X.presheaf.germ ⊤ z trivial a) := by
    by_contra h
    have : a ∈ under z := (mem_under_iff z a).2 h
    rw [hz] at this
    exact ha this
  have hzV : z ∈ X.basicOpen a := (X.mem_basicOpen a z trivial).2 hu
  haveI : Nonempty (X.basicOpen a) := ⟨⟨z, hzV⟩⟩
  have h1 := Scheme.ord_of_isUnit (U := X.basicOpen a) (f := X.presheaf.map (homOfLE le_top).op a)
    (X.toRingedSpace.isUnit_res_basicOpen a) hzV
  rw [← h1]
  congr 1
  exact (X.presheaf.germ_res_apply (homOfLE le_top) _ _ a).symm
end GlobalTheory.SteinFibre
