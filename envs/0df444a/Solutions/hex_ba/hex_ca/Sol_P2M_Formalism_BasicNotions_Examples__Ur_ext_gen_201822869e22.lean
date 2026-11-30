-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_ext_gen_201822869e22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:46:36.203114+00:00
-- url     : https://prove2.me/submissions/aa82653f-1479-45cd-aae5-9c8969fc331a

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_83.hex_18.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_alg_9b12d021d70a
import Theorems.hex_9f.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_mem_c3593b2e6a3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
variable (M) (ζ : C)
variable {M}
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (hζ : IsIntegral M ζ) (z : ball (ext M ζ)) (hz : (z : C) = ζ)
    (x : FractionRing (ball (ext M ζ))) : ∃ p : (ball M)[X], ∃ d : ball M, d ≠ 0 ∧
    x * algebraMap (ball (ext M ζ)) _ (algebraMap (ball M) (ball (ext M ζ)) d) =
      algebraMap (ball (ext M ζ)) _ (aeval z p) := by
  have hx : iC _ x ∈ Algebra.adjoin M {ζ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ.isAlgebraic]; exact iC_mem _ x
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, hq⟩ := hx
  obtain ⟨d, hd, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (ball M)) q
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors (ball M)) q, d, nonZeroDivisors.ne_zero hd,
    (iC _).injective ?_⟩
  rw [map_mul, iC_alg, iC_alg, ← hq]
  have h2 : ((aeval z (IsLocalization.integerNormalization (nonZeroDivisors (ball M)) q) : ball (ext M ζ)) : C) =
      aeval ζ (IsLocalization.integerNormalization (nonZeroDivisors (ball M)) q) :=
    (aeval_algebraMap_apply C z _).symm.trans (congrArg (fun t => aeval t _) hz)
  rw [h2, ← aeval_map_algebraMap M, e, Algebra.smul_def, map_mul, mul_comm]
  congr 1
  exact (aeval_C ζ (algebraMap (ball M) M d)).symm
end Formalism.BasicNotions.Examples₂.Ur
