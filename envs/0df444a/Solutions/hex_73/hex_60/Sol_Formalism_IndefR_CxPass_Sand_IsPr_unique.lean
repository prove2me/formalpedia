-- Prove2me | solution 1 for Formalism.IndefR.CxPass.Sand.IsPr.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:33:52.078428+00:00
-- url     : https://prove2.me/submissions/d2080e9d-1663-45b1-a37c-77d93beb9b93

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.Sand
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
namespace Formalism.IndefR.CxPass.Sand
namespace IsPr
theorem _root_.solution {H : Matrix (Fin n) (Fin n) K} (hH : ∀ x, star x ⬝ᵥ H *ᵥ x = 0 → x = 0)
    {W : Submodule K (Fin n → K)} {u p p' : Fin n → K} (h : IsPr H W u p) (h' : IsPr H W u p') :
    p = p' := by
  have hw : p' - p ∈ W := W.sub_mem h'.1 h.1
  have e : star (p' - p) ⬝ᵥ H *ᵥ (p' - p) =
      star (p' - p) ⬝ᵥ H *ᵥ (u - p) - star (p' - p) ⬝ᵥ H *ᵥ (u - p') := by
    rw [← dotProduct_sub, ← Matrix.mulVec_sub]
    congr 2
    abel
  rw [h.2 _ hw, h'.2 _ hw, sub_zero] at e
  exact (sub_eq_zero.mp (hH _ e)).symm
end IsPr
end Formalism.IndefR.CxPass.Sand
