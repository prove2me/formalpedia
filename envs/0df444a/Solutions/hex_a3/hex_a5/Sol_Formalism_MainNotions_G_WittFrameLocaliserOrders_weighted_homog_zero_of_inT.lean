-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.weighted_homog_zero_of_inT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:13.291995+00:00
-- url     : https://prove2.me/submissions/ceed79ff-e2a7-4ad5-83f0-0c4e1ac44de9

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_38.hex_e0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_normal_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {R : Type*} [CommRing R] (r : ℕ) (h : MvPolynomial (TV n' k) R)
    (hh : h ∈ supported R {v : TV n' k | IsT r v}) : IsWeightedHomogeneous (normalVariableWeight n' k r) h 0 := by
  intro d hd
  rw [weight_eq_normal_degree]
  unfold normDeg
  refine Finset.sum_eq_zero fun v hv => ?_
  have hv' : v ∈ h.vars := (mem_vars_iff_mem_support v).mpr ⟨d, mem_support_iff.mpr hd, hv⟩
  have hT : IsT r v := (mem_supported.mp hh) (Finset.mem_coe.mpr hv')
  have : ¬ IsNormal r v := by
    unfold IsNormal
    rw [if_pos hT.1]
    exact Nat.not_le.mpr hT.2
  rw [if_neg this]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
