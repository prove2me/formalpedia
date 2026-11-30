-- Prove2me | solution 1 for GlobalTheory.Mom.LowVec.momentLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:14:04.875736+00:00
-- url     : https://prove2.me/submissions/082a409b-4d5d-4765-ac5b-fac310c3ffb2

import Mathlib
import Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsPeriodMapDet
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
import Theorems.hex_ec.hex_13.Thm_GlobalTheory_Mom_LowVec_exists_filt_zero
import Theorems.hex_9a.hex_a9.Thm_GlobalTheory_Mom_LowVec_isHCParam_of_setup
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_Mom_InPP_mono
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_Mom_IsRange_mono
import Theorems.hex_70.hex_70.Thm_GlobalTheory_Mom_Setup_mono
import Theorems.hex_e3.hex_43.Thm_GlobalTheory_Mom_Standing_mono
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom GlobalTheory.Mom.LowVec
variable {k r : ℕ}
namespace GlobalTheory.Mom.LowVec
theorem _root_.solution : LowAny → MomentCor → LowestK → MomentLow := by
  intro hA hC hK c hc
  obtain ⟨Ch, hCh, H⟩ := hC c hc
  refine ⟨Ch, hCh, fun k r P lam bv h q₀ b R hS F κ hF hZ hT q μ B hB w hw => ⟨fun h1 h2 => ?_, fun l hl h1 h2 => ?_⟩⟩
  · have h0 : InPP lam q₀ μ := h1.mono (sub_le_self _ (Nat.cast_nonneg _))
    obtain ⟨w₀, hw₀, hn, hm⟩ := exists_filt_zero hA hK hS.1 (isHCParam_of_setup hS h0) (hS.2.2.2.2 μ h0) hF hB hw
    have h3 := (H k r P lam bv h q₀ b R hS F κ hF hZ hT 0 q μ B hB w₀ hw₀).1 h1 (by rwa [zero_add])
    rw [MomAll, hn] at h3
    refine ⟨fun a => ⟨?_, ?_⟩, fun t ht => ?_⟩
    · exact (hm (fun x => x a ^ (2 * q)) (by fun_prop)).trans_le (h3.1 a).1
    · exact (hm (fun x => (x a)⁻¹ ^ (2 * q)) (by fun_prop)).trans_le (h3.1 a).2
    · refine (hm (Set.indicator {x | ∃ a, t * H1 k r (Tz k r F.z) κ b 4 bv ≤ max (x a) (x a)⁻¹} 1)
        (measurable_one.indicator ?_)).trans_le (h3.2 t ht)
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun a => measurableSet_le measurable_const (by fun_prop)
  · have h0 : InPP lam q₀ μ := h1.mono (sub_le_self _ (Nat.cast_nonneg _))
    obtain ⟨w₀, hw₀, hn, hm⟩ := exists_filt_zero hA hK hS.1 (isHCParam_of_setup hS h0) (hS.2.2.2.2 μ h0) hF hB hw
    have h3 := (H k r P lam bv h q₀ b R hS F κ hF hZ hT 0 q μ B hB w₀ hw₀).2 l hl h1 (by rwa [zero_add])
    rw [MomProd, hn] at h3
    exact (hm (fun x => (∏ a : Fin l, x (Fin.castLE hl a)) ^ (2 * q)) (by fun_prop)).trans_le h3
end GlobalTheory.Mom.LowVec
