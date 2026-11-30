-- Prove2me | solution 1 for Formalism.L2.Pj.QAt.qat_of_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:31:21.288279+00:00
-- url     : https://prove2.me/submissions/7cff040d-6c2b-4f97-88a5-950e8109fbd4

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2b.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCorePf
import Definitions.hex_2e.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridge
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_quotCore_of_local
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
variable {D : D7}
namespace Formalism.L2.Pj.QAt
theorem _root_.solution (hL : QuotLocalStatement) (hLD : LenDescentStatement) (large₂ : SizeData₂ D)
    (B : WeightFamilies.Prov D) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Ck Ch Ah Cc Ac T c : ℝ)
    (hlat : Submodule.IsLattice B.KO (B.Mlat j ka))
    (hbr : QBridgeAt large₂ B j ka CR Ch Ah Cc Ac T c) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.QAt large₂ B j ka CR Ck Ch Ah Cc Ac T c := by
  intro hCR hOb hn hlast hsize hT hc hTc
  obtain ⟨K₁, _, _, _, cf, be, s, a, Carch, Bdeg, hker, hbe, hbefin, hbesum, hsfin, hint, hconj,
    harch, hdeg, hroom⟩ := hbr
  classical
  refine ⟨Finsupp.ofSupportFinite be hbefin, fun la => by rw [Finsupp.ofSupportFinite_coe]; exact hbe la,
    ?_, fun θ hθ hmean => ?_⟩
  · have hsub : (Function.support fun la => be la * WeightFamilies.lnN B la) ⊆
        ((Finsupp.ofSupportFinite be hbefin).support : Set _) := by
      intro la hla
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe]
      intro h; apply hla; simp [h]
    have : ((Finsupp.ofSupportFinite be hbefin).sum fun la v => v * WeightFamilies.lnN B la) =
        ∑ᶠ la, be la * WeightFamilies.lnN B la := by
      rw [finsum_eq_sum_of_support_subset _ hsub, Finsupp.sum]
      refine Finset.sum_congr rfl fun la _ => by rw [Finsupp.ofSupportFinite_coe]
    rw [this]; exact hbesum
  · obtain ⟨nn, hloc, hsum⟩ := quotCore_of_local hL hLD B.KO K₁ (B.Cusp j ka) (B.Mlat j ka)
      hlat.fg hlat.span_eq_top (WeightFamilies.MggK B CR T c j ka) θ hθ cf hker be s hbe hbefin hsfin hint
      (B.supN j ka) a (WeightFamilies.PPv D large₂ Ch Ah * ka.size) Carch Bdeg hconj (fun i => hmean i)
      (fun σ i k h => harch σ i (θ k) (θ k).2 h) hdeg
    refine ⟨nn, fun la => hloc la, ?_⟩
    have hρ : (0 : ℝ) ≤ (WeightFamilies.rhoP B CR T c j ka : ℝ) := Nat.cast_nonneg _
    have hρeq : (WeightFamilies.rhoP B CR T c j ka : ℝ) =
        (Module.finrank (𝓞 B.KO) (QuotMW (B.Mlat j ka) (WeightFamilies.MggK B CR T c j ka)) : ℝ) := rfl
    calc _ ≤ _ := hsum
      _ = (WeightFamilies.rhoP B CR T c j ka : ℝ) * (WeightFamilies.PPv D large₂ Ch Ah * ka.size + Carch + Bdeg +
            Real.log (WeightFamilies.rhoP B CR T c j ka : ℝ) / 2) := by rw [hρeq]; ring
      _ ≤ (WeightFamilies.rhoP B CR T c j ka : ℝ) * WeightFamilies.PPv D large₂ Cc Ac * ka.size := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hroom hρ
end Formalism.L2.Pj.QAt
