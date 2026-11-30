-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.mn_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:16.961751+00:00
-- url     : https://prove2.me/submissions/cf6032a8-b29b-47f5-9591-27b2a1ed815c

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Theorems.hex_3f.hex_30.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_Ds_IT
import Theorems.hex_09.hex_04.Thm_Formalism_MainNotions_G_symbolGeneratorData_leading_depth_one_mem_closure
import Theorems.hex_20.hex_37.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_DkQ_eq
import Theorems.hex_8a.hex_f2.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_DkQ_IT
import Theorems.hex_d4.hex_1d.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_ns_le
import Theorems.hex_2e.hex_3c.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_X_IT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7e.hex_d3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_mul
import Theorems.hex_2c.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_pow
import Theorems.hex_15.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_prod
import Theorems.hex_19.hex_74.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_agen_mul
import Theorems.hex_52.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_agen_one
import Theorems.hex_7b.hex_2c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gr_mul
import Theorems.hex_03.hex_5a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gr_pow
import Theorems.hex_c3.hex_d6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gr_prod
import Theorems.hex_df.hex_de.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_one
import Theorems.hex_38.hex_e0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_normal_degree
import Theorems.hex_57.hex_af.Thm_Formalism_MainNotions_G_symbolGeneratorData_IT_hom
import Theorems.hex_b2.hex_a7.Thm_Formalism_MainNotions_G_symbolGeneratorData_hom_iff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (D : Formalism.BasicNotions.D7) (mon : Fin n' × Fin (r + K) →₀ ℕ) (hmon : IsLabel p X.Fr mon)
    (hmonT : ∀ v ∈ mon.support, v.1 ∈ X.Fr.TT) :
    Sy X.S.w X.Fr X.Q X.g (normDeg r mon) (monomial mon 1 * X.DkQ) := by
  refine ⟨?_, ?_⟩
  · rw [hom_iff]
    have h1 : IsWeightedHomogeneous (normalVariableWeight n' (r + K) r) (monomial mon (1 : KK O)) (normDeg r mon) :=
      isWeightedHomogeneous_monomial _ mon 1 (weight_eq_normal_degree r mon)
    have h2 := h1.mul (IT_hom (mn_DkQ_IT X))
    simpa using h2
  · have ho : normDeg r mon = ∑ v ∈ mon.support.filter (fun v => IsNormal r v), mon v := by
      unfold normDeg
      rw [Finset.sum_filter]
    have hmonE : (monomial mon 1 : PP) =
        (∏ v ∈ mon.support.filter (fun v => IsNormal r v), MvPolynomial.X v ^ mon v) *
          ∏ v ∈ mon.support.filter (fun v => ¬ IsNormal r v), MvPolynomial.X v ^ mon v := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod, Finset.prod_filter_mul_prod_filter_not]
    have hDfib : ∏ v ∈ mon.support.filter (fun v => IsNormal r v), X.Ds v.1 ^ mon v =
        ∏ s ∈ X.Fr.TT, X.Ds s ^ mn_ns r mon s := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := mon.support.filter (fun v => IsNormal r v)) (t := X.Fr.TT)
        (g := fun v => v.1) (fun v hv => hmonT v (Finset.mem_filter.1 hv).1)]
      refine Finset.prod_congr rfl fun s _ => ?_
      unfold mn_ns
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.1 hv).2]
    have hC : (C (algebraMap O (KK O) (X.S.w ^ normDeg r mon)) : PP) =
        ∏ v ∈ mon.support.filter (fun v => IsNormal r v), C (algebraMap O (KK O) X.S.w) ^ mon v := by
      rw [Finset.prod_pow_eq_pow_sum, ← ho, map_pow, C_pow]
    have hDk : X.DkQ = (∏ s ∈ X.Fr.TT, X.Ds s ^ mn_ns r mon s) *
        ∏ s ∈ X.Fr.TT, X.Ds s ^ ((r + K) * X.Q - mn_ns r mon s) := by
      rw [mn_DkQ_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [← pow_add, Nat.add_sub_cancel' (mn_ns_le X mon hmon s hs)]
    have hid : C (algebraMap O (KK O) (X.S.w ^ normDeg r mon)) * (monomial mon 1 * X.DkQ) =
        (∏ v ∈ mon.support.filter (fun v => IsNormal r v),
          (C (algebraMap O (KK O) X.S.w) * MvPolynomial.X v * X.Ds v.1) ^ mon v) *
        ((∏ v ∈ mon.support.filter (fun v => ¬ IsNormal r v), MvPolynomial.X v ^ mon v) *
          ∏ s ∈ X.Fr.TT, X.Ds s ^ ((r + K) * X.Q - mn_ns r mon s)) := by
      rw [hC, hmonE, hDk, ← hDfib]
      simp only [mul_pow, Finset.prod_mul_distrib]
      ring
    have hA : (∏ v ∈ mon.support.filter (fun v => IsNormal r v),
          (C (algebraMap O (KK O) X.S.w) * MvPolynomial.X v * X.Ds v.1) ^ mon v) ∈
        AddSubmonoid.closure (bc_agen X.S.w X.Fr X.Q X.g
          (∑ v ∈ mon.support.filter (fun v => IsNormal r v), mon v) 0) :=
      bc_gr_prod (bc_agen_mul X.S.w X.Fr X.Q X.g) (bc_agen_one X.S.w X.Fr X.Q X.g) _ _ (fun v => mon v)
        (fun v hv => by
          have := bc_gr_pow (bc_agen_mul X.S.w X.Fr X.Q X.g) (bc_agen_one X.S.w X.Fr X.Q X.g)
            (leading_depth_one_mem_closure X D v (Finset.mem_filter.1 hv).2 (hmonT v (Finset.mem_filter.1 hv).1)) (mon v)
          rw [smul_eq_mul, mul_one] at this
          exact this)
    have hB : bc_IT X.Fr ((∏ v ∈ mon.support.filter (fun v => ¬ IsNormal r v), (MvPolynomial.X v : PP) ^ mon v) *
          ∏ s ∈ X.Fr.TT, X.Ds s ^ ((r + K) * X.Q - mn_ns r mon s)) :=
      bc_IT_mul (bc_IT_prod _ _ fun v hv => bc_IT_pow
        (mn_X_IT X v (Finset.mem_filter.1 hv).2 (hmonT v (Finset.mem_filter.1 hv).1)) _)
        (bc_IT_prod _ _ fun s _ => bc_IT_pow (mn_Ds_IT X s) _)
    have hB' : ((∏ v ∈ mon.support.filter (fun v => ¬ IsNormal r v), (MvPolynomial.X v : PP) ^ mon v) *
          ∏ s ∈ X.Fr.TT, X.Ds s ^ ((r + K) * X.Q - mn_ns r mon s)) ∈
        AddSubmonoid.closure (bc_agen X.S.w X.Fr X.Q X.g 0 0) :=
      AddSubmonoid.subset_closure ⟨1, _, isKeyProduct_one X.S.w X.Fr X.Q X.g, hB, by rw [one_mul]⟩
    have hAB := bc_gr_mul (bc_agen_mul X.S.w X.Fr X.Q X.g) hA hB'
    rw [add_zero, add_zero] at hAB
    rw [hid, ho]
    exact hAB
end Formalism.MainNotions.G.symbolGeneratorData
