-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.RegDense.regular_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:58:47.625131+00:00
-- url     : https://prove2.me/submissions/549c4c37-40a5-4a81-ba09-41a23a1aacf0

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
import Theorems.hex_22.hex_98.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_qn_cay
import Theorems.hex_34.hex_72.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_exists_regular
import Theorems.hex_fb.hex_ee.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_eventually_eval_ne
import Theorems.hex_29.hex_d5.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_continuousAt_cay
import Theorems.hex_e5.hex_7e.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_cay_zero
import Theorems.hex_03.hex_2f.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_quartic_ne_zero
import Theorems.hex_d8.hex_10.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_eval_quartic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b1.hex_be.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_mul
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.RegDense
open scoped Polynomial
namespace GlobalTheory.CompanionTheory.PlaneSA.RegDense
theorem _root_.solution : ∀ {F K : Type} [Field F] [Field K] [Algebra F K] [TopologicalSpace K] [IsTopologicalDivisionRing K] (d β : F),
  (2 : K) ≠ 0 → d ≠ 0 → β ≠ 0 → (𝓝[≠] (0 : K)).NeBot →
  ∀ a : Q d β K, qn a = 1 → ∀ U ∈ 𝓝 a, ∃ b ∈ U, qn b = 1 ∧ b.re ^ 2 ≠ 1 := by
  intro F K _ _ _ _ _ d β h2 hd hb hne a ha U hU
  by_cases hV : ∃ V ∈ 𝓝 (0 : K), (1 : K) ∉ V
  · have hD : algebraMap F K d ≠ 0 := by simpa using hd
    have e1 := eventually_eval_ne hV _
      (quartic_ne_zero h2 a.re (algebraMap F K d * a.imI) (algebraMap F K d) hD)
    have hP2 : (1 - Polynomial.X ^ 2 * Polynomial.C (algebraMap F K d) : K[X]) ≠ 0 := by
      intro h
      have := congrArg (fun P : K[X] => P.eval 0) h
      simp at this
    have e2 := eventually_eval_ne hV _ hP2
    have e3 : ∀ᶠ e in 𝓝[≠] (0 : K),
        a * cay d β (1 : K) 0 0 (algebraMap F K d) e ∈ U := by
      have hc : ContinuousAt (fun e : K => a * cay d β (1 : K) 0 0 (algebraMap F K d) e) 0 :=
        continuousAt_const.mul (continuousAt_cay d β _ _ _ _)
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (hc ?_)
      simpa [cay_zero] using hU
    obtain ⟨e, h1, hW, h3⟩ := (e1.and (e2.and e3)).exists
    have hW' : 1 - e ^ 2 * algebraMap F K d ≠ 0 := by
      simpa only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] using hW
    refine ⟨_, h3, ?_, ?_⟩
    · rw [qn_mul, ha, one_mul]
      exact qn_cay d β _ _ _ _ _ (by ring) hW'
    · intro hre
      apply h1
      rw [eval_quartic]
      have hr : (a * cay d β (1 : K) 0 0 (algebraMap F K d) e).re =
          (a.re * (1 + e ^ 2 * algebraMap F K d) + 2 * e * (algebraMap F K d * a.imI)) /
            (1 - e ^ 2 * algebraMap F K d) := by
        simp only [QuaternionAlgebra.re_mul, cay]
        field_simp
        ring
      rw [hr, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hW')] at hre
      rw [hre, sub_self]
  · push_neg at hV
    obtain ⟨b, hb1, hb2⟩ := exists_regular (K := K) d β h2 hd hb
    refine ⟨b, ?_, hb1, hb2⟩
    let g : K → Q d β K := fun t =>
      ⟨a.re + t * (b.re - a.re), a.imI + t * (b.imI - a.imI), a.imJ + t * (b.imJ - a.imJ),
        a.imK + t * (b.imK - a.imK)⟩
    have hg : Continuous g :=
      continuous_q_iff.2 ⟨by dsimp only [g]; fun_prop, by dsimp only [g]; fun_prop,
        by dsimp only [g]; fun_prop, by dsimp only [g]; fun_prop⟩
    have hg0 : g 0 = a := by ext <;> simp [g]
    have hg1 : g 1 = b := by ext <;> simp [g]
    have hm : g ⁻¹' U ∈ 𝓝 (0 : K) := hg.continuousAt (by rw [hg0]; exact hU)
    have := hV _ hm
    rwa [Set.mem_preimage, hg1] at this
end GlobalTheory.CompanionTheory.PlaneSA.RegDense
