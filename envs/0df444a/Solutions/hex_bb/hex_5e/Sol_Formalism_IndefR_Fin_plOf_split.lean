-- Prove2me | solution 1 for Formalism.IndefR.Fin.plOf_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:23:34.318327+00:00
-- url     : https://prove2.me/submissions/526c10aa-0002-4078-a6b3-d33fc5b973d0

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_0e.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplit
import Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
import Theorems.hex_47.hex_1b.Thm_Formalism_IndefR_Fin_not_two_primes_F
import Theorems.hex_3f.hex_5b.Thm_Formalism_BasicNotions_Host_hypOdd
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_a2.hex_d8.Thm_Formalism_HC_D7_sqq_sq
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3b.hex_56.Thm_Formalism_IndefR_Fin_algebraMap_adic_eq
import Theorems.hex_87.hex_44.Thm_Formalism_IndefR_Fin_alphaH_integral
import Theorems.hex_ba.hex_44.Thm_Formalism_IndefR_Fin_star_alphaH
import Theorems.hex_ef.hex_d6.Thm_Formalism_IndefR_Fin_val_coe_lt_one_iff
import Theorems.hex_64.hex_72.Thm_Formalism_IndefR_Fin_val_emb_le
import Theorems.hex_46.hex_fd.Thm_Formalism_L2_S_Pv_PsiTrCore_exists_approx
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_7a.Thm_P2M_Formalism_BasicNotions_Examples__conj_aE_5fb413322927
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7}
set_option maxHeartbeats 1600000
namespace Formalism.IndefR.Fin
theorem _root_.solution {w : HeightOneSpectrum (𝓞 D.host.F)} (ι : D.host.E →ₐ[D.host.F] w.adicCompletion D.host.F)
    (s : w.adicCompletion D.host.F) (hs : s * s = algebraMap D.host.F (w.adicCompletion D.host.F) (-(D.host.d : D.host.F)))
    (hι : ι D.host.sqrtMinusD = s) : ¬ Lev.IsConjPl (D := D) (plOf ι) (plOf ι) := by
  intro hc
  obtain ⟨n, hnw, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have hnl : w.intValuation n < 1 := (HeightOneSpectrum.intValuation_lt_one_iff_mem w n).2 hnw
  have key : ∀ x : 𝓞 D.host.E, Valued.v (ι (x : D.host.E) - ι (star (x : D.host.E))) < 1 := by
    intro x
    obtain ⟨b, hb⟩ := Formalism.L2.S.Pv.PsiTrCore.exists_approx (sglV w (ι (x : D.host.E)))
      (fun v => by
        by_cases hv : v = w
        · subst hv; exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).2 (by
            rw [show (sglV v (ι (x : D.host.E))) v = evalV D.host.F v (sglV v (ι (x : D.host.E))) from rfl, sglV_same]
            exact val_emb_le v ι x)
        · rw [show (sglV w (ι (x : D.host.E))) v = evalV D.host.F v (sglV w (ι (x : D.host.E))) from rfl, sglV_ne w _ hv]
          exact zero_mem _) n hn0
    have hbw : Valued.v (ι (x : D.host.E) - algebraMap D.host.F (w.adicCompletion D.host.F) (b : D.host.F)) < 1 := by
      have := hb w
      rw [show (sglV w (ι (x : D.host.E))) w = evalV D.host.F w (sglV w (ι (x : D.host.E))) from rfl, sglV_same] at this
      exact lt_of_le_of_lt this hnl
    have hy : x - algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b ∈ (plOf ι).asIdeal := by
      change Valued.v (ι ((x - algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b : 𝓞 D.host.E) : D.host.E)) < 1
      rw [show ((x - algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b : 𝓞 D.host.E) : D.host.E) =
        (x : D.host.E) - algebraMap D.host.F D.host.E (b : D.host.F) from rfl, map_sub, AlgHom.commutes]
      exact hbw
    obtain ⟨c, hcP, hce⟩ := hc _ hy
    change Valued.v (ι (c : D.host.E)) < 1 at hcP
    rw [hce, show ((x - algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b : 𝓞 D.host.E) : D.host.E) =
        (x : D.host.E) - algebraMap D.host.F D.host.E (b : D.host.F) from rfl, star_sub,
      show star (algebraMap D.host.F D.host.E (b : D.host.F)) = algebraMap D.host.F D.host.E (b : D.host.F) from
        (D.sp.cm.fixed _).2 ⟨_, rfl⟩, map_sub, AlgHom.commutes] at hcP
    rw [show ι (x : D.host.E) - ι (star (x : D.host.E)) =
      (ι (x : D.host.E) - algebraMap D.host.F (w.adicCompletion D.host.F) (b : D.host.F)) -
      (ι (star (x : D.host.E)) - algebraMap D.host.F (w.adicCompletion D.host.F) (b : D.host.F)) by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hbw hcP)

  have hd : Valued.v s < 1 := by
    have := key ⟨alphaH D.host, alphaH_integral D.host⟩
    have hsa := star_alphaH D.host
    change Valued.v (ι (alphaH D.host) - ι (star (alphaH D.host))) < 1 at this
    rw [hsa, ← map_sub, show alphaH D.host - (1 - alphaH D.host) = D.host.sqrtMinusD by unfold alphaH; ring, hι] at this
    exact this
  have hdw : ((D.host.d : ℕ) : 𝓞 D.host.F) ∈ w.asIdeal := by
    refine (val_coe_lt_one_iff w _).1 ?_
    have h2 : Valued.v (s * s) < 1 := by
      rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hd (le_of_lt hd)
    rw [hs, map_neg, Valuation.map_neg] at h2
    rw [← algebraMap_adic_eq, show (((D.host.d : ℕ) : 𝓞 D.host.F) : D.host.F) = (D.host.d : D.host.F) by push_cast; rfl]
    exact h2

  obtain ⟨aq, haq⟩ : ∃ aq : D.host.E, aq = (D.host.sqq : D.host.E) := ⟨_, rfl⟩
  have haq2 : aq * aq = -(D.host.q : D.host.E) := by
    rw [haq, ← sq]; exact D.host.sqq_sq
  have hsaq : star aq = -aq := by rw [haq, Formalism.BasicNotions.Examples₂.star_eq_conj, Formalism.BasicNotions.Examples₂.conj_aE]
  have hq8 : D.host.q % 8 = 3 := D.host.hyp.2.2.1
  have hβi : IsIntegral ℤ ((1 + aq) / 2) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (((D.host.q + 1) / 4 : ℕ) : ℤ), by monicity!, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    have h4 : ((D.host.q + 1) / 4 : ℕ) * 4 = D.host.q + 1 := by omega
    have h4' : ((((D.host.q + 1) / 4 : ℕ) : D.host.E)) * 4 = (D.host.q : D.host.E) + 1 := by exact_mod_cast h4
    linear_combination (1 / 4 : D.host.E) * haq2 + (1 / 4 : D.host.E) * h4'
  have hq : Valued.v (ι aq) < 1 := by
    have := key ⟨(1 + aq) / 2, hβi⟩
    change Valued.v (ι ((1 + aq) / 2) - ι (star ((1 + aq) / 2))) < 1 at this
    rw [show star ((1 + aq) / 2) = (1 - aq) / 2 by
      rw [star_div₀, star_add, star_one, hsaq, show star (2 : D.host.E) = 2 from star_ofNat 2]; ring,
      ← map_sub, show (1 + aq) / 2 - (1 - aq) / 2 = aq by ring] at this
    exact this
  have hqw : ((D.host.q : ℕ) : 𝓞 D.host.F) ∈ w.asIdeal := by
    refine (val_coe_lt_one_iff w _).1 ?_
    have h2 : Valued.v (ι aq * ι aq) < 1 := by
      rw [Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hq (le_of_lt hq)
    rw [← map_mul, haq2, map_neg, Valuation.map_neg,
      show ((D.host.q : ℕ) : D.host.E) = algebraMap D.host.F D.host.E (D.host.q : D.host.F) by simp, AlgHom.commutes] at h2
    rw [← algebraMap_adic_eq, show (((D.host.q : ℕ) : 𝓞 D.host.F) : D.host.F) = (D.host.q : D.host.F) by push_cast; rfl]
    exact h2
  exact not_two_primes_F w.isPrime.ne_top D.host.hyp.2.1 D.host.hyp.1
    (fun h => D.host.hypOdd.2.2.1 h.symm) hdw hqw
end Formalism.IndefR.Fin
