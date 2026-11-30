-- Prove2me | solution 1 for MassDataIdxSteps.denom_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:20:08.523723+00:00
-- url     : https://prove2.me/submissions/01dedb71-d078-4619-b63c-19014e1557d1

import Mathlib
import Definitions.hex_83.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOfParts
import Definitions.hex_73.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_DenomHolds
import Theorems.hex_1b.hex_27.Thm_MassDataIdxSteps_fixed_ex
import Theorems.hex_09.hex_82.Thm_MassDataIdxSteps_val_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e0.hex_9b.Thm_MassDataIdxSteps_liftE_coe
import Theorems.hex_c8.hex_79.Thm_MassDataIdxSteps_secondEmbedding_eq_star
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
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting Polynomial
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) : DenomP X p θ := by
  classical
  have key : ∀ f : X.B.I.F, p.1.valuation X.B.I.F f ≤ 1 →
      ∃ s : 𝓞 X.B.I.F, s ∉ p.1.asIdeal ∧ ∃ t : 𝓞 X.B.I.F, (t : X.B.I.F) = (s : X.B.I.F) * f := by
    intro f hf
    have hS := IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 X.B.I.F) f
    have hex : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 X.B.I.F), ∃ n : ℕ, w.valuation X.B.I.F f ≤ WithZero.exp (n : ℤ) := by
      intro w
      by_cases h0 : w.valuation X.B.I.F f = 0
      · exact ⟨0, by rw [h0]; exact zero_le'⟩
      · refine ⟨(WithZero.log (w.valuation X.B.I.F f)).toNat, ?_⟩
        conv_lhs => rw [← WithZero.exp_log h0]
        exact WithZero.exp_le_exp.2 (Int.self_le_toNat _)
    choose N hN using hex
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert p.1 hS.toFinset)
      (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 X.B.I.F) => w.asIdeal)
      (fun w => if w = p.1 then 1 else N w) (fun w _ => w.prime)
      (fun w _ w' _ hne h => hne (IsDedekindDomain.HeightOneSpectrum.ext h))
      (fun w => if w.1 = p.1 then 1 else 0)
    have hyp : y ∉ p.1.asIdeal := by
      intro hmem
      have h1 := hy p.1 (Finset.mem_insert_self _ _)
      simp only [if_true, pow_one] at h1
      have h2 : (1 : 𝓞 X.B.I.F) ∈ p.1.asIdeal := by
        have h3 : y - (y - 1) ∈ p.1.asIdeal := p.1.asIdeal.sub_mem hmem h1
        simpa using h3
      exact p.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
    have hval : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 X.B.I.F), w.valuation X.B.I.F ((y : X.B.I.F) * f) ≤ 1 := by
      intro w
      rw [Valuation.map_mul]
      by_cases hw : w ∈ hS.toFinset
      · have hwp : w ≠ p.1 := by
          intro h
          rw [Set.Finite.mem_toFinset, h] at hw
          exact absurd hf (not_le.2 hw)
        have h1 := hy w (Finset.mem_insert_of_mem hw)
        simp only [hwp, if_false, sub_zero] at h1
        have h2 : w.valuation X.B.I.F (y : X.B.I.F) ≤ WithZero.exp (-(N w : ℤ)) := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem w y (N w)).2 h1
        calc w.valuation X.B.I.F (y : X.B.I.F) * w.valuation X.B.I.F f
            ≤ WithZero.exp (-(N w : ℤ)) * WithZero.exp (N w : ℤ) := mul_le_mul' h2 (hN w)
          _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
      · have hfw : w.valuation X.B.I.F f ≤ 1 := by
          rw [Set.Finite.mem_toFinset] at hw
          exact not_lt.1 hw
        exact mul_le_one' (IsDedekindDomain.HeightOneSpectrum.valuation_le_one w y) hfw
    obtain ⟨t, ht⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one X.B.I.F ((y : X.B.I.F) * f) hval
    exact ⟨y, hyp, t, ht⟩
  intro e h1 h2
  obtain ⟨tf, htf⟩ := fixed_ex X (e + star e) (by rw [star_add, star_star, add_comm])
  obtain ⟨nf, hnf⟩ := fixed_ex X (e * star e) (by rw [star_mul, star_star])
  have hi : ∀ x : X.B.I.E, iota2 X p θ (star x) = iota1 X p θ x := fun x => by
    rw [secondEmbedding_eq_star X p θ hθ, star_star]
  have hvt : p.1.valuation X.B.I.F tf ≤ 1 :=
    val_le X p θ tf (by rw [htf, map_add, hi]; exact add_mem h2 h1)
  have hvn : p.1.valuation X.B.I.F nf ≤ 1 :=
    val_le X p θ nf (by rw [hnf, map_mul, hi]; exact mul_mem h2 h1)
  obtain ⟨s1, hs1, t1, ht1⟩ := key tf hvt
  obtain ⟨s2, hs2, t2, ht2⟩ := key nf hvn
  refine ⟨s1 * s2, fun h => (p.1.isPrime.mem_or_mem h).elim hs1 hs2, ?_⟩
  have f1 : algebraMap X.B.I.F X.B.I.E (t1 : X.B.I.F) = algebraMap X.B.I.F X.B.I.E (s1 : X.B.I.F) * (e + star e) := by
    rw [ht1, map_mul, htf]
  have f2 : algebraMap X.B.I.F X.B.I.E (t2 : X.B.I.F) = algebraMap X.B.I.F X.B.I.E (s2 : X.B.I.F) * (e * star e) := by
    rw [ht2, map_mul, hnf]
  have hrel : (algebraMap X.B.I.F X.B.I.E ((s1 * s2 : 𝓞 X.B.I.F) : X.B.I.F) * e) ^ 2 -
      ((liftE X (s2 * t1) : 𝓞 X.B.I.E) : X.B.I.E) * (algebraMap X.B.I.F X.B.I.E ((s1 * s2 : 𝓞 X.B.I.F) : X.B.I.F) * e) +
      ((liftE X (s1 * s1 * s2 * t2) : 𝓞 X.B.I.E) : X.B.I.E) = 0 := by
    rw [liftE_coe, liftE_coe]
    push_cast
    try simp only [map_mul]
    linear_combination (-(algebraMap X.B.I.F X.B.I.E (s1 : X.B.I.F) * algebraMap X.B.I.F X.B.I.E (s2 : X.B.I.F) ^ 2 * e)) * f1 +
      (algebraMap X.B.I.F X.B.I.E (s1 : X.B.I.F) ^ 2 * algebraMap X.B.I.F X.B.I.E (s2 : X.B.I.F)) * f2
  have hint : IsIntegral (𝓞 X.B.I.E) (algebraMap X.B.I.F X.B.I.E ((s1 * s2 : 𝓞 X.B.I.F) : X.B.I.F) * e) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (liftE X (s2 * t1)) * Polynomial.X +
      Polynomial.C (liftE X (s1 * s1 * s2 * t2)), by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    exact hrel
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨c, hc⟩
end MassDataIdxSteps
