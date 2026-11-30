-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.sum_vDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:53:24.990467+00:00
-- url     : https://prove2.me/submissions/4adfc91e-2df3-41ae-a7d0-2b3625d8df28

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_37.hex_35.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_differentIdeal_ne_bot_of_numberField
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (K : Type) [Field K] [NumberField K] :
    (Function.support fun la : HeightOneSpectrum (𝓞 K) => (vDiff K la : ℝ) * lnN la).Finite ∧
    ∑ᶠ la : HeightOneSpectrum (𝓞 K), (vDiff K la : ℝ) * lnN la = Real.log |((discr K : ℤ) : ℝ)| := by
  classical
  have hI : differentIdeal ℤ (𝓞 K) ≠ 0 := differentIdeal_ne_bot_of_numberField K
  have hfin := Ideal.finite_factors hI
  have hsub : (Function.support fun la : HeightOneSpectrum (𝓞 K) => (vDiff K la : ℝ) * lnN la) ⊆
      {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ differentIdeal ℤ (𝓞 K)} := by
    intro v hv
    rw [Function.mem_support] at hv
    by_contra hnd
    apply hv
    have : vDiff K v = 0 := by
      unfold vDiff
      by_contra hc
      exact hnd ((Associates.count_ne_zero_iff_dvd hI v.irreducible).1 hc)
    rw [this]; simp
  refine ⟨hfin.subset hsub, ?_⟩
  have hsub' : (Function.support fun la : HeightOneSpectrum (𝓞 K) => (vDiff K la : ℝ) * lnN la) ⊆
      (hfin.toFinset : Set (HeightOneSpectrum (𝓞 K))) := by
    simpa using hsub
  rw [finsum_eq_sum_of_support_subset _ hsub']
  have hN : (Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) = |((discr K : ℤ) : ℝ)| := by
    rw [absNorm_differentIdeal K (𝓞 K), Nat.cast_natAbs, Int.cast_abs]
  rw [← hN]
  have hprod : (Ideal.absNorm (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      v.maxPowDividing (differentIdeal ℤ (𝓞 K))) : ℝ) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm (v.maxPowDividing (differentIdeal ℤ (𝓞 K))) : ℝ) :=
    ((Nat.castRingHom ℝ).toMonoidHom.comp Ideal.absNorm.toMonoidHom).map_finprod_of_preimage_one
      (by simp) _
  rw [Ideal.finprod_heightOneSpectrum_factorization hI] at hprod
  rw [hprod]
  have hms : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm (v.maxPowDividing (differentIdeal ℤ (𝓞 K))) : ℝ)) ⊆
      (hfin.toFinset : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra hnd
    apply hv
    have : (Associates.mk v.asIdeal).count (Associates.mk (differentIdeal ℤ (𝓞 K))).factors = 0 := by
      by_contra hc
      exact hnd ((Associates.count_ne_zero_iff_dvd hI v.irreducible).1 hc)
    simp [HeightOneSpectrum.maxPowDividing, this]
  rw [finprod_eq_prod_of_mulSupport_subset _ hms, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [HeightOneSpectrum.maxPowDividing, map_pow, Nat.cast_pow, Real.log_pow, vDiff, lnN]
  · intro v _
    have h1 : v.maxPowDividing (differentIdeal ℤ (𝓞 K)) ≠ ⊥ := by
      unfold HeightOneSpectrum.maxPowDividing
      exact pow_ne_zero _ v.ne_bot
    exact_mod_cast (Ideal.absNorm_ne_zero_iff _).mpr
      (Ideal.finiteQuotientOfFreeOfNeBot _ h1)
end Formalism.MainNotions.Gaps.SizeBoundsAlt
