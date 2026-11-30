-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.expansion_norm_unit_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:17:14.157328+00:00
-- url     : https://prove2.me/submissions/edef1a34-d1b5-4cff-b773-2bef9210fa50

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_10.hex_3b.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_eq
import Theorems.hex_37.hex_27.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_smul
import Theorems.hex_fb.hex_4f.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_sum_le
import Theorems.hex_ca.hex_be.Thm_Formalism_MainNotions_BesselShellMomentBounds_bcWeight_nonneg
import Theorems.hex_4f.hex_9c.Thm_Formalism_MainNotions_BesselShellMomentBounds_bcWeight_off
import Theorems.hex_3b.hex_a1.Thm_Formalism_MainNotions_BesselShellMomentBounds_dens_nonneg
import Theorems.hex_ec.hex_d3.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2W_eq
import Theorems.hex_56.hex_2e.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2_eq
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open MeasureTheory Finset
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq Cb : ℝ) (hCg : 1 ≤ Cg) (hM : JMeas D) (hX : ExFam D Ch Cg Cq)
    (hE : Formalism.MainNotions.OnePlaceEstimates.BesselExpansionCoefficientSum D Ch Cg Cq Cb)
    (L : LocBessel D.R.k D.R.rS) (f0 : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp))
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b κ : ℝ) (p : ℕ)
    (hκ : κ = 1 ∨ κ = ka) (hL : LocOk0 D Ch Cg L L.lam ka b κ) (hR : Formalism.MainNotions.OnePlaceEstimates.GapAndSizeRange D Cg Cq L p)
    (hf : IsKFinCoefH L.σ f0) (hsec : IsSection D.R.k D.R.rS L.z L.z' μsec) (h1 : jNorm2 L f0 μsec = 1)
    (hb : 0 < b) (α : Fin (D.R.rS + 1) → ℕ) (hα : ∑ l, α l ≤ p) :
    jNorm2W L f0 μsec (Dpow α) ≤
      ENNReal.ofReal (b ^ (2 * Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (∑ l, α l : ℕ))) := by
  classical
  obtain ⟨Hν, i1, i2, i3, σν, fν, hf0, hfam⟩ := hX L μsec ka b κ p f0 hκ hL hR hsec hf h1
  subst hf0
  obtain ⟨a, hfin, hsup, hsum, hexp⟩ := hE L μsec ka b κ p Hν σν fν hκ hL hR hsec hfam h1 α hα
  set s : Finset (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) := hfin.toFinset with hs
  have hout : ∀ ν, ν ∉ s → a ν = 0 := fun ν hν => by
    by_contra h
    exact hν (hfin.mem_toFinset.2 h)
  set S : ℝ := ∑ ν ∈ s, ‖a ν‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSle : S ≤ b ^ (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (∑ l, α l : ℕ)) := by
    rw [tsum_eq_sum (s := s) (fun ν hν => by rw [hout ν hν, norm_zero])] at hsum
    exact hsum
  have hk2 : 2 ≤ D.R.k := by have := Ranks.k_ge D.R; omega
  have hpt : ∀ q : (Fin D.R.rS → ℂ) × ℂ, ‖Dpow α q‖ ^ 2 * dens L (fν 0) μsec q ≤
      S * ∑ ν ∈ s, ‖a ν‖ * dens L (fν ν) μsec q := by
    intro q
    by_cases hq : (∀ i, q.1 i ≠ 0) ∧ Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z' < Complex.normSq q.2
    · have e := hexp q hq.1 hq.2
      rw [tsum_eq_sum (s := s) (fun ν hν => by rw [hout ν hν, zero_smul])] at e
      have h2 := hsNormSq_sum_le s a (fun ν => L.J (fν ν) (bigCell D.R.k D.R.rS q.1 (μsec q.2)))
      rw [← e, hsNormSq_smul] at h2
      have hw := bcWeight_nonneg (k := D.R.k) (r := D.R.rS) (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') q
      have h3 := mul_le_mul_of_nonneg_left h2 hw
      unfold dens
      calc _ = bcWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') q *
            (‖Dpow α q‖ ^ 2 * hsNormSq (L.J (fν 0) (bigCell D.R.k D.R.rS q.1 (μsec q.2)))) := by ring
        _ ≤ _ := h3
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ν _ => by rw [hS]; ring
    · have hw := bcWeight_off (k := D.R.k) (r := D.R.rS) hk2 (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') q hq
      unfold dens
      simp [hw]
  have hle1 : ∀ ν ∈ s, ∫⁻ q, ENNReal.ofReal (dens L (fν ν) μsec q) ≤ 1 := by
    intro ν hν
    have hν' : a ν ≠ 0 := hfin.mem_toFinset.1 hν
    have hr : ∑ t, |(ν t : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) :=
      (hsup ν hν').trans (by exact_mod_cast Nat.mul_le_mul_left _ hα)
    rw [← jNorm2_eq]
    rcases (hfam ν hr).2.2 with h | h
    · exact le_of_eq h
    · rw [jNorm2_eq]
      have : ∀ q, ENNReal.ofReal (dens L (fν ν) μsec q) = 0 := fun q => by
        unfold dens
        by_cases hq : (∀ i, q.1 i ≠ 0) ∧ Tz D.R.k D.R.rS L.z * Tz D.R.k D.R.rS L.z' < Complex.normSq q.2
        · rw [h.1 q hq]
          simp [hsNormSq_eq]
        · simp [bcWeight_off (k := D.R.k) (r := D.R.rS) hk2 (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') q hq]
      simp [this]
  have hmeas : ∀ ν ∈ s, Measurable fun q => ENNReal.ofReal ‖a ν‖ * ENNReal.ofReal (dens L (fν ν) μsec q) := by
    intro ν hν
    have hν' : a ν ≠ 0 := hfin.mem_toFinset.1 hν
    have hr : ∑ t, |(ν t : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) :=
      (hsup ν hν').trans (by exact_mod_cast Nat.mul_le_mul_left _ hα)
    exact ((hM L μsec (Hν ν) (σν ν) _ (fν ν) hsec (hfam ν hr).1 (hfam ν hr).2.1).ennreal_ofReal).const_mul _
  rw [jNorm2W_eq]
  calc ∫⁻ q, ENNReal.ofReal (‖Dpow α q‖ ^ 2 * dens L (fν 0) μsec q)
      ≤ ∫⁻ q, ENNReal.ofReal S * ∑ ν ∈ s, ENNReal.ofReal ‖a ν‖ * ENNReal.ofReal (dens L (fν ν) μsec q) := by
        refine lintegral_mono fun q => ?_
        refine (ENNReal.ofReal_le_ofReal (hpt q)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul hS0, ENNReal.ofReal_sum_of_nonneg
          (fun ν _ => mul_nonneg (norm_nonneg _) (dens_nonneg _ _ _ _))]
        congr 1
        exact Finset.sum_congr rfl fun ν _ => ENNReal.ofReal_mul (norm_nonneg _)
    _ = ENNReal.ofReal S * ∑ ν ∈ s, ENNReal.ofReal ‖a ν‖ * ∫⁻ q, ENNReal.ofReal (dens L (fν ν) μsec q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hmeas]
        congr 1
        exact Finset.sum_congr rfl fun ν _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal S * ∑ ν ∈ s, ENNReal.ofReal ‖a ν‖ := by
        gcongr with ν hν
        exact (mul_le_mul' le_rfl (hle1 ν hν)).trans (le_of_eq (mul_one _))
    _ = ENNReal.ofReal (S * S) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun ν _ => norm_nonneg _), ← ENNReal.ofReal_mul hS0]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul hSle hSle hS0 (Real.rpow_nonneg hb.le _)).trans (le_of_eq ?_)
        rw [← Real.rpow_add hb]
        congr 1
        ring
end Formalism.MainNotions.BesselShellMomentBounds
