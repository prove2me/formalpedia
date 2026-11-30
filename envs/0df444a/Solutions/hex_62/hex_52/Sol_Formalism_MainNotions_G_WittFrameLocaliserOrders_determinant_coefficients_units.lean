-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.determinant_coefficients_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:43.789847+00:00
-- url     : https://prove2.me/submissions/3f8b787b-00e2-40c8-90b3-dca8a03edb2e

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution : DeterminantCoefficientsUnits := by
  intro R0 _ _ ι _ r A hA
  let mu : Equiv.Perm (Fin r) → (ι × Fin r →₀ ℕ) := fun s => ∑ i, Finsupp.single (A (s i), i) 1
  have hmu_apply : ∀ (s : Equiv.Perm (Fin r)) (l : ι) (i : Fin r),
      mu s (l, i) = if A (s i) = l then 1 else 0 := by
    intro s l i
    simp only [mu, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · simp
  have hinj : Function.Injective mu := by
    intro s t hst
    apply Equiv.ext
    intro i
    have h1 := DFunLike.congr_fun hst (A (s i), i)
    rw [hmu_apply, hmu_apply, if_pos rfl] at h1
    by_contra hne
    have h2 : A (t i) ≠ A (s i) := fun h => hne (hA h).symm
    rw [if_neg h2] at h1
    exact one_ne_zero h1
  have hdet : letterDeterminant R0 A = ∑ s : Equiv.Perm (Fin r), monomial (mu s) (((Equiv.Perm.sign s : ℤˣ) : ℤ) : R0) := by
    unfold letterDeterminant
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro s _
    have h1 : ∏ i, (Matrix.of fun i j : Fin r => (X (A i, j) : MvPolynomial (ι × Fin r) R0)) (s i) i =
        monomial (mu s) 1 := by
      simp only [Matrix.of_apply, mu]
      rw [MvPolynomial.monomial_sum_one]
      rfl
    rw [h1]
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
  have hcoeff : ∀ s0, (letterDeterminant R0 A).coeff (mu s0) = (((Equiv.Perm.sign s0 : ℤˣ) : ℤ) : R0) := by
    intro s0
    rw [hdet, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single s0]
    · simp
    · intro s _ hs
      rw [if_neg (fun h => hs (hinj h))]
    · simp
  have hunit : ∀ s0 : Equiv.Perm (Fin r), IsUnit ((((Equiv.Perm.sign s0 : ℤˣ) : ℤ) : R0)) := fun s0 =>
    (Units.isUnit (Equiv.Perm.sign s0)).map (Int.castRingHom R0)
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 := hcoeff 1
    rw [h0, coeff_zero] at h1
    exact (hunit 1).ne_zero h1.symm
  · intro μ hμ
    by_cases hex : ∃ s0, mu s0 = μ
    · obtain ⟨s0, rfl⟩ := hex
      rw [hcoeff]; exact hunit s0
    · exfalso
      rw [mem_support_iff] at hμ
      apply hμ
      rw [hdet, coeff_sum]
      apply Finset.sum_eq_zero
      intro s _
      rw [coeff_monomial, if_neg (fun h => hex ⟨s, h⟩)]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
