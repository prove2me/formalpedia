-- Prove2me | solution 1 for GlobalTheory.ScalarFrob.eq_zero_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:40:51.808971+00:00
-- url     : https://prove2.me/submissions/6b1b9dae-d28a-4483-8975-156fce10b1fc

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalarStatement
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ScalarFrob
open IsLocalRing
namespace GlobalTheory.ScalarFrob
theorem _root_.solution {Γ O Λ B : Type} [Group Γ] [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ] [Algebra O Λ]
    [IsLocalHom (algebraMap O Λ)] [AddCommGroup B] [Module Λ B] {r l : ℕ} (hl : l.Prime) (hO : (l : O) ∈ maximalIdeal O)
    (ρ : Γ →* GL (Fin r) O) (κ : Γ →* Λˣ) {j : Γ} (hκ : ∃ n : ℕ, κ j ^ (l ^ n) = 1) {c : ResidueField O} (hc : c ≠ 1)
    (hρ : ((ρ j : GL (Fin r) O) : Matrix (Fin r) (Fin r) O).map (residue O) = c • 1) {q : ℕ}
    (hq : (q : ResidueField O) = 1) (m : Fin r → B) (hm : repOn ρ κ B j m = q • m) : m = 0 := by
  set M := ((ρ j : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) with hM
  let ι : ResidueField O →+* ResidueField Λ := ResidueField.map (algebraMap O Λ)
  have : Fact l.Prime := ⟨hl⟩
  have : CharP (ResidueField Λ) l := (CharP.charP_iff_prime_eq_zero hl).2 (by
    rw [← map_natCast ι, ← map_natCast (residue O), (residue_eq_zero_iff _).2 hO, map_zero])
  have hk : residue Λ (κ j) = 1 := by
    obtain ⟨n, hn⟩ := hκ
    have e : (residue Λ (κ j) - 1) ^ (l ^ n) = 0 := by
      rw [sub_pow_char_pow, one_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hn, Units.val_one, map_one, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero n hl.ne_zero) |>.1 e)
  have hq' : (q : ResidueField Λ) = 1 := by rw [← map_natCast ι, hq, map_one]
  let W : Matrix (Fin r) (Fin r) Λ := (κ j : Λ) • M.map (algebraMap O Λ) - (q : Λ) • 1
  have hW : IsUnit W.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    have e : (residue Λ).mapMatrix W = (ι c - 1) • 1 := by
      ext a b
      have e1 := congrArg ι (congrFun (congrFun hρ a) b)
      rw [Matrix.map_apply, ResidueField.map_residue] at e1
      by_cases hab : a = b <;> simp [W, hk, hq', e1, Matrix.one_apply, hab] <;> simpa [hab] using e1
    rw [e, Matrix.det_smul, Matrix.det_one, mul_one]
    refine pow_ne_zero _ (sub_ne_zero.2 fun h => hc (ι.injective ?_))
    rw [h, map_one]
  have h1 : matAct (M := B) W m = 0 := by
    funext a
    have := congrFun hm a
    change (κ j : Λ) • ∑ b, algebraMap O Λ (M a b) • m b = q • m a at this
    change ∑ b, W a b • m b = 0
    rw [Finset.smul_sum] at this
    have e : ∀ b, W a b • m b = (κ j : Λ) • algebraMap O Λ (M a b) • m b - if a = b then q • m b else 0 := fun b => by
      change ((κ j : Λ) * algebraMap O Λ (M a b) - (q : Λ) * (1 : Matrix (Fin r) (Fin r) Λ) a b) • m b = _
      rw [sub_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Matrix.one_apply]
      split_ifs <;> simp
    simp_rw [e]
    rw [Finset.sum_sub_distrib, this]
    simp
  have h2 : matAct (M := B) (W⁻¹ * W) m = 0 := by
    rw [matAct_mul, Module.End.mul_apply, h1, map_zero]
  rwa [Matrix.nonsing_inv_mul _ hW, matAct_one] at h2
end GlobalTheory.ScalarFrob
