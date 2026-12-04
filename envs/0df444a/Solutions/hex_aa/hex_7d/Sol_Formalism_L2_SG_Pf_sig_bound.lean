-- Prove2me | solution 1 for Formalism.L2.SG.Pf.sig_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:47:46.197757+00:00
-- url     : https://prove2.me/submissions/338c6034-f1ea-4c61-9332-131419f0d882

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
import Theorems.hex_47.hex_98.Thm_Formalism_L2_SG_Pf_cT_eq_conjTranspose
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
open Matrix
namespace Formalism.L2.SG.Pf
theorem _root_.solution {N p q : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (hG : Formalism.UG.HasSignature G p q)
    {ι : Type} [Fintype ι] (c : ι → Fin N → ℂ) (hc : LinearIndependent ℂ c)
    (hneg : ∀ d : ι → ℂ, (cform G (∑ l, d l • c l) (∑ l, d l • c l)).re ≤ 0) : Fintype.card ι ≤ q := by
  obtain ⟨e, P, hP⟩ := hG
  rw [cT_eq_conjTranspose] at hP
  let Pm : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
  let Pinv : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := ((P⁻¹ : GL (Fin p ⊕ Fin q) ℂ) : Matrix _ _ ℂ)
  have hPP : Pm * Pinv = 1 := by
    simp only [Pm, Pinv]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPP' : Pinv * Pm = 1 := by
    simp only [Pm, Pinv]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let pr : (Fin N → ℂ) →ₗ[ℂ] (Fin p ⊕ Fin q → ℂ) :=
    (Matrix.mulVecLin Pinv).comp (LinearMap.funLeft ℂ ℂ e.symm)
  have hpr : ∀ x, pr x = Pinv *ᵥ (x ∘ e.symm) := fun x => rfl
  have hback : ∀ x, x ∘ e.symm = Pm *ᵥ pr x := fun x => by
    rw [hpr, Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
  have hpr_inj : Function.Injective pr := by
    intro x y hxy
    have h1 : x ∘ e.symm = y ∘ e.symm := by rw [hback, hback, hxy]
    funext i
    have := congrFun h1 (e i)
    simpa using this
  have hkey : ∀ x, cform G x x = star (pr x) ⬝ᵥ (Formalism.UG.Jpq p q *ᵥ pr x) := by
    intro x
    have h1 : cform G x x = star (x ∘ e.symm) ⬝ᵥ ((G.reindex e e) *ᵥ (x ∘ e.symm)) := by
      simp only [cform, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
      rw [show (x ∘ e.symm) ∘ e.symm.symm = x by funext i; simp]
      rw [show star (x ∘ e.symm) = star x ∘ e.symm from rfl, dotProduct_comp_equiv_symm]
      congr 1
      funext i
      simp
    rw [h1, hback, ← hP, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  have hJ : ∀ y : Fin p ⊕ Fin q → ℂ, star y ⬝ᵥ (Formalism.UG.Jpq p q *ᵥ y) =
      ∑ a, star (y (Sum.inl a)) * y (Sum.inl a) - ∑ b, star (y (Sum.inr b)) * y (Sum.inr b) := by
    intro y
    simp only [Formalism.UG.Jpq, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
      Matrix.zero_apply, Matrix.neg_apply, Pi.star_apply]
    simp [Finset.sum_ite_eq, sub_eq_add_neg, Finset.sum_neg_distrib]
  let w : ι → Fin q → ℂ := fun l b => pr (c l) (Sum.inr b)
  have hw : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    set x := ∑ l, d l • c l with hx
    have hprx : ∀ s, pr x s = ∑ l, d l * pr (c l) s := by
      intro s
      rw [hx, map_sum]
      simp
    have hinr : ∀ b, pr x (Sum.inr b) = 0 := by
      intro b
      rw [hprx]
      have := congrFun hd b
      simpa [w] using this
    have hre := hneg d
    rw [← hx, hkey, hJ] at hre
    simp only [hinr, star_zero, mul_zero, Finset.sum_const_zero, sub_zero] at hre
    have hsq : ∀ a, star (pr x (Sum.inl a)) * pr x (Sum.inl a) = ((Complex.normSq (pr x (Sum.inl a)) : ℝ) : ℂ) := by
      intro a
      rw [Complex.normSq_eq_conj_mul_self]
      rfl
    simp only [hsq] at hre
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at hre
    have hnn : ∀ a ∈ Finset.univ, 0 ≤ Complex.normSq (pr x (Sum.inl a)) := fun a _ => Complex.normSq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hre (Finset.sum_nonneg hnn))
    have hinl : ∀ a, pr x (Sum.inl a) = 0 := fun a => Complex.normSq_eq_zero.1 (hzero a (Finset.mem_univ _))
    have hx0 : pr x = 0 := by
      funext s
      cases s with
      | inl a => exact hinl a
      | inr b => exact hinr b
    have hx00 : x = 0 := hpr_inj (by rw [hx0, map_zero])
    exact (Fintype.linearIndependent_iff.1 hc) d hx00
  have := hw.fintype_card_le_finrank
  simpa using this
end Formalism.L2.SG.Pf
