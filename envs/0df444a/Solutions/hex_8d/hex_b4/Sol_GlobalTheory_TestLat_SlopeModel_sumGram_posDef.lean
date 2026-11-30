-- Prove2me | solution 1 for GlobalTheory.TestLat.SlopeModel.sumGram_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:43:51.629385+00:00
-- url     : https://prove2.me/submissions/9d501834-db85-4658-97c0-4c0e1c2b96aa

import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_91.hex_7f.Thm_Formalism_L2_Col_linearIndependent_map
import Theorems.hex_9f.hex_9b.Thm_Formalism_L2_Col_map_pairP
import Theorems.hex_7c.hex_82.Thm_Formalism_L2_Col_nfL_apply
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_5e.hex_b6.Thm_Formalism_L2_DIV_bVVfun_int
import Theorems.hex_a3.hex_29.Thm_Formalism_L2_DIV_pairK_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_L2_DIV_ps_factor
import Theorems.hex_80.hex_27.Thm_Formalism_L2_DIV_ps_nfL_pos
import Theorems.hex_53.hex_da.Thm_Formalism_L2_DIV_ps_nfL_symm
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
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder Kronecker MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.SlopeModel
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ} {C : Type}
open NumberField
open scoped Matrix ComplexOrder
open scoped Kronecker MatrixOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ}
  {C : Type}
omit [NumberField K]
namespace GlobalTheory.TestLat.SlopeModel
namespace _root_.GlobalTheory.TestLat.SlopeModel
theorem _root_.solution (lam : ι → _root_.Formalism.BasicNotions.DomWeight n) (e : Fin N ≃ C × _root_.Formalism.L2.DIV.VVIdx lam) [Finite C]
    (G : ι → Matrix (Fin n) (Fin n) K) (φ : K →+* ℂ) (hG : ∀ τ, ((G τ).map φ).PosDef) :
    ((_root_.GlobalTheory.TestLat.sumGram lam e G).map φ).PosDef := by
  classical
  choose B hB hBT using fun τ => _root_.Formalism.L2.DIV.ps_factor (hG τ).transpose
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = ∏ τ, ((G τ).map φ).det ^ (lam τ).detShift := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    exact Finset.prod_pos fun τ _ => zpow_pos (hG τ).det_pos _
  have hDstar : star D = D := Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp hDpos).2.symm
  obtain ⟨w, hw⟩ : ∃ w : _root_.Formalism.L2.DIV.VVIdx lam → MvPolynomial (ι × Fin n × Fin n) ℂ,
      w = fun i => _root_.Formalism.GradedWeylDivisibility.blockAct ℂ B (MvPolynomial.map φ (_root_.Formalism.L2.DIV.bVVfun K lam i)) := ⟨_, rfl⟩
  have hcoef : ∀ i (m : ι × Fin n × Fin n →₀ ℕ),
      φ (star (MvPolynomial.coeff m (_root_.Formalism.L2.DIV.bVVfun K lam i))) =
        star (φ (MvPolynomial.coeff m (_root_.Formalism.L2.DIV.bVVfun K lam i))) := by
    intro i m
    obtain ⟨P, hP⟩ := _root_.Formalism.L2.DIV.bVVfun_int K lam i
    rw [hP, MvPolynomial.coeff_map]
    simp
  have hentry : ∀ a b, (_root_.GlobalTheory.TestLat.sumGram lam e G).map φ a b =
      if (e a).1 = (e b).1 then D * _root_.Formalism.L2.Col.nfL lam (w (e a).2) (w (e b).2) else 0 := by
    intro a b
    simp only [Matrix.map_apply, _root_.GlobalTheory.TestLat.sumGram, Matrix.of_apply]
    split_ifs
    · rw [_root_.Formalism.L2.DIV.pairK_apply, _root_.Formalism.L2.DIV.bVV_coe, _root_.Formalism.L2.DIV.bVV_coe, _root_.Formalism.L2.Col.map_pairP φ lam G B hBT _ _ (hcoef _), _root_.Formalism.L2.Col.nfL_apply, hD, hw]
    · exact map_zero φ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro a b
    rw [hentry, hentry]
    by_cases h : (e a).1 = (e b).1
    · rw [if_pos h.symm, if_pos h, star_mul', hDstar, _root_.Formalism.L2.DIV.ps_nfL_symm]
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  intro x hx
  rcases isEmpty_or_nonempty C with hC | hC
  · exact absurd (funext fun a => (hC.false (e a).1).elim) hx
  obtain ⟨c0⟩ := hC
  haveI : Finite (_root_.Formalism.L2.DIV.VVIdx lam) :=
    Finite.of_injective (fun i => e.symm (c0, i)) (fun i j h => by simpa using h)
  letI := Fintype.ofFinite C
  letI := Fintype.ofFinite (_root_.Formalism.L2.DIV.VVIdx lam)
  have hinv : (_root_.Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (B τ)⁻¹)).comp (_root_.Formalism.GradedWeylDivisibility.blockAct ℂ B) =
      AlgHom.id ℂ (MvPolynomial (ι × Fin n × Fin n) ℂ) := by
    rw [_root_.Formalism.L2.DIV.blockAct_comp]
    have h1 : (fun τ => B τ * (B τ)⁻¹) = fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) :=
      funext fun τ => Matrix.mul_nonsing_inv _ (hB τ)
    rw [h1, _root_.Formalism.L2.DIV.blockAct_one]
  have hUinj : Function.Injective (_root_.Formalism.GradedWeylDivisibility.blockAct ℂ B :
      MvPolynomial (ι × Fin n × Fin n) ℂ → MvPolynomial (ι × Fin n × Fin n) ℂ) := by
    intro p q hpq
    have h2 := congrArg (_root_.Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (B τ)⁻¹)) hpq
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hinv] at h2
    simpa using h2
  have hli : LinearIndependent ℂ w := by
    have h3 := _root_.Formalism.L2.Col.linearIndependent_map φ (_root_.Formalism.L2.DIV.bVVfun K lam) (_root_.Formalism.L2.DIV.bVVfun_spec K lam).1
    rw [hw]
    exact h3.map' (_root_.Formalism.GradedWeylDivisibility.blockAct ℂ B).toLinearMap (LinearMap.ker_eq_bot.mpr hUinj)
  obtain ⟨W, hW⟩ : ∃ W : C → MvPolynomial (ι × Fin n × Fin n) ℂ,
      W = fun c => ∑ i, x (e.symm (c, i)) • w i := ⟨_, rfl⟩
  have key : star x ⬝ᵥ ((_root_.GlobalTheory.TestLat.sumGram lam e G).map φ) *ᵥ x =
      D * ∑ c, _root_.Formalism.L2.Col.nfL lam (W c) (W c) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hentry]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    conv_lhs =>
      enter [2, c, 2, i, 2]
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (γ := _root_.Formalism.L2.DIV.VVIdx lam) (f := fun i j => D * _)]
    simp only [Complex.star_def, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [key]
  refine mul_pos hDpos (Finset.sum_pos' (fun c _ => ?_) ?_)
  · by_cases hc : W c = 0
    · rw [hc]
      simp
    · exact (_root_.Formalism.L2.DIV.ps_nfL_pos lam _ hc).le
  · obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    refine ⟨(e a).1, Finset.mem_univ _, _root_.Formalism.L2.DIV.ps_nfL_pos lam _ ?_⟩
    intro h0
    rw [hW] at h0
    have h4 := Fintype.linearIndependent_iff.mp hli _ h0 (e a).2
    simp at h4
    exact ha h4
end _root_.GlobalTheory.TestLat.SlopeModel
end GlobalTheory.TestLat.SlopeModel
