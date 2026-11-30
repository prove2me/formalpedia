-- Prove2me | solution 1 for PI.SchurPlaces.LeviLA.levi_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:02.583733+00:00
-- url     : https://prove2.me/submissions/c96fca9e-4038-49cc-a477-ee8d6eb6f32c

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Theorems.hex_33.hex_a0.Thm_PI_SchurPlaces_LeviLA_hJ_smul_right
import Theorems.hex_da.hex_ff.Thm_PI_SchurPlaces_LeviLA_hJ_sum_right
import Theorems.hex_c3.hex_28.Thm_PI_SchurPlaces_LeviLA_unitary_of_hJ
import Theorems.hex_d5.hex_1b.Thm_PI_SchurPlaces_LeviLA_spanLt_top
import Theorems.hex_8c.hex_00.Thm_PI_SchurPlaces_LeviLA_e_mem
import Theorems.hex_9b.hex_11.Thm_PI_SchurPlaces_LeviLA_perp_e
import Theorems.hex_f2.hex_a6.Thm_PI_SchurPlaces_LeviLA_U_X
import Theorems.hex_f0.hex_b1.Thm_PI_SchurPlaces_LeviLA_Uw
import Theorems.hex_ba.hex_aa.Thm_PI_SchurPlaces_LeviLA_Vm_fix
import Theorems.hex_fc.hex_74.Thm_PI_SchurPlaces_LeviLA_Vm_w
import Theorems.hex_c4.hex_58.Thm_PI_SchurPlaces_LeviLA_Vm_hJ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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


section
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
namespace PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
private theorem hJ_conj_lemma (x y : Fin n → ℂ) : star (hJ ε x y) = hJ ε y x := by
  unfold hJ Formalism.REAL.Jm
  simp only [Matrix.mulVec_diagonal, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_comm]
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
section U
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
variable {U}
end U
end PI.SchurPlaces.LeviLA
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
namespace PI.SchurPlaces.LeviLA
theorem _root_.solution (H : Frame ε e f z w) (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * U = Formalism.REAL.Jm ε)
    (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ V : (Matrix (Fin n) (Fin n) ℂ)ˣ, (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * V = Formalism.REAL.Jm ε ∧
      (∀ a, (V : Matrix (Fin n) (Fin n) ℂ) *ᵥ e a = e a) ∧ (∀ a, (V : Matrix (Fin n) (Fin n) ℂ) *ᵥ f a = f a) ∧
      (V : Matrix (Fin n) (Fin n) ℂ) *ᵥ z = z ∧
      (∀ a b, hJ ε (w a) ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b) =
        hJ ε (w a) ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b)) ∧
      InN ε e z (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * U) := by
  have hVJ : (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε * Vm (ε := ε) U w = Formalism.REAL.Jm ε :=
    unitary_of_hJ ε _ (Vm_hJ H hU hS)
  have hJJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
    unfold Formalism.REAL.Jm
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    split_ifs <;> norm_num
  have hleft : (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) * Vm (ε := ε) U w = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Vm (ε := ε) U w)ᴴ, hVJ, hJJ]
  have hright : Vm (ε := ε) U w * (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) = 1 :=
    by first
      | exact mul_eq_one_comm.1 hleft
      | exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hleft
  have hfe : ∀ a, Vm (ε := ε) U w *ᵥ e a = e a := fun a =>
    Vm_fix _ (fun b => by rw [← hJ_conj_lemma, H.ew, star_zero])
  refine ⟨⟨Vm (ε := ε) U w, Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε, hright, hleft⟩,
    hVJ, hfe, fun a => Vm_fix _ (fun b => by rw [← hJ_conj_lemma, H.fw, star_zero]),
    Vm_fix _ (fun b => by rw [← hJ_conj_lemma, H.zw, star_zero]), ?_, ?_⟩
  · intro a b
    show hJ ε (w a) (Vm (ε := ε) U w *ᵥ w b) = _
    rw [Vm_w H]
    unfold uu Mm
    rw [hJ_sum_right]
    simp [hJ_smul_right, H.ww]
  · show InN ε e z ((Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *
      (U : Matrix (Fin n) (Fin n) ℂ))
    have hinv : ∀ v, Vm (ε := ε) U w *ᵥ v = v →
        (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *ᵥ v = v := fun v hv => by
      conv_lhs => rw [← hv]
      rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    have hXfix : ∀ x ∈ Xs e, (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *ᵥ x = x := by
      intro x hx
      apply hinv
      induction hx using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨a, rfl⟩ := hv
        exact hfe a
      | zero => exact Matrix.mulVec_zero _
      | add u v _ _ hu hv => rw [Matrix.mulVec_add, hu, hv]
      | smul c u _ hu => rw [Matrix.mulVec_smul, hu]
    have hz : (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *ᵥ z = z :=
      hinv z (Vm_fix _ (fun b => by rw [← hJ_conj_lemma, H.zw, star_zero]))
    have huu : ∀ b, (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *ᵥ uu (ε := ε) U w b = w b :=
      fun b => by rw [← Vm_w H b, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    have hsub : ∀ v, ((Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *
        (U : Matrix (Fin n) (Fin n) ℂ) - 1) *ᵥ v =
        (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *ᵥ ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) - v :=
      fun v => by rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hUsub : ∀ v, ((U : Matrix (Fin n) (Fin n) ℂ) - 1) *ᵥ v = (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v - v :=
      fun v => by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hzX : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ z - z ∈ Xs e := by
      rw [← hUsub, ← spanLt_top]; exact hS.2
    have hUz : (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *ᵥ ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) =
        (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ z := by
      have e1 : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ z = z + ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ z - z) := by abel
      rw [e1, Matrix.mulVec_add, hz, hXfix _ hzX]
    have hwb : ∀ b, (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *ᵥ
        ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b) - w b =
        (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b - uu (ε := ε) U w b := fun b => by
      have e1 : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b = uu (ε := ε) U w b +
          ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b - uu (ε := ε) U w b) := by abel
      conv_lhs => rw [e1]
      rw [Matrix.mulVec_add, huu, hXfix _ (Uw H hU hS b)]
      abel
    refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
    · rw [hsub]
      have hd := hS.1 a
      rw [hUsub] at hd
      rw [hXfix _ (U_X U hS (e_mem e a))]
      exact hd
    · rw [hsub, hUz, ← hUsub]
      exact hS.2
    · rw [hsub, spanLt_top]
      have hx := perp_e H y hy
      let D : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
        Matrix.mulVecLin ((Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *
          (U : Matrix (Fin n) (Fin n) ℂ)) - LinearMap.id
      have hD : ∀ v, D v = (Formalism.REAL.Jm ε * (Vm (ε := ε) U w)ᴴ * Formalism.REAL.Jm ε) *ᵥ
          ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) - v := fun v => by
        simp only [D, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
          Matrix.mulVec_mulVec]
      have hmem : ∀ v, D v ∈ Xs e → v ∈ (Xs e).comap D := fun v h => h
      have h1 : y - (hJ ε z y / hJ ε z z) • z - ∑ b, hJ ε (w b) y • w b ∈ (Xs e).comap D := by
        apply hmem
        rw [hD, hXfix _ (U_X U hS hx)]
        exact Submodule.sub_mem _ (U_X U hS hx) hx
      have h2 : z ∈ (Xs e).comap D := by
        apply hmem; rw [hD, hUz]; exact hzX
      have h3 : ∀ b, w b ∈ (Xs e).comap D := fun b => by
        apply hmem; rw [hD, hwb]; exact Uw H hU hS b
      have h4 : y ∈ (Xs e).comap D := by
        have h3' : ∑ b, hJ ε (w b) y • w b ∈ (Xs e).comap D :=
          Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (hJ ε (w b) y) (h3 b)
        have := Submodule.add_mem _ (Submodule.add_mem _ h1
          (Submodule.smul_mem _ (hJ ε z y / hJ ε z z) h2)) h3'
        convert this using 1
        abel
      have h5 := h4
      rw [Submodule.mem_comap, hD] at h5
      exact h5
end PI.SchurPlaces.LeviLA
