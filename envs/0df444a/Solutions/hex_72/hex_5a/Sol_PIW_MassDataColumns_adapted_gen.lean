-- Prove2me | solution 1 for PIW.MassDataColumns.adapted_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:33.160718+00:00
-- url     : https://prove2.me/submissions/b373100e-155d-43ed-bd00-6c9588ccf99a

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd
import Theorems.hex_6f.hex_26.Thm_P2M_PIW_MassDataColumns_dlH_dlH__c37c596920ba
import Theorems.hex_a2.hex_82.Thm_PIW_MassDataColumns_nMat_col_w
import Theorems.hex_e2.hex_b9.Thm_PIW_MassDataColumns_nMat_col_frame
import Theorems.hex_16.hex_40.Thm_PIW_MassDataColumns_one_sub_mul_one_add
import Theorems.hex_e3.hex_26.Thm_PIW_MassDataColumns_intO_nMat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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


section
noncomputable section
namespace PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}
private theorem intO_mul' {A B : Matrix (Idx r k) (Idx r k) K} (hA : IntO O A) (hB : IntO O B) :
    IntO O (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact O.sum_mem (fun x _ => O.mul_mem (hA i x) (hB x j))
private theorem intO_one_sub {N : Matrix (Idx r k) (Idx r k) K} (hN : IntO O N) : IntO O (1 - N) := by
  intro i j
  rw [Matrix.sub_apply]
  refine O.sub_mem ?_ (hN i j)
  rw [Matrix.one_apply]
  split_ifs
  exacts [O.one_mem, O.zero_mem]
private theorem intO_one_add {N : Matrix (Idx r k) (Idx r k) K} (hN : IntO O N) : IntO O (1 + N) := by
  intro i j
  rw [Matrix.add_apply]
  refine O.add_mem ?_ (hN i j)
  rw [Matrix.one_apply]
  split_ifs
  exacts [O.one_mem, O.zero_mem]
private theorem nMat_mul_self_eq_zero (o : Idx r k → Fin k → K) (l : Idx r k → K) (g : K) :
    nMat o l g * nMat o l g = 0 := by
  ext t s
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : IsW x
  · have e : nMat o l g x s = 0 := by
      unfold nMat ofCols
      rcases s with a | ((i | u) | b)
      · rfl
      · show coefv o l g i x = 0
        unfold coefv
        rw [if_pos hx]
      · rfl
      · rfl
    rw [e, mul_zero]
  · have e := congrFun (nMat_col_frame o l g x hx) t
    rw [Matrix.mulVec_single_one] at e
    have e' : nMat o l g t x = 0 := e
    rw [e', zero_mul]
end PIW.MassDataColumns
end
end

set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (P : GL (Idx r k) K) (c : Idx r k → Idx r k → K) (y : Fin k → Idx r k → K)
    (a : Idx r k → Idx r k → K) (l : Idx r k → K) (o : Idx r k → Fin k → K) (g : K)
    (hac : ∀ s t, ¬ IsW s → ¬ IsW t → a s ⬝ᵥ c t = if t = dlH s then l s else 0)
    (hay : ∀ s i, ¬ IsW s → a s ⬝ᵥ y i = g * o s i)
    (hl0 : ∀ s, ¬ IsW s → l s ≠ 0) (hlinv : ∀ s, ¬ IsW s → (l s)⁻¹ ∈ O)
    (ho : ∀ s i, o s i ∈ O) (hg : g ∈ O)
    (hC : IntO O (((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * ofCols (colv c y)))
    (u : K) (huO : u ∈ O)
    (hdet : (((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * ofCols (colv c y)).det * u = 1) :
    ∃ Q : GL (Idx r k) K,
      (∀ s, ¬ IsW s → ((Q⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) *ᵥ c s = Pi.single s 1) ∧
      (∀ s, ¬ IsW s → (Q : Matrix (Idx r k) (Idx r k) K)ᵀ *ᵥ a s = l s • Pi.single (dlH s) 1) ∧
      IntO O (((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * (Q : Matrix (Idx r k) (Idx r k) K)) ∧
      IntO O (((Q⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * (P : Matrix (Idx r k) (Idx r k) K)) ∧
      ∀ i, ∃ cc : Idx r k → O, (Q : Matrix (Idx r k) (Idx r k) K) *ᵥ Pi.single (wI i) 1 - y i =
        g • ((Q : Matrix (Idx r k) (Idx r k) K) *ᵥ fun s => (cc s : K)) := by
  classical
  have hPP : ((P : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * (((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPu : IsUnit (((P : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)).det := Matrix.isUnits_det_units P
  have hN2 : (nMat o l g : Matrix (Idx r k) (Idx r k) K) * (nMat o l g : Matrix (Idx r k) (Idx r k) K) = 0 := nMat_mul_self_eq_zero o l g
  have hCu : IsUnit ((((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)) * (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K)).det := isUnit_iff_exists_inv.2 ⟨u, hdet⟩
  have hBeq : (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) = ((P : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) * ((((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)) * (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K)) := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hBu : IsUnit ((ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K)).det := by
    rw [hBeq, Matrix.det_mul]
    exact hPu.mul hCu
  have h1N : IsUnit (1 - (nMat o l g : Matrix (Idx r k) (Idx r k) K)).det := by
    have e := congrArg Matrix.det (one_sub_mul_one_add _ hN2)
    rw [Matrix.det_mul, Matrix.det_one] at e
    exact isUnit_iff_exists_inv.2 ⟨_, e⟩
  have hQu : IsUnit ((ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) * (1 - (nMat o l g : Matrix (Idx r k) (Idx r k) K))).det := by
    rw [Matrix.det_mul]
    exact hBu.mul h1N
  have hdlW : ∀ s : Idx r k, ¬ IsW s → ¬ IsW (dlH s) := by
    intro s hs ⟨j, hj⟩
    apply hs
    rcases s with a' | ((i' | u') | c') <;> simp [dlH] at hj
    exact ⟨i', rfl⟩
  have hcolv : ∀ x, ¬ IsW x → colv c y x = c x := by
    intro x hx
    rcases x with a' | ((i' | u') | c')
    · rfl
    · exact absurd ⟨i', rfl⟩ hx
    · rfl
    · rfl
  have hcol : ∀ s, ¬ IsW s → (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) *ᵥ Pi.single s 1 = c s := by
    intro s hs
    ext t
    rw [Matrix.mulVec_single_one]
    show colv c y s t = c s t
    rw [hcolv s hs]
  have hcolW : ∀ i, (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) *ᵥ Pi.single (wI i) 1 = y i := by
    intro i
    ext t
    rw [Matrix.mulVec_single_one]
    rfl
  have hNv : ∀ v : Idx r k → K, (∀ x, IsW x → v x = 0) → (nMat o l g : Matrix (Idx r k) (Idx r k) K) *ᵥ v = 0 := by
    intro v hv
    ext t
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : IsW x
    · rw [hv x hx, mul_zero]
    · have e := congrFun (nMat_col_frame o l g x hx) t
      rw [Matrix.mulVec_single_one] at e
      have e' : nMat o l g t x = 0 := e
      rw [e', zero_mul]
  have hvB : ∀ (v : Idx r k → K) (x : Idx r k), ¬ IsW x → (v ᵥ* (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K)) x = v ⬝ᵥ c x := by
    intro v x hx
    rw [← hcolv x hx]
    rfl
  have hdotB : ∀ s, ¬ IsW s → ∀ v : Idx r k → K, (∀ x, IsW x → v x = 0) →
      a s ⬝ᵥ ((ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) *ᵥ v) = l s * v (dlH s) := by
    intro s hs v hv
    rw [Matrix.dotProduct_mulVec, dotProduct, Finset.sum_eq_single (dlH s)]
    · rw [hvB _ _ (hdlW s hs), hac s _ hs (hdlW s hs), if_pos rfl]
    · intro x _ hx
      by_cases hW : IsW x
      · rw [hv x hW, mul_zero]
      · rw [hvB _ _ hW, hac s x hs hW, if_neg hx, zero_mul]
    · simp
  let Q : GL (Idx r k) K := Matrix.nonsingInvUnit ((ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) * (1 - (nMat o l g : Matrix (Idx r k) (Idx r k) K))) hQu
  have hQ : (Q : Matrix (Idx r k) (Idx r k) K) = (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) * (1 - (nMat o l g : Matrix (Idx r k) (Idx r k) K)) := rfl
  have hQs : ∀ s, ¬ IsW s → (Q : Matrix (Idx r k) (Idx r k) K) *ᵥ Pi.single s 1 = c s := by
    intro s hs
    rw [hQ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, nMat_col_frame o l g s hs,
      sub_zero, hcol s hs]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← hQs s hs, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · intro s hs
    ext t
    rw [Matrix.mulVec_transpose]
    have hvt : ∀ (M : Matrix (Idx r k) (Idx r k) K) (v : Idx r k → K) (t : Idx r k),
        (v ᵥ* M) t = v ⬝ᵥ (M *ᵥ Pi.single t 1) := by
      intro M v t
      rw [Matrix.mulVec_single_one]
      rfl
    rw [hvt]
    by_cases ht : IsW t
    · obtain ⟨i, rfl⟩ := ht
      have hW0 : ∀ x, IsW x → coefv o l g i x = 0 := by
        intro x hx
        unfold coefv
        rw [if_pos hx]
      rw [hQ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hcolW,
        nMat_col_w, dotProduct_sub, hay s i hs, hdotB s hs _ hW0]
      have hne : (Sum.inr (Sum.inl (Sum.inl i)) : Idx r k) ≠ dlH s := fun h => hdlW s hs ⟨i, h.symm⟩
      rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
      unfold coefv
      rw [if_neg (hdlW s hs), dlH_dlH', mul_comm (l s), mul_assoc, inv_mul_cancel₀ (hl0 s hs), mul_one, sub_self]
    · rw [hQs t ht, hac s t hs ht, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
  · rw [hQ, ← Matrix.mul_assoc]
    exact intO_mul' O hC (intO_one_sub O (intO_nMat O o l g hg ho hlinv))
  · have hinvN : (1 - (nMat o l g : Matrix (Idx r k) (Idx r k) K))⁻¹ = 1 + (nMat o l g : Matrix (Idx r k) (Idx r k) K) := Matrix.inv_eq_right_inv (one_sub_mul_one_add _ hN2)
    let C' : Matrix (Idx r k) (Idx r k) O := fun i j => ⟨((((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)) * (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K)) i j, hC i j⟩
    have hCC : C'.map O.subtype = (((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)) * (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) := by
      ext i j
      rfl
    have hadj : ∀ i j, ((((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)) * (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K)).adjugate i j ∈ O := by
      intro i j
      have e := RingHom.map_adjugate O.subtype C'
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hCC] at e
      rw [← e]
      exact (C'.adjugate i j).2
    have hCinv : IntO O (((((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)) * (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K))⁻¹) := by
      rw [Matrix.inv_eq_left_inv (B := u • ((((P⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)) * (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K)).adjugate) (by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm u, hdet, one_smul])]
      intro i j
      rw [Matrix.smul_apply, smul_eq_mul]
      exact O.mul_mem huO (hadj i j)
    rw [Matrix.coe_units_inv, hQ, Matrix.mul_inv_rev, hinvN, hBeq, Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPu, Matrix.mul_one]
    exact intO_mul' O (intO_one_add O (intO_nMat O o l g hg ho hlinv)) hCinv
  · intro i
    have hvO : ∀ t, (fun t : Idx r k => if IsW t then (0 : K) else o (dlH t) i * (l (dlH t))⁻¹) t ∈ O := by
      intro t
      show (if IsW t then (0 : K) else o (dlH t) i * (l (dlH t))⁻¹) ∈ O
      split_ifs with ht
      · exact O.zero_mem
      · exact O.mul_mem (ho _ _) (hlinv _ (hdlW t ht))
    refine ⟨fun t => ⟨-((fun t : Idx r k => if IsW t then (0 : K) else o (dlH t) i * (l (dlH t))⁻¹) t), O.neg_mem (hvO t)⟩, ?_⟩
    have hcoef : coefv o l g i = g • (fun t : Idx r k => if IsW t then (0 : K) else o (dlH t) i * (l (dlH t))⁻¹) := by
      funext t
      unfold coefv
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [mul_assoc]
    have hvW : ∀ x, IsW x → (fun t : Idx r k => if IsW t then (0 : K) else o (dlH t) i * (l (dlH t))⁻¹) x = 0 := by
      intro x hx
      show (if IsW x then (0 : K) else o (dlH x) i * (l (dlH x))⁻¹) = 0
      rw [if_pos hx]
    have hQv : (Q : Matrix (Idx r k) (Idx r k) K) *ᵥ (fun t : Idx r k => if IsW t then (0 : K) else o (dlH t) i * (l (dlH t))⁻¹) = (ofCols (colv c y) : Matrix (Idx r k) (Idx r k) K) *ᵥ (fun t : Idx r k => if IsW t then (0 : K) else o (dlH t) i * (l (dlH t))⁻¹) := by
      rw [hQ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hNv _ hvW, sub_zero]
    change _ = g • ((Q : Matrix (Idx r k) (Idx r k) K) *ᵥ (-(fun t : Idx r k => if IsW t then (0 : K) else o (dlH t) i * (l (dlH t))⁻¹)))
    rw [Matrix.mulVec_neg, hQv, hQ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, hcolW, nMat_col_w, hcoef, Matrix.mulVec_smul, smul_neg]
    abel
end PIW.MassDataColumns
