-- Prove2me | solution 1 for GlobalTheory.GLm.OpenCell.openCell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:33:29.402588+00:00
-- url     : https://prove2.me/submissions/74e8d529-950a-4d9a-a1c8-a78ccb1d5e7e

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
import Theorems.hex_3a.hex_98.Thm_GlobalTheory_GLm_OpenCell_coe_toG
import Theorems.hex_78.hex_db.Thm_GlobalTheory_GLm_OpenCell_wh_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
namespace GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
section
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a)
include hσ
end
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
private lemma permMatrix_mul_transpose_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Matrix.of (fun r j => if r = σ j then (1 : ZMod g) else 0) *
      Matrix.transpose (Matrix.of (fun r j => if r = σ j then (1 : ZMod g) else 0))) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [eq_comm]
  · intro k _ hk
    have : i ≠ σ k := fun h => hk (by simp [h])
    simp [this]
  · simp
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
private lemma coe_pm_inv_mul_mul_pm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : _root_.GlobalTheory.GLq.Gn g n) :
    (((_root_.GlobalTheory.GLm.pm g σ)⁻¹ * x * _root_.GlobalTheory.GLm.pm g σ :
      _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n) = (x : _root_.GlobalTheory.GLq.Mt g n).submatrix σ σ := by
  set Pm : _root_.GlobalTheory.GLq.Mt g n := Matrix.of (fun r j => if r = σ j then (1 : ZMod g) else 0) with hPm
  have hunit : IsUnit Pm := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_exists_inv.mpr ⟨(Matrix.transpose Pm).det, ?_⟩
    rw [← Matrix.det_mul, hPm, permMatrix_mul_transpose_eq_one, Matrix.det_one]
  have hP : ((_root_.GlobalTheory.GLm.pm g σ : _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n) = Pm := by
    unfold _root_.GlobalTheory.GLm.pm
    exact _root_.GlobalTheory.GLm.OpenCell.coe_toG hunit
  have hPinv : (((_root_.GlobalTheory.GLm.pm g σ)⁻¹ : _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n) =
      Matrix.transpose Pm := by
    calc _ = (((_root_.GlobalTheory.GLm.pm g σ)⁻¹ : _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n) *
          (((_root_.GlobalTheory.GLm.pm g σ : _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n) *
            Matrix.transpose Pm) := by
            rw [hP, permMatrix_mul_transpose_eq_one, mul_one]
      _ = Matrix.transpose Pm := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [Units.val_mul, Units.val_mul, hPinv, hP]
  ext i j
  simp [Pm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
private lemma entN_eq_apply_of_lt' {A : Type} [Zero A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) {i j : ℕ}
    (hi : i < n) (hj : j < n) : _root_.Formalism.MainNotions.ArithmeticCylinders.entN M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [_root_.Formalism.MainNotions.ArithmeticCylinders.entN, hi, hj]
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
private lemma entN_fin_eq_apply {A : Type} [Zero A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    _root_.Formalism.MainNotions.ArithmeticCylinders.entN M i j = M i j := by
  simp [_root_.Formalism.MainNotions.ArithmeticCylinders.entN]
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma isUniUp_and_inPar_iff_good (M : _root_.GlobalTheory.GLq.Mt g (a + b)) :
    _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp M ∧ _root_.GlobalTheory.GLq.InPar a (M.submatrix σ σ) ↔
      _root_.GlobalTheory.GLm.OpenCell.Good b M := by
  unfold _root_.GlobalTheory.GLm.OpenCell.Good _root_.GlobalTheory.GLq.InPar
  refine and_congr_right fun _ => ⟨fun h i j hi hj hjn => ?_, fun h i j hj hi => ?_⟩
  · have hI := hσ (σ.symm ⟨i, by omega⟩)
    have hJ := hσ (σ.symm ⟨j, hjn⟩)
    simp only [Equiv.apply_symm_apply] at hI hJ
    have hIa : a ≤ ((σ.symm ⟨i, by omega⟩ : Fin (a + b)) : ℕ) := by
      by_contra hlt
      rw [if_pos (by omega)] at hI
      omega
    have hJa : ((σ.symm ⟨j, hjn⟩ : Fin (a + b)) : ℕ) < a := by
      by_contra hle
      rw [if_neg hle] at hJ
      omega
    have := h _ _ hJa hIa
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    rw [entN_eq_apply_of_lt' _ (by omega) hjn]
    exact this
  · have hI := hσ i
    have hJ := hσ j
    rw [if_neg (by omega)] at hI
    rw [if_pos hj] at hJ
    have := h (σ i) (σ j) (by omega) (by omega) (σ j).2
    rw [entN_fin_eq_apply] at this
    exact this
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
private lemma isUnit_of_isUniUp' {n : ℕ} {M : _root_.GlobalTheory.GLq.Mt g n} (h : _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp M) :
    IsUnit M := by
  unfold _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp at h
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular]
  · simp [(h _ _).2 rfl]
  · intro i j hij
    exact (h i j).1 hij
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma tl_submatrix_apply (M : _root_.GlobalTheory.GLq.Mt g (a + b)) (i j : Fin a) :
    _root_.GlobalTheory.GLq.tl a (M.submatrix σ σ) i j = M ⟨b + i, by omega⟩ ⟨b + j, by omega⟩ := by
  unfold _root_.GlobalTheory.GLq.tl
  rw [entN_eq_apply_of_lt' _ (by omega) (by omega), Matrix.submatrix_apply]
  congr 1 <;> apply Fin.ext <;> rw [hσ] <;> simp
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma isUniUp_tl_of_good {M : _root_.GlobalTheory.GLq.Mt g (a + b)}
    (hM : _root_.GlobalTheory.GLm.OpenCell.Good b M) :
    _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (_root_.GlobalTheory.GLq.tl a (M.submatrix σ σ)) := by
  intro i j
  rw [tl_submatrix_apply hσ]
  refine ⟨fun h => (hM.1 _ _).1 ?_, fun h => (hM.1 _ _).2 ?_⟩
  · rw [Fin.lt_def] at h ⊢
    simp only
    omega
  · simp [h]
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma br_submatrix_apply (M : _root_.GlobalTheory.GLq.Mt g (a + b)) (i j : Fin b) :
    _root_.GlobalTheory.GLq.br a b (M.submatrix σ σ) i j = M ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  unfold _root_.GlobalTheory.GLq.br
  rw [entN_eq_apply_of_lt' _ (by omega) (by omega), Matrix.submatrix_apply]
  congr 1 <;> apply Fin.ext <;> rw [hσ] <;> simp
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma isUniUp_br_of_good {M : _root_.GlobalTheory.GLq.Mt g (a + b)}
    (hM : _root_.GlobalTheory.GLm.OpenCell.Good b M) :
    _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (_root_.GlobalTheory.GLq.br a b (M.submatrix σ σ)) := by
  intro i j
  rw [br_submatrix_apply hσ]
  refine ⟨fun h => (hM.1 _ _).1 ?_, fun h => (hM.1 _ _).2 ?_⟩
  · rw [Fin.lt_def] at h ⊢
    simpa using h
  · simp [h]
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma good_bd_of_isUniUp {u : _root_.GlobalTheory.GLq.Mt g a}
    {v : _root_.GlobalTheory.GLq.Mt g b} (hu : _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp u) (hv : _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp v) :
    _root_.GlobalTheory.GLm.OpenCell.Good b (_root_.GlobalTheory.GLm.OpenCell.bd (a + b) u v) := by
  refine ⟨fun r s => ⟨fun h => ?_, fun h => ?_⟩, fun i j hi hj hjn => ?_⟩
  · rw [Fin.lt_def] at h
    simp only [_root_.GlobalTheory.GLm.OpenCell.bd]
    split_ifs with h1 h2 h2
    · rw [entN_eq_apply_of_lt' _ h1 h2]
      exact (hv _ _).1 (by rw [Fin.lt_def]; exact h)
    · rfl
    · rfl
    · rw [entN_eq_apply_of_lt' _ (by omega) (by omega)]
      exact (hu _ _).1 (by rw [Fin.lt_def]; simp only; omega)
  · subst h
    simp only [_root_.GlobalTheory.GLm.OpenCell.bd]
    split_ifs with h1
    · rw [entN_eq_apply_of_lt' _ h1 h1]
      exact (hv _ _).2 rfl
    · rw [entN_eq_apply_of_lt' _ (by omega) (by omega)]
      exact (hu _ _).2 rfl
  · rw [entN_eq_apply_of_lt' _ (by omega) hjn]
    simp only [_root_.GlobalTheory.GLm.OpenCell.bd]
    rw [if_pos hi, if_neg (by omega)]
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma bd_tl_br_eq_of_good {M : _root_.GlobalTheory.GLq.Mt g (a + b)}
    (hM : _root_.GlobalTheory.GLm.OpenCell.Good b M) :
    _root_.GlobalTheory.GLm.OpenCell.bd (a + b) (_root_.GlobalTheory.GLq.tl a (M.submatrix σ σ))
      (_root_.GlobalTheory.GLq.br a b (M.submatrix σ σ)) = M := by
  ext r s
  simp only [_root_.GlobalTheory.GLm.OpenCell.bd]
  split_ifs with h1 h2 h2
  · rw [entN_eq_apply_of_lt' _ h1 h2, br_submatrix_apply hσ]
  · have := hM.2 r s h1 (by omega) s.2
    rw [entN_fin_eq_apply] at this
    exact this.symm
  · exact ((hM.1 r s).1 (by rw [Fin.lt_def]; omega)).symm
  · rw [entN_eq_apply_of_lt' _ (by omega) (by omega), tl_submatrix_apply hσ]
    congr 1 <;> apply Fin.ext <;> simp <;> omega
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma tl_bd_submatrix (u : _root_.GlobalTheory.GLq.Mt g a) (v : _root_.GlobalTheory.GLq.Mt g b) :
    _root_.GlobalTheory.GLq.tl a ((_root_.GlobalTheory.GLm.OpenCell.bd (a + b) u v).submatrix σ σ) = u := by
  ext i j
  rw [tl_submatrix_apply hσ]
  simp only [_root_.GlobalTheory.GLm.OpenCell.bd]
  rw [if_neg (by omega), if_neg (by omega), entN_eq_apply_of_lt' _ (by omega) (by omega)]
  congr 1 <;> apply Fin.ext <;> simp
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) in
include hσ in
private lemma br_bd_submatrix (u : _root_.GlobalTheory.GLq.Mt g a) (v : _root_.GlobalTheory.GLq.Mt g b) :
    _root_.GlobalTheory.GLq.br a b ((_root_.GlobalTheory.GLm.OpenCell.bd (a + b) u v).submatrix σ σ) = v := by
  ext i j
  rw [br_submatrix_apply hσ]
  simp only [_root_.GlobalTheory.GLm.OpenCell.bd]
  rw [if_pos i.2, if_pos j.2, entN_fin_eq_apply]
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
private lemma entN_eq_zero_of_le {A : Type} [Zero A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) {i j : ℕ}
    (h : n ≤ i ∨ n ≤ j) : _root_.Formalism.MainNotions.ArithmeticCylinders.entN M i j = 0 := by
  unfold _root_.Formalism.MainNotions.ArithmeticCylinders.entN
  rw [dif_neg]
  omega
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
private lemma entN_bd_superdiagonal {a b : ℕ} (u : _root_.GlobalTheory.GLq.Mt g a)
    (v : _root_.GlobalTheory.GLq.Mt g b) {j : ℕ} (hj : j + 1 < a + b) :
    _root_.Formalism.MainNotions.ArithmeticCylinders.entN (_root_.GlobalTheory.GLm.OpenCell.bd (a + b) u v) j (j + 1) =
      _root_.Formalism.MainNotions.ArithmeticCylinders.entN v j (j + 1) + if b ≤ j then _root_.Formalism.MainNotions.ArithmeticCylinders.entN u (j - b) (j - b + 1) else 0 := by
  rw [entN_eq_apply_of_lt' _ (by omega) hj]
  simp only [_root_.GlobalTheory.GLm.OpenCell.bd]
  split_ifs <;> first
    | (exfalso; omega)
    | (simp; done)
    | (rw [entN_eq_zero_of_le v (Or.inr (by omega))]; simp; done)
    | (rw [entN_eq_zero_of_le v (Or.inl (by omega)), zero_add]; congr 1; omega)
open Polynomial in
open scoped Classical in
variable {g : ℕ} [Fact g.Prime] in
private lemma supFrom_zero_bd {a b : ℕ} (u : _root_.GlobalTheory.GLq.Mt g a)
    (v : _root_.GlobalTheory.GLq.Mt g b) :
    _root_.GlobalTheory.GLm.supFrom 0 (_root_.GlobalTheory.GLm.OpenCell.bd (a + b) u v) =
      _root_.GlobalTheory.GLm.supFrom 0 u + _root_.GlobalTheory.GLm.supFrom 0 v := by
  unfold _root_.GlobalTheory.GLm.supFrom
  rw [Finset.sum_congr rfl fun j hj => entN_bd_superdiagonal u v
    (by simp only [Finset.mem_Ico] at hj; omega), Finset.sum_add_distrib, add_comm]
  congr 1
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Finset.sum_eq_zero]
      · simp
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        rw [if_neg (by omega)]
    · rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico, show a + b - 1 = b + (a - 1) by omega,
        Finset.sum_range_add, Finset.sum_eq_zero (fun j hj => by
          simp only [Finset.mem_range] at hj; rw [if_neg (by omega)]), zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · refine (Finset.sum_subset (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
      fun j _ hj => ?_).symm
    simp only [Finset.mem_Ico, not_and, not_lt] at hj
    exact entN_eq_zero_of_le v (Or.inr (by omega))
end GlobalTheory.GLm.OpenCell
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
open Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.OpenCell
namespace _root_.GlobalTheory.GLm.OpenCell
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (a b n : ℕ) (σ : Equiv.Perm (Fin n)) (Φ : _root_.GlobalTheory.GLq.Gn g a → _root_.GlobalTheory.GLq.Gn g b → ℂ), n = a + b → (∀ j : Fin n, (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) → ((Finset.univ.filter fun x : _root_.GlobalTheory.GLq.Gn g n => _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (x : _root_.GlobalTheory.GLq.Mt g n) ∧ _root_.GlobalTheory.GLq.InPar a (((_root_.GlobalTheory.GLm.pm g σ)⁻¹ * x * _root_.GlobalTheory.GLm.pm g σ : _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n)).card : ℂ)⁻¹ * (∑ x : _root_.GlobalTheory.GLq.Gn g n, if _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (x : _root_.GlobalTheory.GLq.Mt g n) ∧ _root_.GlobalTheory.GLq.InPar a (((_root_.GlobalTheory.GLm.pm g σ)⁻¹ * x * _root_.GlobalTheory.GLm.pm g σ : _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n) then (ψ (_root_.GlobalTheory.GLm.supFrom 0 (x : _root_.GlobalTheory.GLq.Mt g n)))⁻¹ * Φ (_root_.GlobalTheory.GLq.toG (_root_.GlobalTheory.GLq.tl a (((_root_.GlobalTheory.GLm.pm g σ)⁻¹ * x * _root_.GlobalTheory.GLm.pm g σ : _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n))) (_root_.GlobalTheory.GLq.toG (_root_.GlobalTheory.GLq.br a b (((_root_.GlobalTheory.GLm.pm g σ)⁻¹ * x * _root_.GlobalTheory.GLm.pm g σ : _root_.GlobalTheory.GLq.Gn g n) : _root_.GlobalTheory.GLq.Mt g n))) else 0) = _root_.GlobalTheory.GLq.wh ψ (fun x => _root_.GlobalTheory.GLq.wh ψ (Φ x)) := by
  intro g _ ψ a b n σ Φ hn hσ
  subst hn
  simp only [coe_pm_inv_mul_mul_pm, _root_.GlobalTheory.GLm.OpenCell.wh_eq]
  rw [← Finset.sum_filter]
  set S := Finset.univ.filter fun x : _root_.GlobalTheory.GLq.Gn g (a + b) =>
    _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (x : _root_.GlobalTheory.GLq.Mt g (a + b)) ∧
      _root_.GlobalTheory.GLq.InPar a ((x : _root_.GlobalTheory.GLq.Mt g (a + b)).submatrix σ σ) with hS
  set UA := Finset.univ.filter fun u : _root_.GlobalTheory.GLq.Gn g a => _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (u : _root_.GlobalTheory.GLq.Mt g a)
  set UB := Finset.univ.filter fun v : _root_.GlobalTheory.GLq.Gn g b => _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (v : _root_.GlobalTheory.GLq.Mt g b)
  have hmem : ∀ x, x ∈ S ↔ _root_.GlobalTheory.GLm.OpenCell.Good b (x : _root_.GlobalTheory.GLq.Mt g (a + b)) := by
    intro x
    rw [hS, Finset.mem_filter, isUniUp_and_inPar_iff_good hσ]
    simp
  have hmemT : ∀ p : _root_.GlobalTheory.GLq.Gn g a × _root_.GlobalTheory.GLq.Gn g b, p ∈ UA ×ˢ UB ↔
      _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (p.1 : _root_.GlobalTheory.GLq.Mt g a) ∧ _root_.Formalism.MainNotions.ArithmeticCylinders.IsUniUp (p.2 : _root_.GlobalTheory.GLq.Mt g b) := by
    intro p
    simp [UA, UB]
  let toPair : _root_.GlobalTheory.GLq.Gn g (a + b) → _root_.GlobalTheory.GLq.Gn g a × _root_.GlobalTheory.GLq.Gn g b := fun x =>
    (_root_.GlobalTheory.GLq.toG (_root_.GlobalTheory.GLq.tl a ((x : _root_.GlobalTheory.GLq.Mt g (a + b)).submatrix σ σ)),
      _root_.GlobalTheory.GLq.toG (_root_.GlobalTheory.GLq.br a b ((x : _root_.GlobalTheory.GLq.Mt g (a + b)).submatrix σ σ)))
  let ofPair : _root_.GlobalTheory.GLq.Gn g a × _root_.GlobalTheory.GLq.Gn g b → _root_.GlobalTheory.GLq.Gn g (a + b) := fun p =>
    _root_.GlobalTheory.GLq.toG (_root_.GlobalTheory.GLm.OpenCell.bd (a + b) (p.1 : _root_.GlobalTheory.GLq.Mt g a)
      (p.2 : _root_.GlobalTheory.GLq.Mt g b))
  have hfst : ∀ x ∈ S, ((toPair x).1 : _root_.GlobalTheory.GLq.Mt g a) =
      _root_.GlobalTheory.GLq.tl a ((x : _root_.GlobalTheory.GLq.Mt g (a + b)).submatrix σ σ) := fun x hx =>
    _root_.GlobalTheory.GLm.OpenCell.coe_toG
      (isUnit_of_isUniUp' (isUniUp_tl_of_good hσ ((hmem x).1 hx)))
  have hsnd : ∀ x ∈ S, ((toPair x).2 : _root_.GlobalTheory.GLq.Mt g b) =
      _root_.GlobalTheory.GLq.br a b ((x : _root_.GlobalTheory.GLq.Mt g (a + b)).submatrix σ σ) := fun x hx =>
    _root_.GlobalTheory.GLm.OpenCell.coe_toG
      (isUnit_of_isUniUp' (isUniUp_br_of_good hσ ((hmem x).1 hx)))
  have hof : ∀ p ∈ UA ×ˢ UB, ((ofPair p : _root_.GlobalTheory.GLq.Gn g (a + b)) : _root_.GlobalTheory.GLq.Mt g (a + b)) =
      _root_.GlobalTheory.GLm.OpenCell.bd (a + b) (p.1 : _root_.GlobalTheory.GLq.Mt g a) (p.2 : _root_.GlobalTheory.GLq.Mt g b) := by
    intro p hp
    rw [hmemT] at hp
    exact _root_.GlobalTheory.GLm.OpenCell.coe_toG
      (isUnit_of_isUniUp' (good_bd_of_isUniUp hσ hp.1 hp.2).1)
  have hi : ∀ x ∈ S, toPair x ∈ UA ×ˢ UB := by
    intro x hx
    rw [hmemT, hfst x hx, hsnd x hx]
    exact ⟨isUniUp_tl_of_good hσ ((hmem x).1 hx), isUniUp_br_of_good hσ ((hmem x).1 hx)⟩
  have hj : ∀ p ∈ UA ×ˢ UB, ofPair p ∈ S := by
    intro p hp
    rw [hmem, hof p hp]
    rw [hmemT] at hp
    exact good_bd_of_isUniUp hσ hp.1 hp.2
  have hleft : ∀ x ∈ S, ofPair (toPair x) = x := by
    intro x hx
    apply Units.ext
    rw [hof _ (hi x hx), hfst x hx, hsnd x hx, bd_tl_br_eq_of_good hσ ((hmem x).1 hx)]
  have hright : ∀ p ∈ UA ×ˢ UB, toPair (ofPair p) = p := by
    intro p hp
    have hS' := hj p hp
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · rw [hfst _ hS', hof p hp, tl_bd_submatrix hσ]
    · rw [hsnd _ hS', hof p hp, br_bd_submatrix hσ]
  have hcard : S.card = UA.card * UB.card := by
    rw [← Finset.card_product]
    exact Finset.card_nbij' toPair ofPair hi hj hleft hright
  have hsum : ∑ x ∈ S, (ψ (_root_.GlobalTheory.GLm.supFrom 0 (x : _root_.GlobalTheory.GLq.Mt g (a + b))))⁻¹ *
      Φ (toPair x).1 (toPair x).2 = ∑ p ∈ UA ×ˢ UB,
        (ψ (_root_.GlobalTheory.GLm.supFrom 0 (p.1 : _root_.GlobalTheory.GLq.Mt g a)))⁻¹ *
          ((ψ (_root_.GlobalTheory.GLm.supFrom 0 (p.2 : _root_.GlobalTheory.GLq.Mt g b)))⁻¹ * Φ p.1 p.2) := by
    refine Finset.sum_nbij' toPair ofPair hi hj hleft hright fun x hx => ?_
    rw [hfst x hx, hsnd x hx]
    conv_lhs => rw [← bd_tl_br_eq_of_good hσ ((hmem x).1 hx), supFrom_zero_bd,
      AddChar.map_add_eq_mul, mul_inv]
    ring
  rw [hsum, hcard, Finset.sum_product]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_inv]
  ring
end _root_.GlobalTheory.GLm.OpenCell
end GlobalTheory.GLm.OpenCell
