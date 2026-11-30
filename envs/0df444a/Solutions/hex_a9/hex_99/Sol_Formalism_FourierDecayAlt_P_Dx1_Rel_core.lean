-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.Rel.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:29:56.319525+00:00
-- url     : https://prove2.me/submissions/05d7cbc8-d5c9-4d7b-b205-aaa90fd818fe

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
theorem _root_.solution (r : ℕ) (P : Fin (r + 1) → Fin (r + 1)) (hP : ∀ a, P (P a) = a) (t : Fin (r + 1) → ℂ)
    (ht : ∀ a, t a ≠ 0)
    (hblk : ∀ b : Fin r, ((P b.succ).val + 1 = (P b.castSucc).val ∧ t b.succ = t b.castSucc) ∨
      P b.castSucc < P b.succ)
    (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hAu : ∀ i j, j < i → A i j = 0) (hAd : ∀ i, A i i = 1)
    (hBu : ∀ i j, j < i → B i j = 0)
    (h : Bᴴ * Matrix.of (fun i a => if i = P a then t a else 0) * A =
      Matrix.of (fun i a => if i = P a then t a else 0)) :
    ∑ b : Fin r, A b.castSucc b.succ = -conj (∑ a : Fin r, B a.castSucc a.succ) := by
  set Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of (fun i a => if i = P a then t a else 0) with hZ
  have hAt : A.IsUpperTriangular := fun i j hij => hAu i j hij
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hAt]
    simp [hAd]
  have hU : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hAA' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hU
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hU
  haveI := Matrix.invertibleOfIsUnitDet A hU
  have hA'u : ∀ i j, j < i → A⁻¹ i j = 0 := fun i j hij =>
    Matrix.blockTriangular_inv_of_blockTriangular hAt hij
  have hA'd : ∀ i, A⁻¹ i i = 1 := by
    intro i
    have := congrFun (congrFun hA'A i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at this
    · rwa [hAd, mul_one] at this
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with hc | hc
      · rw [hA'u i c hc, zero_mul]
      · rw [hAu c i hc, mul_zero]
    · simp
  have hsup : ∀ b : Fin r, A⁻¹ b.castSucc b.succ = -A b.castSucc b.succ := by
    intro b
    have hne : b.castSucc ≠ b.succ := by simp [Fin.ext_iff]
    have := congrFun (congrFun hA'A b.castSucc) b.succ
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne, Finset.sum_eq_add b.castSucc b.succ hne] at this
    · rw [hA'd, hAd, one_mul, mul_one] at this
      linear_combination this
    · intro c _ hc
      have h1 : c.val ≠ b.val := fun e => hc.1 (Fin.ext (by simp [e]))
      have h2 : c.val ≠ b.val + 1 := fun e => hc.2 (Fin.ext (by simp [e]))
      rcases Nat.lt_or_gt_of_ne h1 with h3 | h3
      · rw [hA'u _ _ (by rw [Fin.lt_def]; simpa using h3), zero_mul]
      · rw [hAu _ _ (by rw [Fin.lt_def]; simp; omega), mul_zero]
    · simp
    · simp
  have hloc : Bᴴ * Z = Z * A⁻¹ := by
    calc Bᴴ * Z = Bᴴ * Z * (A * A⁻¹) := by rw [hAA', Matrix.mul_one]
      _ = (Bᴴ * Z * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Z * A⁻¹ := by rw [h]
  have E : ∀ a c, star (B (P c) a) * t c = t (P a) * A⁻¹ (P a) c := by
    intro a c
    have := congrFun (congrFun hloc a) c
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (P c), Finset.sum_eq_single (P a)] at this
    · simpa [Z, Matrix.conjTranspose_apply, hP] using this
    · intro j _ hj
      simp only [Z, Matrix.of_apply]
      rw [if_neg (fun e => hj (by rw [e, hP]))]; simp
    · simp
    · intro j _ hj
      simp [Z, hj]
    · simp
  have hA : ∀ b : Fin r, A b.castSucc b.succ =
      if (P b.succ).val + 1 = (P b.castSucc).val then -star (B (P b.succ) (P b.castSucc)) else 0 := by
    intro b
    have e := E (P b.castSucc) b.succ
    rw [hP, hsup] at e
    rcases hblk b with ⟨h1, h2⟩ | h1
    · rw [if_pos h1]
      rw [h2] at e
      have := mul_right_cancel₀ (ht b.castSucc) (by rw [e]; ring : star (B (P b.succ) (P b.castSucc)) * t b.castSucc = (-A b.castSucc b.succ) * t b.castSucc)
      rw [this]; ring
    · rw [if_neg (by rw [Fin.lt_def] at h1; omega)]
      rw [hBu _ _ h1, star_zero, zero_mul] at e
      have := (mul_eq_zero.mp e.symm).resolve_left (ht _)
      linear_combination -this
  have hB : ∀ a : Fin r, B a.castSucc a.succ =
      if (P a.succ).val + 1 = (P a.castSucc).val then B a.castSucc a.succ else 0 := by
    intro a
    split_ifs with h1
    · rfl
    · have e := E a.succ (P a.castSucc)
      rw [hP] at e
      rcases hblk a with ⟨h2, _⟩ | h2
      · exact absurd h2 h1
      · rw [hA'u _ _ h2, mul_zero] at e
        have := (mul_eq_zero.mp e).resolve_right (ht _)
        simpa using this
  set WB := (univ : Finset (Fin r)).filter (fun b => (P b.succ).val + 1 = (P b.castSucc).val) with hWB
  have s1 : ∑ b : Fin r, A b.castSucc b.succ = ∑ b ∈ WB, -star (B (P b.succ) (P b.castSucc)) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun b _ => hA b
  have s2 : ∑ a : Fin r, B a.castSucc a.succ = ∑ a ∈ WB, B a.castSucc a.succ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => hB a
  let φ : Fin r → Fin r := fun b => if hb : (P b.succ).val < r then ⟨(P b.succ).val, hb⟩ else b
  have hφlt : ∀ b ∈ WB, (P b.succ).val < r := by
    intro b hb
    rw [hWB, Finset.mem_filter] at hb
    have := (P b.castSucc).isLt; omega
  have hφc : ∀ b ∈ WB, (φ b).castSucc = P b.succ := by
    intro b hb; simp only [φ, dif_pos (hφlt b hb)]; ext; simp
  have hφs : ∀ b ∈ WB, (φ b).succ = P b.castSucc := by
    intro b hb
    have hb' := hb
    rw [hWB, Finset.mem_filter] at hb'
    simp only [φ, dif_pos (hφlt b hb)]; ext; simp [hb'.2]
  have hφmem : ∀ b ∈ WB, φ b ∈ WB := by
    intro b hb
    rw [hWB, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hφc b hb, hφs b hb, hP, hP]; simp
  have hφφ : ∀ b ∈ WB, φ (φ b) = b := by
    intro b hb
    have h1 : (P (φ b).succ).val < r := hφlt _ (hφmem b hb)
    have h2 := hφs b hb
    simp only [φ] at h1 h2 ⊢
    rw [dif_pos h1]
    ext
    simp [h2, hP]
  have s3 : ∑ b ∈ WB, star (B (P b.succ) (P b.castSucc)) = ∑ a ∈ WB, star (B a.castSucc a.succ) := by
    refine Finset.sum_nbij' φ φ hφmem hφmem hφφ hφφ ?_
    intro b hb
    rw [hφc b hb, hφs b hb]
  rw [s1, s2, Finset.sum_neg_distrib, s3, map_sum]
  rfl
end Formalism.FourierDecayAlt.P.Dx1.Rel
