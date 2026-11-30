-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagSlope.val_det_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:21:41.146774+00:00
-- url     : https://prove2.me/submissions/0639ede6-ad85-4f21-abb3-b252d260c1a8

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_e9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterion
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagSlope
open Matrix InnerProductSpace
namespace GlobalTheory.CompanionTheory.Ar.FlagSlope
theorem _root_.solution {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) K),
    (∀ (i : Fin m) (c : Fin m → K), (∀ j, v (c j) ≤ 1) →
      (∀ k < i, ∑ j, c j * B k j = 0) → v (∑ j, c j * B i j) ≤ 1) →
    v B.det ≤ 1 := by
  intro m
  induction m with
  | zero => intro B _; simp
  | succ m ih =>
    intro B hB
    obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => v (B 0 j))
      Finset.univ_nonempty
    by_cases ht : B 0 j0 = 0
    · have hz : ∀ j, B 0 j = 0 := fun j => by
        have := hj0 j (Finset.mem_univ _)
        simpa [ht] using this
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hz]; simp
    let a : Fin (m + 1) → K := fun j => if j = j0 then 0 else B 0 j / B 0 j0
    have hvt : v (B 0 j0) ≠ 0 := (Valuation.ne_zero_iff v).mpr ht
    have ha_le : ∀ j, v (a j) ≤ 1 := by
      intro j
      by_cases hj : j = j0
      · simp [a, hj]
      · simp only [a, hj, if_false, map_div₀]
        exact div_le_one_of_le₀ (hj0 j (Finset.mem_univ _)) zero_le'
    let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) K := fun i j => B i j - a j * B i j0
    have hB'0 : ∀ i, B' i j0 = B i j0 := fun i => by simp [B', a]
    have hdet : B.det = B'.det := by
      rw [← Matrix.det_transpose B, ← Matrix.det_transpose B']
      exact Matrix.det_eq_of_forall_row_eq_smul_add_const a j0 (by simp [a])
        (fun i j => by simp only [Matrix.transpose_apply]; rw [hB'0]; simp [B'])
    have hrow : ∀ l, B' 0 (j0.succAbove l) = 0 := by
      intro l
      have hne : j0.succAbove l ≠ j0 := Fin.succAbove_ne j0 l
      simp only [B', a, hne, if_false]
      field_simp
      ring
    have hrow' : ∀ j, j ≠ j0 → B' 0 j = 0 := by
      intro j hj
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hrow l
    let D : Matrix (Fin m) (Fin m) K := B'.submatrix Fin.succ j0.succAbove
    have hexp : B.det = (-1) ^ (j0 : ℕ) * B 0 j0 * D.det := by
      rw [hdet, Matrix.det_succ_row_zero, Finset.sum_eq_single j0]
      · rw [hB'0]
      · intro j _ hj
        rw [hrow' j hj]; simp
      · simp
    have hvt1 : v (B 0 j0) ≤ 1 := by
      have := hB 0 (Pi.single j0 1) (by
        intro j
        by_cases hj : j = j0
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]) (by intro k hk; exact absurd hk (Fin.not_lt_zero k))
      simpa [Pi.single_apply] using this
    have hD : v D.det ≤ 1 := by
      apply ih D
      intro i c hc hk
      let C : Fin (m + 1) → K :=
        Fin.insertNth (α := fun _ => K) j0 (-(∑ l, c l * a (j0.succAbove l))) c
      have hCsame : C j0 = -(∑ l, c l * a (j0.succAbove l)) := by simp [C]
      have hCabove : ∀ l, C (j0.succAbove l) = c l := fun l => by simp [C]
      have key : ∀ k', ∑ j, C j * B k' j = ∑ l, c l * B' k' (j0.succAbove l) := by
        intro k'
        rw [Fin.sum_univ_succAbove _ j0, hCsame]
        simp only [hCabove, B', mul_sub, Finset.sum_sub_distrib]
        rw [neg_mul, Finset.sum_mul]
        simp only [mul_assoc]
        ring
      have hC : ∀ j, v (C j) ≤ 1 := by
        intro j
        rcases Fin.eq_self_or_eq_succAbove j0 j with rfl | ⟨l, rfl⟩
        · rw [hCsame, Valuation.map_neg]
          refine Valuation.map_sum_le v (fun l _ => ?_)
          rw [map_mul]
          exact mul_le_one' (hc l) (ha_le _)
        · rw [hCabove]; exact hc l
      have := hB i.succ C hC (by
        intro k hk'
        rw [key]
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · simp [hrow]
        · exact hk k' (Fin.succ_lt_succ_iff.mp hk'))
      rw [key] at this
      exact this
    rw [hexp, map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    exact mul_le_one' hvt1 hD
end GlobalTheory.CompanionTheory.Ar.FlagSlope
