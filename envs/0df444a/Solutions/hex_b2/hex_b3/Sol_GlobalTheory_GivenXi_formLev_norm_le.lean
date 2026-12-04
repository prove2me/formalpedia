-- Prove2me | solution 1 for GlobalTheory.GivenXi.formLev_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:11:13.364237+00:00
-- url     : https://prove2.me/submissions/70ad656e-8b1e-460c-9015-9513646e263e

import Mathlib
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_9f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaFinsetSumSmulOfXiExists
import Definitions.hex_aa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelFormCutoffTendstoBelow
import Theorems.hex_25.hex_3f.Thm_Formalism_FourierDecayAlt_P_BXiAsm_any_of
import Theorems.hex_e4.hex_29.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_mono
import Theorems.hex_e9.hex_93.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_mono_c
import Theorems.hex_a7.hex_d1.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_nonneg
import Theorems.hex_1b.hex_d0.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_sum
import Theorems.hex_b2.hex_00.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_thr_AB
import Theorems.hex_72.hex_b6.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_actOp_eq
import Theorems.hex_62.hex_cc.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_hS
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GivenXi
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2 Formalism.FourierDecayAlt.P.JCx4
open scoped ComplexConjugate
namespace GlobalTheory.GivenXi
theorem _root_.solution (hΞ : B.XiExists) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P0 : M.Par)
    (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1)) (w : List C.Letter) (A : ℝ)
    (hA : P5.Auser P0 w.length + 1 ≤ A) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (u v : Wd.Ix (Fin w.length) → B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)) (cu cv : ℝ),
      (∀ b, CCle (A - 1) (5 + (2 * (P0.r - (j : ℕ)) + P0.k + 1) * w.length) (u b) cu) →
      (∀ a, CCle (A - 1 - 2 * (w.length : ℝ)) 5 (v a) cv) →
      ‖D.formLev T s j w u v‖ ≤ Cf * cu * cv := by
  have hR := ma_hS P0 T s j w
  set A'' : ℝ := A - 1 - 2 * (w.length : ℝ) with hA''
  have hop : ∀ a b, ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)) (c : ℝ),
      CCle (A'' + ((2 * w.length : ℕ) : ℝ)) (5 + (2 * (P0.r - j) + P0.k + 1) * w.length) F c →
      CCle A'' 5 (D.RRlev T s j w a b F) (K * c) := fun a b => (hR a b).1 A'' 5
  choose K hK0 hK using hop
  set KK : ℝ := ∑ a, ∑ b, K a b with hKK
  have hKK0 : 0 ≤ KK := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hK0 a b
  have hKab : ∀ a, ∑ b, K a b ≤ KK := fun a =>
    Finset.single_le_sum (f := fun a => ∑ b, K a b) (fun a _ => Finset.sum_nonneg fun b _ => hK0 a b)
      (Finset.mem_univ a)
  have hAB : AB P0.k (P0.r - j) ≤ A'' := pd_thr_AB P0 j w.length A hA
  obtain ⟨_, _, _, hB1, _, _, _⟩ := (BXiAsm.any_of hΞ) P0.k (P0.r - j) Wp Wq (T.bs j) A'' hAB
  obtain ⟨Cβ, hCβ⟩ := hB1
  have hA2 : A'' + ((2 * w.length : ℕ) : ℝ) = A - 1 := by rw [hA'']; push_cast; ring
  set card : ℝ := (Fintype.card (Wd.Ix (Fin w.length)) : ℝ)
  have hcard : 0 ≤ card := Nat.cast_nonneg _
  refine ⟨card * (|Cβ| * KK), mul_nonneg hcard (mul_nonneg (abs_nonneg _) hKK0), ?_⟩
  intro u v cu cv hcu hcv
  have hcu0 : 0 ≤ cu := pd_ccle_nonneg (hcu (Classical.arbitrary _))
  have hcv0 : 0 ≤ cv := pd_ccle_nonneg (hcv (Classical.arbitrary _))
  have hu' : ∀ b, CCle (A'' + ((2 * w.length : ℕ) : ℝ)) (5 + (2 * (P0.r - j) + P0.k + 1) * w.length) (u b) cu :=
    fun b => pd_ccle_mono (le_of_eq hA2) le_rfl (hcu b)
  have hRu : ∀ a, CCle A'' 5 (D.actOp (D.RRlev T s j w) u a) (KK * cu) := by
    intro a
    rw [ma_actOp_eq]
    refine pd_ccle_mono_c (pd_ccle_sum Finset.univ (fun b => D.RRlev T s j w a b (u b)) (fun b => K a b * cu)
      fun b _ => hK a b (u b) cu (hu' b)) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hKab a) hcu0
  unfold D.formLev
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a, ‖B.beta (T.bs j) (D.actOp (D.RRlev T s j w) u a) (v a)‖ ≤ |Cβ| * (KK * cu) * cv := by
    intro a
    have h := (hCβ _ _ _ _ ⟨_, hRu a⟩ ⟨_, hcv a⟩ (pd_ccle_mono le_rfl (by norm_num) (hRu a))
      (pd_ccle_mono le_rfl (by norm_num) (hcv a))).2.2
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hKK0 hcu0)) hcv0
  refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply le_of_eq
  ring
end GlobalTheory.GivenXi
