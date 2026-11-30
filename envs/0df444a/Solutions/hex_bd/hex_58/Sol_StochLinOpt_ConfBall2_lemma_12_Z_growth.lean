-- Prove2me | solution 1 for StochLinOpt.ConfBall2.lemma_12_Z_growth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:33:44.851418+00:00
-- url     : https://prove2.me/submissions/6432d6d0-e52b-4d5a-8c35-05f5cd568cd2

import Mathlib
import Definitions.hex_61.hex_e4.Def_StochLinOpt_ConfBall2_IsBarycentricSpanner
import Definitions.hex_0a.hex_bb.Def_StochLinOpt_ConfBall2_errZ
import Definitions.hex_ba.hex_04.Def_StochLinOpt_ConfBall2_noise
import Definitions.hex_c5.hex_9c.Def_StochLinOpt_ConfBall2_width
import Definitions.hex_62.hex_39.Def_StochLinOpt_ConfBall2_beta
open MeasureTheory
open Matrix

namespace StochLinOpt.ConfBall2.L12
open StochLinOpt.ConfBall2

lemma span_range_b_top {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) :
    Submodule.span ℝ (Set.range b) = ⊤ := by
  rw [eq_top_iff, ← hfull]
  refine Submodule.span_le.mpr (fun y hy => ?_)
  obtain ⟨c, -, rfl⟩ := hb.2 y hy
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma quad_vecMulVec {n : ℕ} (u v : Fin n → ℝ) : v ⬝ᵥ (vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, sq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma posSemidef_vecMulVec {n : ℕ} (u : Fin n → ℝ) : (vecMulVec u u).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star u

lemma gram1_posDef {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) :
    (∑ i, vecMulVec (b i) (b i)).PosDef := by
  have hpsd : (∑ i, vecMulVec (b i) (b i)).PosSemidef :=
    Matrix.posSemidef_sum _ (fun i _ => posSemidef_vecMulVec (b i))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian (fun v hv => ?_)
  simp only [star_trivial]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  simp only [quad_vecMulVec]
  by_contra hle
  push Not at hle
  have h0 : ∀ i, b i ⬝ᵥ v = 0 := by
    intro i
    have hs : ∑ j, (b j ⬝ᵥ v) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j ⬝ᵥ v))).mp hs i
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hall : ∀ y ∈ Submodule.span ℝ (Set.range b), y ⬝ᵥ v = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h0 i
    | zero => simp
    | add y z _ _ hy hz => rw [add_dotProduct, hy, hz, add_zero]
    | smul c y _ hy => rw [smul_dotProduct, hy, smul_zero]
  rw [span_range_b_top hfull hb] at hall
  apply hv
  have := hall v Submodule.mem_top
  exact dotProduct_self_eq_zero.mp this

lemma gram_posDef {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) (t : ℕ) :
    (gram b x t).PosDef := by
  unfold gram
  exact (gram1_posDef hfull hb).add_posSemidef
    (Matrix.posSemidef_sum _ (fun τ _ => posSemidef_vecMulVec (x τ)))

lemma gram_succ {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    gram b x (t+1) = gram b x t + vecMulVec (x t) (x t) := by
  unfold gram
  rw [Finset.sum_Ico_succ_top ht, add_assoc]

lemma gram_one {n : ℕ} (b : Fin n → Fin n → ℝ) (x : ℕ → Fin n → ℝ) :
    gram b x 1 = ∑ i, vecMulVec (b i) (b i) := by
  simp [gram]

lemma quad_inv_nonneg {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) (t : ℕ)
    (y : Fin n → ℝ) : 0 ≤ y ⬝ᵥ ((gram b x t)⁻¹ *ᵥ y) := by
  simpa using (gram_posDef hfull hb x t).inv.posSemidef.dotProduct_mulVec_nonneg y

lemma width_sq {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) (t : ℕ) :
    width b x t ^ 2 = x t ⬝ᵥ ((gram b x t)⁻¹ *ᵥ x t) := by
  unfold width
  exact Real.sq_sqrt (quad_inv_nonneg hfull hb x t (x t))

lemma det_succ {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    (gram b x (t+1)).det = (gram b x t).det * (1 + width b x t ^ 2) := by
  rw [width_sq hfull hb, gram_succ b x ht, vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow]
  · congr 1
    rw [det_unique]
    simp [Matrix.mul_apply, replicateRow, replicateCol, mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  · exact (gram_posDef hfull hb x t).det_pos.ne'.isUnit

lemma sum_log_width {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) (x : ℕ → Fin n → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, Real.log (1 + width b x t ^ 2) =
      Real.log (gram b x (T+1)).det - Real.log (gram b x 1).det := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, det_succ hfull hb x (by omega : 1 ≤ k+1),
      Real.log_mul (gram_posDef hfull hb x _).det_pos.ne' (by positivity)]
    ring

lemma cs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (v y : Fin n → ℝ) :
    (v ⬝ᵥ y) ^ 2 ≤ (v ⬝ᵥ (A *ᵥ v)) * (y ⬝ᵥ (A⁻¹ *ᵥ y)) := by
  have hT : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq
  have hsym : ∀ a b : Fin n → ℝ, a ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (A *ᵥ a) := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have hpsd : ∀ w, 0 ≤ w ⬝ᵥ (A *ᵥ w) := fun w => by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg w
  set u := A⁻¹ *ᵥ y with hu
  have hyu : y = A *ᵥ u := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
  have e1 : v ⬝ᵥ y = v ⬝ᵥ (A *ᵥ u) := by rw [← hyu]
  have e2 : y ⬝ᵥ u = u ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_comm]; exact congrArg (fun z => u ⬝ᵥ z) hyu
  rw [e1, e2]
  have hq : ∀ s : ℝ, 0 ≤ (u ⬝ᵥ (A *ᵥ u)) * (s * s) + (-2 * (v ⬝ᵥ (A *ᵥ u))) * s +
      v ⬝ᵥ (A *ᵥ v) := by
    intro s
    have h := hpsd (v - s • u)
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h
    rw [hsym u v] at h
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

lemma beta_nonneg (n : ℕ) (δ : ℝ) (t : ℕ) : 0 ≤ beta n δ t :=
  le_trans (sq_nonneg _) (le_max_right _ _)

lemma beta_mono {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {s t : ℕ} (hs : 1 ≤ s)
    (hst : s ≤ t) : beta n δ s ≤ beta n δ t := by
  unfold beta
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  have h1 : 0 ≤ Real.log s := Real.log_nonneg hs'
  have h2 : Real.log s ≤ Real.log t := Real.log_le_log (by linarith) hst'
  have h1' : 0 ≤ Real.log t := le_trans h1 h2
  have h3 : 0 < Real.log ((s:ℝ)^2/δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ]; nlinarith
  have h4 : Real.log ((s:ℝ)^2/δ) ≤ Real.log ((t:ℝ)^2/δ) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hn : (0:ℝ) ≤ 128 * (n:ℝ) := by positivity
  apply max_le_max
  · exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hn) h4 h3.le (mul_nonneg hn h1')
  · have : 0 ≤ 8 / 3 * Real.log ((s:ℝ)^2/δ) := by positivity
    exact pow_le_pow_left₀ this (by linarith) 2

/-- `min u 1 ≤ log(1+u)/log 2` (concavity of `log`). -/
lemma min_le_log_div {u : ℝ} (hu : 0 ≤ u) : min u 1 * Real.log 2 ≤ Real.log (1 + u) := by
  rcases le_or_gt u 1 with h | h
  · rw [min_eq_left h]
    have hc := (strictConcaveOn_log_Ioi).concaveOn
    have := hc.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (0:ℝ) ≤ 1 - u by linarith) hu (by ring)
    simp only [Real.log_one, smul_eq_mul, mul_zero, zero_add] at this
    have e : (1 - u) * 1 + u * 2 = 1 + u := by ring
    rw [e] at this
    linarith
  · rw [min_eq_right h.le, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)


open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_symm_dot {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) (v w : Fin d → ℝ) :
    v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_vecMulVec_mulVec {d : ℕ} (x u : Fin d → ℝ) :
    vecMulVec x x *ᵥ u = (x ⬝ᵥ u) • x := by
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_posdef_transpose {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) : Vᵀ = V := by
  have := hV.isHermitian
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  exact this

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_inv_transpose {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) : (V⁻¹)ᵀ = V⁻¹ := by
  rw [transpose_nonsing_inv, e5_posdef_transpose hV]

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_det_unit {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) : IsUnit V.det :=
  isUnit_iff_ne_zero.mpr hV.det_pos.ne'

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_mulVec_inv {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : IsUnit V.det) (v : Fin d → ℝ) :
    V *ᵥ (V⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hV, one_mulVec]

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_inv_mulVec {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : IsUnit V.det) (v : Fin d → ℝ) :
    V⁻¹ *ᵥ (V *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hV, one_mulVec]

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_a_nonneg {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : Fin d → ℝ) :
    0 ≤ x ⬝ᵥ V⁻¹ *ᵥ x := by
  have := hV.inv.posSemidef.dotProduct_mulVec_nonneg x
  simpa using this

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_det_step {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x : Fin d → ℝ) :
    (V + vecMulVec x x).det = V.det * (1 + x ⬝ᵥ V⁻¹ *ᵥ x) := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow (e5_det_unit hV)]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

open MeasureTheory ProbabilityTheory Matrix NNReal in
lemma e5_quad_step {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (x S : Fin d → ℝ)
    (e : ℝ) :
    (S + e • x) ⬝ᵥ (V + vecMulVec x x)⁻¹ *ᵥ (S + e • x) =
      S ⬝ᵥ V⁻¹ *ᵥ S + (2 * e * (x ⬝ᵥ V⁻¹ *ᵥ S) + e ^ 2 * (x ⬝ᵥ V⁻¹ *ᵥ x)
        - (x ⬝ᵥ V⁻¹ *ᵥ S) ^ 2) / (1 + x ⬝ᵥ V⁻¹ *ᵥ x) := by
  set a := x ⬝ᵥ V⁻¹ *ᵥ x with ha_def
  set b := x ⬝ᵥ V⁻¹ *ᵥ S with hb_def
  have ha : 0 ≤ a := e5_a_nonneg hV x
  have h1a : (1 + a) ≠ 0 := by positivity
  have hdet : IsUnit V.det := e5_det_unit hV
  have hdet' : IsUnit (V + vecMulVec x x).det := by
    rw [e5_det_step hV]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hV.det_pos.ne' h1a)
  set u := V⁻¹ *ᵥ S with hu
  set w := V⁻¹ *ᵥ x with hw
  set cc := (e - b) / (1 + a) with hcc
  have hxu : x ⬝ᵥ u = b := rfl
  have hxw : x ⬝ᵥ w = a := rfl
  have hSw : S ⬝ᵥ w = b := by
    rw [hw, hb_def, e5_symm_dot (e5_inv_transpose hV)]
  have h1 : (V + vecMulVec x x) *ᵥ (u + cc • w) = S + e • x := by
    rw [add_mulVec, e5_vecMulVec_mulVec, mulVec_add, mulVec_smul, hu, hw, e5_mulVec_inv hdet,
      e5_mulVec_inv hdet, ← hu, ← hw, dotProduct_add, dotProduct_smul, hxu, hxw, smul_eq_mul,
      add_assoc, ← add_smul]
    congr 2
    rw [hcc]
    field_simp
    ring
  have key : (V + vecMulVec x x)⁻¹ *ᵥ (S + e • x) = u + cc • w := by
    rw [← h1, e5_inv_mulVec hdet']
  rw [key, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, hSw, hxu, hxw]
  simp only [smul_eq_mul]
  rw [hcc]
  field_simp
  ring



noncomputable def score {n : ℕ} (b : Fin n → Fin n → ℝ) (μ : Fin n → ℝ) (x : ℕ → Fin n → ℝ)
    (ℓ : ℕ → ℝ) (t : ℕ) : Fin n → ℝ :=
  (∑ τ ∈ Finset.Ico 1 t, ℓ τ • x τ) - gram b x t *ᵥ μ

section
variable {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b)
include hfull hb

lemma score_inv (μ : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ) (t : ℕ) :
    (gram b x t)⁻¹ *ᵥ score b μ x ℓ t = lsEst b x ℓ t - μ := by
  unfold score lsEst
  rw [mulVec_sub, e5_inv_mulVec (gram_posDef hfull hb x t).det_pos.ne'.isUnit]

lemma errZ_score (μ : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ) (t : ℕ) :
    errZ b x ℓ μ t = score b μ x ℓ t ⬝ᵥ ((gram b x t)⁻¹ *ᵥ score b μ x ℓ t) := by
  rw [score_inv hfull hb]
  unfold errZ
  rw [← score_inv hfull hb μ x ℓ t, e5_mulVec_inv (gram_posDef hfull hb x t).det_pos.ne'.isUnit,
    dotProduct_comm]

lemma score_succ (μ : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    score b μ x ℓ (t+1) = score b μ x ℓ t + (ℓ t - μ ⬝ᵥ x t) • x t := by
  unfold score
  rw [Finset.sum_Ico_succ_top ht, gram_succ b x ht, add_mulVec, e5_vecMulVec_mulVec,
    dotProduct_comm (x t) μ, sub_smul]
  abel

lemma z_step (μ : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    errZ b x ℓ μ (t+1) ≤ errZ b x ℓ μ t
      + 2 * (noise μ x ℓ t * (x t ⬝ᵥ (lsEst b x ℓ t - μ)) / (1 + width b x t ^ 2))
      + noise μ x ℓ t ^ 2 * width b x t ^ 2 / (1 + width b x t ^ 2) := by
  unfold noise
  rw [errZ_score hfull hb μ x ℓ (t+1), score_succ hfull hb μ x ℓ ht, gram_succ b x ht,
    e5_quad_step (gram_posDef hfull hb x t), errZ_score hfull hb μ x ℓ t, score_inv hfull hb,
    ← width_sq hfull hb]
  have hp : 0 < 1 + width b x t ^ 2 := by positivity
  have hn : 0 ≤ (x t ⬝ᵥ (lsEst b x ℓ t - μ)) ^ 2 / (1 + width b x t ^ 2) := by positivity
  have he : (2 * (ℓ t - μ ⬝ᵥ x t) * (x t ⬝ᵥ (lsEst b x ℓ t - μ))
       + (ℓ t - μ ⬝ᵥ x t) ^ 2 * width b x t ^ 2
       - (x t ⬝ᵥ (lsEst b x ℓ t - μ)) ^ 2) / (1 + width b x t ^ 2) =
       2 * ((ℓ t - μ ⬝ᵥ x t) * (x t ⬝ᵥ (lsEst b x ℓ t - μ)) / (1 + width b x t ^ 2))
       + (ℓ t - μ ⬝ᵥ x t) ^ 2 * width b x t ^ 2 / (1 + width b x t ^ 2)
       - (x t ⬝ᵥ (lsEst b x ℓ t - μ)) ^ 2 / (1 + width b x t ^ 2) := by ring
  rw [he]
  linarith

lemma z_one {μ : Fin n → ℝ} (hμ : ∀ y ∈ D, μ ⬝ᵥ y ∈ Set.Icc (-1 : ℝ) 1)
    (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ) : errZ b x ℓ μ 1 ≤ n := by
  have hls : lsEst b x ℓ 1 = 0 := by simp [lsEst]
  unfold errZ
  rw [hls, gram_one, zero_sub, Matrix.sum_mulVec, dotProduct_sum]
  simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, quad_vecMulVec]
  calc ∑ i, (b i ⬝ᵥ μ) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h := hμ (b i) (hb.1 i)
        rw [dotProduct_comm] at h
        obtain ⟨h1, h2⟩ := h
        nlinarith
    _ = n := by simp

end

end StochLinOpt.ConfBall2.L12

open StochLinOpt.ConfBall2 StochLinOpt.ConfBall2.L12

theorem solution {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) {μ : Fin n → ℝ}
    (hμ : ∀ y ∈ D, μ ⬝ᵥ y ∈ Set.Icc (-1 : ℝ) 1) (x : ℕ → Fin n → ℝ) (ℓ : ℕ → ℝ) (t : ℕ)
    (ht : 1 ≤ t) :
    errZ b x ℓ μ t ≤ n
      + 2 * (∑ τ ∈ Finset.Ico 1 t,
          noise μ x ℓ τ * (x τ ⬝ᵥ (lsEst b x ℓ τ - μ)) / (1 + width b x τ ^ 2))
      + (∑ τ ∈ Finset.Ico 1 t,
          noise μ x ℓ τ ^ 2 * width b x τ ^ 2 / (1 + width b x τ ^ 2)) := by
  induction t, ht using Nat.le_induction with
  | base => simpa using z_one hfull hb hμ x ℓ
  | succ t ht ih =>
    rw [Finset.sum_Ico_succ_top ht, Finset.sum_Ico_succ_top ht]
    have hs := z_step hfull hb μ x ℓ ht
    linarith
