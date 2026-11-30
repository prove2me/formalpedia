-- Prove2me | solution 1 for StochLinOpt.ConfBall2.theorem_6_sum_sq_regret
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:09.702354+00:00
-- url     : https://prove2.me/submissions/5f0f4bcd-5da9-4eec-bf93-0b8ee9d35825

import Mathlib
import Definitions.hex_61.hex_e4.Def_StochLinOpt_ConfBall2_IsBarycentricSpanner
import Definitions.hex_a6.hex_72.Def_StochLinOpt_ConfBall2_IsConfBall2Run
import Definitions.hex_c5.hex_9c.Def_StochLinOpt_ConfBall2_width
import Theorems.hex_d4.hex_bf.Thm_StochLinOpt_ConfBall2_lemma_7_width_bound
import Theorems.hex_8d.hex_95.Thm_StochLinOpt_ConfBall2_lemma_11_det_le_pow
open MeasureTheory
open Matrix

namespace StochLinOpt.ConfBall2.Cmn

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

end StochLinOpt.ConfBall2.Cmn

namespace StochLinOpt.ConfBall2.T6
open StochLinOpt.ConfBall2

lemma num6 (n β L l1 l2 S : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ L) (hl2 : 0.69 < l2) (hl2' : l2 < 1)
    (hl1 : l1 ≤ L + 1/3) (hβ : 256 ≤ β) (hS : S * l2 ≤ n * l1) (hS0 : 0 ≤ S) :
    4 + 4 * β * S ≤ 8 * n * β * L := by
  have hP : 256 ≤ n * β := by nlinarith
  have hPL : n * β ≤ n * β * L := by nlinarith
  have h1 : β * (S * l2) ≤ β * (n * l1) := mul_le_mul_of_nonneg_left hS (by linarith)
  have h2 : n * β * l1 ≤ n * β * (L + 1/3) := mul_le_mul_of_nonneg_left hl1 (by nlinarith)
  have h3 : 0.69 * (n * β * L) ≤ l2 * (n * β * L) :=
    mul_le_mul_of_nonneg_right hl2.le (by nlinarith)
  have key : l2 * (4 + 4 * β * S) ≤ l2 * (8 * n * β * L) := by nlinarith
  exact le_of_mul_le_mul_left key (by linarith)

lemma num_two (n β : ℝ) (hn : 1 ≤ n) (hβ : 64 ≤ β) (l2 : ℝ) (hl2 : 0.69 < l2) :
    8 ≤ 8 * n * β * l2 := by
  have : 64 ≤ n * β := by nlinarith
  nlinarith

lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma log_succ_le (T : ℕ) (hT : 3 ≤ T) : Real.log ((T : ℝ) + 1) ≤ Real.log T + 1/3 := by
  have hT0 : (0 : ℝ) < T := by positivity
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have e : Real.log ((T : ℝ) + 1) = Real.log T + Real.log (1 + 1 / T) := by
    rw [← Real.log_mul hT0.ne' (by positivity)]
    congr 1; field_simp
  rw [e]
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / T by positivity)
  have h2 : 1 / (T : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hT0 (by norm_num)]; linarith
  linarith

/-- `β_T ≥ 128 n (ln T) (2 ln T)`. -/
lemma beta_ge {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    128 * (n : ℝ) * Real.log T * (2 * Real.log T) ≤ beta n δ T := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT1
  have h2 : 2 * Real.log T ≤ Real.log ((T : ℝ) ^ 2 / δ) := by
    rw [show 2 * Real.log T = Real.log ((T:ℝ)^2) by rw [Real.log_pow]; push_cast; ring]
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hδ0]
    have : (0:ℝ) ≤ (T:ℝ)^2 := by positivity
    nlinarith
  refine le_trans ?_ (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma inst_bound {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) {δ : ℝ} {μ xstar : Fin n → ℝ}
    (hxstar : xstar ∈ D ∧ ∀ y ∈ D, μ ⬝ᵥ xstar ≤ μ ⬝ᵥ y) {ℓ : ℕ → ℝ} {x : ℕ → Fin n → ℝ}
    (hrun : IsConfBall2Run D b δ ℓ x) (t : ℕ) (ht : 1 ≤ t) (hμt : μ ∈ confBall b x ℓ δ t) :
    μ ⬝ᵥ x t - μ ⬝ᵥ xstar ≤ 2 * Real.sqrt (beta n δ t * width b x t ^ 2) := by
  obtain ⟨hxD, ν₀, hν₀, hmin⟩ := hrun t ht
  have h1 := hmin xstar hxstar.1 μ hμt
  have ha := lemma_7_width_bound hfull hb x ℓ δ t ht hμt hxD
  have hc := lemma_7_width_bound hfull hb x ℓ δ t ht hν₀ hxD
  rw [← Cmn.width_sq hfull hb] at ha hc
  have e : μ ⬝ᵥ x t - ν₀ ⬝ᵥ x t = (μ - lsEst b x ℓ t) ⬝ᵥ x t - (ν₀ - lsEst b x ℓ t) ⬝ᵥ x t := by
    simp only [sub_dotProduct]; ring
  have := abs_le.mp ha
  have := abs_le.mp hc
  linarith

end StochLinOpt.ConfBall2.T6

open StochLinOpt.ConfBall2

theorem solution {n : ℕ} {D : Set (Fin n → ℝ)} (hD : IsCompact D)
    (hfull : Submodule.span ℝ D = ⊤) {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {μ : Fin n → ℝ}
    (hμ : ∀ y ∈ D, μ ⬝ᵥ y ∈ Set.Icc (-1 : ℝ) 1) {xstar : Fin n → ℝ}
    (hxstar : xstar ∈ D ∧ ∀ y ∈ D, μ ⬝ᵥ xstar ≤ μ ⬝ᵥ y) {ℓ : ℕ → ℝ} {x : ℕ → Fin n → ℝ}
    (hrun : IsConfBall2Run D b δ ℓ x) (T : ℕ) (hT : 2 ≤ T)
    (hμT : ∀ t, 2 ≤ t → t ≤ T → μ ∈ confBall b x ℓ δ t) :
    ∑ t ∈ Finset.Icc 1 T, (μ ⬝ᵥ x t - μ ⬝ᵥ xstar) ^ 2 ≤ 8 * n * beta n δ T * Real.log T := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    simp [dotProduct]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hx : ∀ τ, 1 ≤ τ → x τ ∈ D := fun τ hτ => (hrun τ hτ).1
  -- r_t ∈ [0,2]
  have hr : ∀ t, 1 ≤ t → 0 ≤ μ ⬝ᵥ x t - μ ⬝ᵥ xstar ∧ μ ⬝ᵥ x t - μ ⬝ᵥ xstar ≤ 2 := by
    intro t ht
    have h1 := hxstar.2 _ (hx t ht)
    have h2 := hμ _ (hx t ht)
    have h3 := hμ _ hxstar.1
    simp only [Set.mem_Icc] at h2 h3
    constructor <;> linarith
  have hr2 : ∀ t, 1 ≤ t → (μ ⬝ᵥ x t - μ ⬝ᵥ xstar) ^ 2 ≤ 4 := by
    intro t ht
    obtain ⟨a, c⟩ := hr t ht
    nlinarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  -- case T = 2
  rcases Nat.lt_or_ge T 3 with hT3 | hT3
  · have hT2 : T = 2 := by omega
    subst hT2
    have hsum : ∑ t ∈ Finset.Icc 1 2, (μ ⬝ᵥ x t - μ ⬝ᵥ xstar) ^ 2 ≤ 8 := by
      have := Finset.sum_le_sum (s := Finset.Icc 1 2) (fun t ht => hr2 t (Finset.mem_Icc.mp ht).1)
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at this
      norm_num at this
      linarith
    have hβ := T6.beta_ge (n := n) hδ0 hδ1 (T := 2) (by norm_num)
    have hβ' : 128 * (n:ℝ) * Real.log 2 * (2 * Real.log 2) ≤ beta n δ 2 := by
      have e : ((2:ℕ):ℝ) = 2 := by norm_num
      rw [e] at hβ; exact hβ
    have hβ64 : 64 ≤ beta n δ 2 := by
      have h0 : (0.69:ℝ) * 0.69 ≤ Real.log 2 * Real.log 2 :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      have e : 128 * (n:ℝ) * Real.log 2 * (2 * Real.log 2) =
          256 * (n * (Real.log 2 * Real.log 2)) := by ring
      have h3 : 1 * (0.69 * 0.69) ≤ (n:ℝ) * (Real.log 2 * Real.log 2) :=
        mul_le_mul hn1 h0 (by norm_num) (by linarith)
      linarith
    have := T6.num_two n (beta n δ 2) hn1 hβ64 (Real.log 2) (by linarith)
    push_cast
    linarith
  -- case T ≥ 3
  have hT1 : 1 ≤ T := by omega
  have hTr : (3 : ℝ) ≤ T := by exact_mod_cast hT3
  have hL1 : 1 ≤ Real.log T :=
    le_trans T6.log_three_gt_one.le (Real.log_le_log (by norm_num) hTr)
  have hβ256 : 256 ≤ beta n δ T := by
    have := T6.beta_ge (n := n) hδ0 hδ1 hT1
    have : 128 * 1 * 1 * (2 * 1) ≤ 128 * (n : ℝ) * Real.log T * (2 * Real.log T) := by
      have := mul_le_mul hn1 hL1 (by norm_num) (by linarith)
      nlinarith
    linarith
  set βT := beta n δ T with hβT
  set S := ∑ t ∈ Finset.Icc 1 T, min (width b x t ^ 2) 1 with hSdef
  -- per-term bound
  have hterm : ∀ t ∈ Finset.Icc 1 T, (μ ⬝ᵥ x t - μ ⬝ᵥ xstar) ^ 2 ≤
      4 * βT * min (width b x t ^ 2) 1 + (if t = 1 then 4 else 0) := by
    intro t ht
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have hw0 : 0 ≤ width b x t ^ 2 := sq_nonneg _
    have hmin0 : 0 ≤ 4 * βT * min (width b x t ^ 2) 1 := by
      have := le_min hw0 zero_le_one; positivity
    by_cases h1 : t = 1
    · subst h1
      simp only [if_true]
      have := hr2 1 le_rfl
      linarith
    · simp only [h1, if_false, add_zero]
      have ht2 : 2 ≤ t := by omega
      have hb1 := T6.inst_bound hfull hb hxstar hrun t ht1 (hμT t ht2 htT)
      obtain ⟨hr0, -⟩ := hr t ht1
      have hβt : beta n δ t ≤ βT := Cmn.beta_mono hδ0 hδ1 ht1 htT
      have hβt0 := Cmn.beta_nonneg n δ t
      have hsq : (μ ⬝ᵥ x t - μ ⬝ᵥ xstar) ^ 2 ≤ 4 * (beta n δ t * width b x t ^ 2) := by
        have hs0 := Real.sqrt_nonneg (beta n δ t * width b x t ^ 2)
        have : (μ ⬝ᵥ x t - μ ⬝ᵥ xstar) ^ 2 ≤ (2 * Real.sqrt (beta n δ t * width b x t ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hr0 hb1 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at this
        linarith
      rcases le_total (width b x t ^ 2) 1 with hw | hw
      · rw [min_eq_left hw]
        have : beta n δ t * width b x t ^ 2 ≤ βT * width b x t ^ 2 :=
          mul_le_mul_of_nonneg_right hβt hw0
        linarith
      · rw [min_eq_right hw]
        have := hr2 t ht1
        linarith
  have hsum1 : ∑ t ∈ Finset.Icc 1 T, (μ ⬝ᵥ x t - μ ⬝ᵥ xstar) ^ 2 ≤ 4 * βT * S + 4 := by
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp [hT1, hSdef]
  -- log-det bound on S
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun t _ => le_min (sq_nonneg _) zero_le_one)
  have hSlog : S * Real.log 2 ≤ n * Real.log ((T : ℝ) + 1) := by
    have h1 : S * Real.log 2 ≤ ∑ t ∈ Finset.Icc 1 T, Real.log (1 + width b x t ^ 2) := by
      rw [hSdef, Finset.sum_mul]
      exact Finset.sum_le_sum (fun t _ => Cmn.min_le_log_div (sq_nonneg _))
    rw [Cmn.sum_log_width hfull hb x T] at h1
    have h11 := lemma_11_det_le_pow hfull hb hx (T + 1) (by omega)
    have hd1 := (Cmn.gram_posDef hfull hb x 1).det_pos
    have h2 : Real.log (gram b x (T + 1)).det ≤
        Real.log ((((T + 1 : ℕ) : ℝ)) ^ n * (gram b x 1).det) :=
      Real.log_le_log (Cmn.gram_posDef hfull hb x _).det_pos h11
    rw [Real.log_mul (by positivity) hd1.ne', Real.log_pow] at h2
    push_cast at h2
    linarith
  have hfin := T6.num6 n βT (Real.log T) (Real.log ((T : ℝ) + 1)) (Real.log 2) S hn1 hL1
    (by linarith) (by linarith) (T6.log_succ_le T hT3) hβ256 hSlog hS0
  linarith
