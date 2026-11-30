-- Prove2me | solution 1 for StochLinOpt.ConfBall2.lemma_11_det_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:33:40.608733+00:00
-- url     : https://prove2.me/submissions/cb61c355-c610-478f-9dda-830a00b388d6

import Mathlib
import Definitions.hex_61.hex_e4.Def_StochLinOpt_ConfBall2_IsBarycentricSpanner
import Definitions.hex_6e.hex_57.Def_StochLinOpt_ConfBall2_gram
import Definitions.hex_c5.hex_9c.Def_StochLinOpt_ConfBall2_width
import Definitions.hex_62.hex_39.Def_StochLinOpt_ConfBall2_beta
open Matrix

namespace StochLinOpt.ConfBall2.L11C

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


noncomputable def Bm {n : ℕ} (b : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => b i j

lemma gram1_eq {n : ℕ} (b : Fin n → Fin n → ℝ) :
    ∑ i, vecMulVec (b i) (b i) = Bm b * (Bm b)ᵀ := by
  ext j k
  simp [Bm, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

lemma vmv_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    vecMulVec (B *ᵥ c) (B *ᵥ c) = B * vecMulVec c c * Bᵀ := by
  ext j k
  simp only [vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

noncomputable def dm {n : ℕ} (c : ℕ → Fin n → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + ∑ τ ∈ Finset.Ico 1 t, vecMulVec (c τ) (c τ)

lemma dm_posDef {n : ℕ} (c : ℕ → Fin n → ℝ) (t : ℕ) : (dm c t).PosDef := by
  unfold dm
  refine Matrix.PosDef.one.add_posSemidef ?_
  exact Matrix.posSemidef_sum _ (fun τ _ => posSemidef_vecMulVec (c τ))

lemma dm_trace_le {n : ℕ} (c : ℕ → Fin n → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hc : ∀ τ ∈ Finset.Ico 1 t, ∀ i, |c τ i| ≤ 1) :
    (dm c t).trace ≤ n * (t : ℝ) := by
  unfold dm
  rw [trace_add, trace_one, trace_sum]
  simp only [trace_vecMulVec, Fintype.card_fin]
  have h1 : ∀ τ ∈ Finset.Ico 1 t, c τ ⬝ᵥ c τ ≤ n := by
    intro τ hτ
    unfold dotProduct
    calc ∑ i, c τ i * c τ i ≤ ∑ _i : Fin n, (1:ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have := hc τ hτ i
          rw [abs_le] at this
          nlinarith
      _ = n := by simp
  have h2 := Finset.sum_le_sum h1
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
  have : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub ht]; simp
  rw [this] at h2
  nlinarith

lemma dm_det_le {n : ℕ} (c : ℕ → Fin n → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hc : ∀ τ ∈ Finset.Ico 1 t, ∀ i, |c τ i| ≤ 1) :
    (dm c t).det ≤ (t : ℝ) ^ n := by
  have hA := dm_posDef c t
  have htr := dm_trace_le c t ht hc
  have htr' : (dm c t).trace = ∑ i, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.trace_eq_sum_eigenvalues
  have hdet : (dm c t).det = ∏ i, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  have hpos : ∀ i, 0 < hA.isHermitian.eigenvalues i := fun i => hA.eigenvalues_pos i
  have hc0 : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht
  have hdpos : 0 < (dm c t).det := hA.det_pos
  have hlog : Real.log (dm c t).det ≤ n * Real.log t := by
    rw [hdet, Real.log_prod (fun i _ => (hpos i).ne')]
    have hle : ∀ i, Real.log (hA.isHermitian.eigenvalues i) ≤
        Real.log (t:ℝ) + hA.isHermitian.eigenvalues i / (t:ℝ) - 1 := by
      intro i
      have h := Real.log_le_sub_one_of_pos (div_pos (hpos i) hc0)
      rw [Real.log_div (hpos i).ne' hc0.ne'] at h
      linarith
    calc ∑ i, Real.log (hA.isHermitian.eigenvalues i)
        ≤ ∑ i, (Real.log (t:ℝ) + hA.isHermitian.eigenvalues i / (t:ℝ) - 1) :=
          Finset.sum_le_sum (fun i _ => hle i)
      _ = n * Real.log (t:ℝ) + (∑ i, hA.isHermitian.eigenvalues i) / (t:ℝ) - n := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_div]
          simp
      _ ≤ n * Real.log (t:ℝ) := by
          rw [← htr']
          have : (dm c t).trace / (t:ℝ) ≤ n := by
            rw [div_le_iff₀ hc0]; exact htr
          linarith
  have := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hdpos, ← Real.log_pow, Real.exp_log (by positivity)] at this
  exact this

lemma det_le_pow {n : ℕ} {D : Set (Fin n → ℝ)}
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) {x : ℕ → Fin n → ℝ}
    (hx : ∀ τ, 1 ≤ τ → x τ ∈ D) (t : ℕ) (ht : 1 ≤ t) :
    (gram b x t).det ≤ (t : ℝ) ^ n * (gram b x 1).det := by
  classical
  have hex : ∀ τ, ∃ c : Fin n → ℝ, 1 ≤ τ →
      ((∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) ∧ x τ = ∑ i, c i • b i) := by
    intro τ
    by_cases h : 1 ≤ τ
    · obtain ⟨c, hc1, hc2⟩ := hb.2 _ (hx τ h)
      exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hex
  have hxc : ∀ τ, 1 ≤ τ → x τ = Bm b *ᵥ c τ := by
    intro τ hτ
    rw [(hc τ hτ).2]
    ext j
    simp [Bm, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hgram : ∀ s, gram b x s = Bm b * dm c s * (Bm b)ᵀ := by
    intro s
    unfold gram dm
    rw [gram1_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_sum,
      Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun τ hτ => ?_)
    rw [hxc τ (Finset.mem_Ico.mp hτ).1, vmv_mulVec]
  have hdm1 : dm c 1 = 1 := by simp [dm]
  rw [hgram t, hgram 1, hdm1, det_mul, det_mul, det_mul, det_mul, det_one, mul_one]
  have hsq : 0 ≤ (Bm b).det * (Bm b)ᵀ.det := by
    rw [det_transpose]; exact mul_self_nonneg _
  have hle := dm_det_le c t ht (fun τ hτ i => by
    have := ((hc τ (Finset.mem_Ico.mp hτ).1).1 i)
    exact abs_le.mpr ⟨this.1, this.2⟩)
  nlinarith [mul_le_mul_of_nonneg_left hle hsq]

end StochLinOpt.ConfBall2.L11C

open StochLinOpt.ConfBall2

theorem solution {n : ℕ} {D : Set (Fin n → ℝ)} (hfull : Submodule.span ℝ D = ⊤)
    {b : Fin n → Fin n → ℝ} (hb : IsBarycentricSpanner D b) {x : ℕ → Fin n → ℝ}
    (hx : ∀ τ, 1 ≤ τ → x τ ∈ D) (t : ℕ) (ht : 1 ≤ t) :
    (gram b x t).det ≤ (t : ℝ) ^ n * (gram b x 1).det :=
  StochLinOpt.ConfBall2.L11C.det_le_pow hb hx t ht
