-- Prove2me | solution 1 for DynPricingCov.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:24:57.01646+00:00
-- url     : https://prove2.me/submissions/a583987c-d5f2-4800-821d-bc6964c32bf4

import Mathlib
import Definitions.hex_e4.hex_b5.Def_SelfNormalizedProcess
import Definitions.hex_96.hex_87.Def_DynPricingCov_Model
import Definitions.hex_4c.hex_56.Def_DynPricingCov_UCBPricing
import Theorems.hex_fa.hex_14.Thm_BanditAlgorithm_self_normalized_martingale_bound
import Theorems.hex_90.hex_0f.Thm_BanditAlgorithm_elliptical_potential_lemma
import Theorems.hex_66.hex_a4.Thm_DynPricingCov_lemma_3
import Theorems.hex_05.hex_a9.Thm_DynPricingCov_lemma_4
import Theorems.hex_6f.hex_11.Thm_DynPricingCov_eq_26

open MeasureTheory ProbabilityTheory Matrix DynPricingCov

section Helpers

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma abs_dotProduct_le_sqrt_mul_sqrt {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u v
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dotProduct_self_nonneg u)]
  exact Real.sqrt_le_sqrt hcs

private lemma mem_Theta_convex {d : ℕ} {θbar : ℝ} {θ₁ θ₂ : Fin (d + d) → ℝ}
    (h1 : θ₁ ∈ Theta d θbar) (h2 : θ₂ ∈ Theta d θbar) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) • θ₁ + α • θ₂ ∈ Theta d θbar := by
  show Real.sqrt (((1 - α) • θ₁ + α • θ₂) ⬝ᵥ ((1 - α) • θ₁ + α • θ₂)) ≤ θbar
  have h1' : Real.sqrt (θ₁ ⬝ᵥ θ₁) ≤ θbar := h1
  have h2' : Real.sqrt (θ₂ ⬝ᵥ θ₂) ≤ θbar := h2
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hdot :
      ((1 - α) • θ₁ + α • θ₂) ⬝ᵥ ((1 - α) • θ₁ + α • θ₂) =
        (1 - α) ^ 2 * (θ₁ ⬝ᵥ θ₁) + 2 * (1 - α) * α * (θ₁ ⬝ᵥ θ₂) + α ^ 2 * (θ₂ ⬝ᵥ θ₂) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm θ₂ θ₁]
    ring
  have hcs : θ₁ ⬝ᵥ θ₂ ≤ Real.sqrt (θ₁ ⬝ᵥ θ₁) * Real.sqrt (θ₂ ⬝ᵥ θ₂) :=
    (le_abs_self _).trans (abs_dotProduct_le_sqrt_mul_sqrt θ₁ θ₂)
  have hsq :
      ((1 - α) • θ₁ + α • θ₂) ⬝ᵥ ((1 - α) • θ₁ + α • θ₂) ≤
        ((1 - α) * Real.sqrt (θ₁ ⬝ᵥ θ₁) + α * Real.sqrt (θ₂ ⬝ᵥ θ₂)) ^ 2 := by
    rw [hdot]
    have hsq1 : Real.sqrt (θ₁ ⬝ᵥ θ₁) ^ 2 = θ₁ ⬝ᵥ θ₁ := Real.sq_sqrt (dotProduct_self_nonneg θ₁)
    have hsq2 : Real.sqrt (θ₂ ⬝ᵥ θ₂) ^ 2 = θ₂ ⬝ᵥ θ₂ := Real.sq_sqrt (dotProduct_self_nonneg θ₂)
    have hmul : 2 * (1 - α) * α * (θ₁ ⬝ᵥ θ₂) ≤
        2 * (1 - α) * α * (Real.sqrt (θ₁ ⬝ᵥ θ₁) * Real.sqrt (θ₂ ⬝ᵥ θ₂)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    nlinarith
  calc Real.sqrt (((1 - α) • θ₁ + α • θ₂) ⬝ᵥ ((1 - α) • θ₁ + α • θ₂))
      ≤ Real.sqrt (((1 - α) * Real.sqrt (θ₁ ⬝ᵥ θ₁) + α * Real.sqrt (θ₂ ⬝ᵥ θ₂)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = (1 - α) * Real.sqrt (θ₁ ⬝ᵥ θ₁) + α * Real.sqrt (θ₂ ⬝ᵥ θ₂) :=
        Real.sqrt_sq (by positivity)
    _ ≤ (1 - α) * θbar + α * θbar := by nlinarith
    _ = θbar := by ring

private lemma z_dotProduct_eq {d : ℕ} (x : Fin d → ℝ) (p : ℝ) (θ : Fin (d + d) → ℝ) :
    z x p ⬝ᵥ θ = x ⬝ᵥ alphaOf θ + (x ⬝ᵥ betaOf θ) * p := by
  simp only [z, alphaOf, betaOf, dotProduct]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_right]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private lemma seg_mem_Zset {d : ℕ} {X : Set (Fin d → ℝ)} {θbar plo phi : ℝ}
    {xt : Fin d → ℝ} (hxt : xt ∈ X) {pt : ℝ} (hpt : pt ∈ Set.Icc plo phi)
    {θ₁ θ₂ : Fin (d + d) → ℝ} (h1 : θ₁ ∈ Theta d θbar) (h2 : θ₂ ∈ Theta d θbar)
    {u : ℝ} (hu : u ∈ Set.Icc (min (z xt pt ⬝ᵥ θ₁) (z xt pt ⬝ᵥ θ₂))
      (max (z xt pt ⬝ᵥ θ₁) (z xt pt ⬝ᵥ θ₂))) :
    u ∈ Zset X θbar plo phi := by
  set a := z xt pt ⬝ᵥ θ₁
  set b := z xt pt ⬝ᵥ θ₂
  by_cases hab : a = b
  · have hua : u = a := le_antisymm (by simpa [hab] using hu.2) (by simpa [hab] using hu.1)
    refine ⟨xt, hxt, θ₁, h1, pt, hpt, ?_⟩
    rw [hua, ← z_dotProduct_eq]
  · set α : ℝ := (u - a) / (b - a)
    have hα0 : 0 ≤ α := by
      rcases le_or_gt a b with hle | hgt
      · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hle hab)
        have hu1 : a ≤ u := by simpa [min_eq_left hle] using hu.1
        exact div_nonneg (sub_nonneg.mpr hu1) hpos.le
      · have hneg : b - a < 0 := sub_neg.mpr hgt
        have hu2 : u ≤ a := by simpa [max_eq_left hgt.le] using hu.2
        exact div_nonneg_of_nonpos (sub_nonpos.mpr hu2) hneg.le
    have hα1 : α ≤ 1 := by
      rcases le_or_gt a b with hle | hgt
      · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hle hab)
        have hu2 : u ≤ b := by simpa [max_eq_right hle] using hu.2
        rw [div_le_one hpos]
        linarith
      · have hneg : b - a < 0 := sub_neg.mpr hgt
        have hu1 : b ≤ u := by simpa [min_eq_right hgt.le] using hu.1
        rw [div_le_iff_of_neg hneg]
        linarith
    have hθ : (1 - α) • θ₁ + α • θ₂ ∈ Theta d θbar := mem_Theta_convex h1 h2 hα0 hα1
    refine ⟨xt, hxt, (1 - α) • θ₁ + α • θ₂, hθ, pt, hpt, ?_⟩
    rw [← z_dotProduct_eq]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    change u = (1 - α) * a + α * b
    dsimp only [α]
    field_simp [hba]
    ring

private lemma glo_sq_le_diff_mul {d : ℕ} {X : Set (Fin d → ℝ)} {θbar plo phi glo ghi : ℝ}
    {g : ℝ → ℝ} (h2 : Assumption2 X θbar plo phi glo ghi g)
    {xt : Fin d → ℝ} (hxt : xt ∈ X) {pt : ℝ} (hpt : pt ∈ Set.Icc plo phi)
    {θ₁ θ₂ : Fin (d + d) → ℝ} (h1 : θ₁ ∈ Theta d θbar) (h2θ : θ₂ ∈ Theta d θbar) :
    glo * (z xt pt ⬝ᵥ θ₂ - z xt pt ⬝ᵥ θ₁) ^ 2 ≤
      (g (z xt pt ⬝ᵥ θ₂) - g (z xt pt ⬝ᵥ θ₁)) * (z xt pt ⬝ᵥ θ₂ - z xt pt ⬝ᵥ θ₁) := by
  set a := z xt pt ⬝ᵥ θ₁
  set b := z xt pt ⬝ᵥ θ₂
  let f : ℝ → ℝ := fun s => g s - glo * s
  have hf_diff : Differentiable ℝ f := h2.differentiable.sub (differentiable_id.const_mul glo)
  have hf_mono : MonotoneOn f (Set.Icc (min a b) (max a b)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn
    intro u hu
    have huZ : u ∈ Zset X θbar plo phi := seg_mem_Zset hxt hpt h1 h2θ (interior_subset hu)
    have hderiv : deriv f u = deriv g u - glo := by
      have hd1 : HasDerivAt g (deriv g u) u := (h2.differentiable u).hasDerivAt
      have hd2 : HasDerivAt (fun s => glo * s) glo u := by
        simpa using (hasDerivAt_id u).const_mul glo
      exact (hd1.sub hd2).deriv
    rw [hderiv]
    linarith [(h2.deriv_mem u huZ).1]
  rcases le_or_gt a b with hle | hgt
  · have hfa : f a ≤ f b := hf_mono ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hle
    have hgap : glo * (b - a) ≤ g b - g a := by dsimp [f] at hfa; linarith
    have hba : 0 ≤ b - a := sub_nonneg.mpr hle
    nlinarith
  · have hfb : f b ≤ f a := hf_mono ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩ hgt.le
    have hgap : glo * (a - b) ≤ g a - g b := by dsimp [f] at hfb; linarith
    have hab : 0 ≤ a - b := sub_nonneg.mpr hgt.le
    nlinarith

private lemma g_diff_le_ghi {d : ℕ} {X : Set (Fin d → ℝ)} {θbar plo phi glo ghi : ℝ}
    {g : ℝ → ℝ} (h2 : Assumption2 X θbar plo phi glo ghi g)
    {xt : Fin d → ℝ} (hxt : xt ∈ X) {pt : ℝ} (hpt : pt ∈ Set.Icc plo phi)
    {θ₁ θ₂ : Fin (d + d) → ℝ} (h1 : θ₁ ∈ Theta d θbar) (h2θ : θ₂ ∈ Theta d θbar) :
    g (z xt pt ⬝ᵥ θ₂) - g (z xt pt ⬝ᵥ θ₁) ≤ ghi * |z xt pt ⬝ᵥ (θ₂ - θ₁)| := by
  set a := z xt pt ⬝ᵥ θ₁
  set b := z xt pt ⬝ᵥ θ₂
  have hsub : z xt pt ⬝ᵥ (θ₂ - θ₁) = b - a := by simp [a, b, dotProduct_sub]
  rw [hsub]
  have haZ : a ∈ Zset X θbar plo phi := by
    refine ⟨xt, hxt, θ₁, h1, pt, hpt, ?_⟩; rw [← z_dotProduct_eq]
  have hghi_pos : 0 < ghi :=
    lt_of_lt_of_le h2.glo_pos ((h2.deriv_mem a haZ).1.trans (h2.deriv_mem a haZ).2)
  rcases le_or_gt a b with hle | hgt
  · let f : ℝ → ℝ := fun s => ghi * s - g s
    have hf_diff : Differentiable ℝ f := (differentiable_id.const_mul ghi).sub h2.differentiable
    have hf_mono : MonotoneOn f (Set.Icc (min a b) (max a b)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf_diff.continuous.continuousOn
        hf_diff.differentiableOn
      intro u hu
      have huZ : u ∈ Zset X θbar plo phi := seg_mem_Zset hxt hpt h1 h2θ (interior_subset hu)
      have hderiv : deriv f u = ghi - deriv g u := by
        have hd1 : HasDerivAt (fun s => ghi * s) ghi u := by
          simpa using (hasDerivAt_id u).const_mul ghi
        have hd2 : HasDerivAt g (deriv g u) u := (h2.differentiable u).hasDerivAt
        exact (hd1.sub hd2).deriv
      rw [hderiv]
      linarith [(h2.deriv_mem u huZ).2]
    have hfa : f a ≤ f b := hf_mono ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hle
    have hgap : g b - g a ≤ ghi * (b - a) := by dsimp [f] at hfa; linarith
    have habs : b - a ≤ |b - a| := le_abs_self _
    nlinarith
  · have hgb : g b < g a := h2.strictMono hgt
    have hrhs : 0 ≤ ghi * |b - a| := mul_nonneg hghi_pos.le (abs_nonneg _)
    linarith

private lemma posSemidef_sum_vecMulVec {n : ℕ} (v : ℕ → Fin n → ℝ) (t : ℕ) :
    (∑ s ∈ Finset.range t, vecMulVec (v (s + 1)) (v (s + 1))).PosSemidef := by
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine ih.add ?_
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (v (k + 1))

private lemma designM_posDef {Ω : Type} {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → Fin d → ℝ) (p : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    (designM lam x p t ω).PosDef := by
  unfold designM BanditAlgorithm.regularizedDesignMatrix
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef (posSemidef_sum_vecMulVec (fun s => zProc x p s ω) t)

private lemma quad_nonneg_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ M *ᵥ v := by
  simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg v

private lemma sq_mNorm_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (v : Fin n → ℝ) : mNorm M v ^ 2 = v ⬝ᵥ M *ᵥ v :=
  Real.sq_sqrt (quad_nonneg_of_posDef hM v)

private lemma mulVec_symm_dot {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (u v : Fin n → ℝ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  have hsym : Mᵀ = M := by
    have := hM.eq
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  calc u ⬝ᵥ M *ᵥ v = (u ᵥ* M) ⬝ᵥ v := dotProduct_mulVec u M v
    _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [mulVec_transpose]
    _ = (M *ᵥ u) ⬝ᵥ v := by rw [hsym]
    _ = v ⬝ᵥ M *ᵥ u := dotProduct_comm _ _

private lemma posDef_cauchy_schwarz {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (u v : Fin n → ℝ) :
    |u ⬝ᵥ M *ᵥ v| ≤ mNorm M u * mNorm M v := by
  set a := mNorm M u
  set b := mNorm M v
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = u ⬝ᵥ M *ᵥ u := sq_mNorm_of_posDef hM u
  have hb2 : b ^ 2 = v ⬝ᵥ M *ᵥ v := sq_mNorm_of_posDef hM v
  have hsym : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v := mulVec_symm_dot hM.isHermitian v u
  have hq : ∀ s : ℝ, 0 ≤ (u + s • v) ⬝ᵥ M *ᵥ (u + s • v) := fun s =>
    quad_nonneg_of_posDef hM (u + s • v)
  have hexp : ∀ s : ℝ, (u + s • v) ⬝ᵥ M *ᵥ (u + s • v) =
      a ^ 2 + 2 * s * (u ⬝ᵥ M *ᵥ v) + s ^ 2 * b ^ 2 := by
    intro s
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym, ← ha2, ← hb2]
    ring
  by_cases hb0 : b = 0
  · have hv0 : v = 0 := by
      by_contra hne
      have hpos : 0 < v ⬝ᵥ M *ᵥ v := by simpa [star_trivial] using hM.dotProduct_mulVec_pos hne
      rw [← hb2, hb0] at hpos
      norm_num at hpos
    simp [hv0, b, hb0]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have h1 := hq (-(u ⬝ᵥ M *ᵥ v) / b ^ 2)
    rw [hexp] at h1
    have hsq : (u ⬝ᵥ M *ᵥ v) ^ 2 ≤ a ^ 2 * b ^ 2 := by
      have hb2pos : 0 < b ^ 2 := sq_pos_of_pos hbpos
      have hmul := mul_nonneg h1 hb2pos.le
      have halg : (a ^ 2 + 2 * (-(u ⬝ᵥ M *ᵥ v) / b ^ 2) * (u ⬝ᵥ M *ᵥ v) +
          (-(u ⬝ᵥ M *ᵥ v) / b ^ 2) ^ 2 * b ^ 2) * b ^ 2 =
          a ^ 2 * b ^ 2 - (u ⬝ᵥ M *ᵥ v) ^ 2 := by
        field_simp [hb2pos.ne']
        ring
      linarith
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg ha hb)]
    exact Real.sqrt_le_sqrt (by nlinarith)

private lemma mNorm_add_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (u v : Fin n → ℝ) :
    mNorm M (u + v) ≤ mNorm M u + mNorm M v := by
  have hsym : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v := mulVec_symm_dot hM.isHermitian v u
  have hcs : u ⬝ᵥ M *ᵥ v ≤ mNorm M u * mNorm M v :=
    (le_abs_self _).trans (posDef_cauchy_schwarz hM u v)
  have hsq : (u + v) ⬝ᵥ M *ᵥ (u + v) ≤ (mNorm M u + mNorm M v) ^ 2 := by
    have hu : mNorm M u ^ 2 = u ⬝ᵥ M *ᵥ u := sq_mNorm_of_posDef hM u
    have hv : mNorm M v ^ 2 = v ⬝ᵥ M *ᵥ v := sq_mNorm_of_posDef hM v
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hsym]
    nlinarith
  calc mNorm M (u + v)
      = Real.sqrt ((u + v) ⬝ᵥ M *ᵥ (u + v)) := rfl
    _ ≤ Real.sqrt ((mNorm M u + mNorm M v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = mNorm M u + mNorm M v := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma mNorm_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (v : Fin n → ℝ) :
    mNorm M (c • v) = |c| * mNorm M v := by
  unfold mNorm
  have h : (c • v) ⬝ᵥ M *ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ M *ᵥ v) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma mNorm_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    mNorm M (-v) = mNorm M v := by
  unfold mNorm
  simp [mulVec_neg, neg_dotProduct, dotProduct_neg]

private lemma abs_dotProduct_le_mNorm_inv_mul_mNorm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (w Δ : Fin n → ℝ) :
    |w ⬝ᵥ Δ| ≤ mNorm M⁻¹ w * mNorm M Δ := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit
  have h1 : (M⁻¹ *ᵥ w) ⬝ᵥ M *ᵥ Δ = w ⬝ᵥ Δ := by
    rw [mulVec_symm_dot hM.isHermitian, mulVec_mulVec, hMM, one_mulVec, dotProduct_comm]
  have h2 : mNorm M (M⁻¹ *ᵥ w) = mNorm M⁻¹ w := by
    unfold mNorm
    congr 1
    rw [mulVec_mulVec, hMM, one_mulVec, dotProduct_comm]
  rw [← h1, ← h2]
  exact posDef_cauchy_schwarz hM (M⁻¹ *ᵥ w) Δ

private lemma quad_inv_designM_one_le {Ω : Type} {d : ℕ}
    (x : ℕ → Fin d → ℝ) (p : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (v : Fin (d + d) → ℝ) :
    v ⬝ᵥ (designM 1 x p t ω)⁻¹ *ᵥ v ≤ v ⬝ᵥ v := by
  set M := designM 1 x p t ω
  have hM : M.PosDef := designM_posDef zero_lt_one x p t ω
  set y := M⁻¹ *ᵥ v
  have hMy : M *ᵥ y = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit, one_mulVec]
  have hS : (∑ s ∈ Finset.range t,
      vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)).PosSemidef :=
    posSemidef_sum_vecMulVec (fun s => zProc x p s ω) t
  have hyMy : y ⬝ᵥ y ≤ y ⬝ᵥ M *ᵥ y := by
    have hM_eq : M = (1 : ℝ) • (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ) +
        ∑ s ∈ Finset.range t, vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω) := rfl
    rw [hM_eq, add_mulVec, one_smul, one_mulVec, dotProduct_add]
    have hSy : 0 ≤ y ⬝ᵥ (∑ s ∈ Finset.range t,
        vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ y := by
      simpa [star_trivial] using hS.dotProduct_mulVec_nonneg y
    linarith
  have hvy : y ⬝ᵥ M *ᵥ y = v ⬝ᵥ y := by rw [hMy, dotProduct_comm]
  rw [hvy] at hyMy
  have hdiff : 0 ≤ (v - y) ⬝ᵥ (v - y) := dotProduct_self_nonneg _
  have hexp : (v - y) ⬝ᵥ (v - y) = v ⬝ᵥ v - 2 * (v ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm y v]
    ring
  rw [hexp] at hdiff
  linarith

/-- Sharpened first-order QMLE bound (`λ = 1`): `‖θ̂_t - θ*‖_{M_t} ≤ θ̄ + (σ̄/g̲) ‖S_t‖_{M_t⁻¹}`. -/
private lemma qmle_mNorm_bound_one {Ω : Type} {d T : ℕ}
    {X : Set (Fin d → ℝ)} {x : ℕ → Fin d → ℝ} (hx : ∀ s ∈ Finset.Icc 1 T, x s ∈ X)
    {θbar plo phi Dbar glo ghi σbar : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar) (h2 : Assumption2 X θbar plo phi glo ghi g)
    (hσ : 0 < σbar)
    {ε : ℕ → Ω → ℝ} {p : ℕ → Ω → ℝ}
    (hp : ∀ s ∈ Finset.Icc 1 T, ∀ ω, p s ω ∈ Set.Icc plo phi)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (ω : Ω)
    {θh : Fin (d + d) → ℝ} (hθh : IsQMLE g glo 1 θbar θstar x ε p t ω θh) :
    mNorm (designM 1 x p t ω) (θh - θstar) ≤
      θbar +
        σbar / glo * mNorm (designM 1 x p t ω)⁻¹
          (BanditAlgorithm.selfNormalizedSum (d + d)
            (fun s ω' => σbar⁻¹ * xi g θstar x ε p θstar s ω')
            (fun s ω' => if s ∈ Finset.Icc 1 T then zProc x p s ω' else 0) t ω) := by
  set M := designM 1 x p t ω
  have hM : M.PosDef := designM_posDef zero_lt_one x p t ω
  set v : Fin (d + d) → ℝ := θstar - θh
  set Δ : Fin (d + d) → ℝ := θh - θstar
  let φ : ℝ → ℝ := fun α => qmleObjective g glo 1 θstar x ε p t (θh + α • v) ω
  have hφ_deriv : HasDerivAt φ
      (-(glo * (θh ⬝ᵥ v)) +
        ∑ t' ∈ Finset.Icc 1 t,
          (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ v)) 0 := by
    have hquad : HasDerivAt
        (fun α : ℝ => -((1 : ℝ) * glo * ((θh + α • v) ⬝ᵥ (θh + α • v))) / 2)
        (-(glo * (θh ⬝ᵥ v))) 0 := by
      have heq : (fun α : ℝ => -((1 : ℝ) * glo * ((θh + α • v) ⬝ᵥ (θh + α • v))) / 2) =
          fun α : ℝ => -(glo * (θh ⬝ᵥ θh)) / 2 +
            (-(glo * (θh ⬝ᵥ v))) * α + (-(glo * (v ⬝ᵥ v)) / 2) * α ^ 2 := by
        ext α
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm v θh]
        ring
      rw [heq]
      have hd1 := hasDerivAt_const (0 : ℝ) (-(glo * (θh ⬝ᵥ θh)) / 2)
      have hd2 := (hasDerivAt_id (0 : ℝ)).const_mul (-(glo * (θh ⬝ᵥ v)))
      have hd3 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-(glo * (v ⬝ᵥ v)) / 2)
      simpa using (hd1.fun_add hd2).fun_add hd3
    have hsum : HasDerivAt
        (fun α : ℝ => ∑ t' ∈ Finset.Icc 1 t,
          qlik g (demand g θstar x ε p t' ω) (zProc x p t' ω) (θh + α • v))
        (∑ t' ∈ Finset.Icc 1 t,
          (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ v)) 0 := by
      refine HasDerivAt.fun_sum fun t' _ => ?_
      set D := demand g θstar x ε p t' ω
      set zt := zProc x p t' ω
      let u : ℝ → ℝ := fun α => zt ⬝ᵥ θh + α * (zt ⬝ᵥ v)
      have hu_eq : ∀ α : ℝ, zt ⬝ᵥ (θh + α • v) = u α := by
        intro α; simp only [u, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hqlik_eq : (fun α : ℝ => qlik g D zt (θh + α • v)) =
          fun α : ℝ => D * u α - ∫ s in (0 : ℝ)..(u α), g s := by
        ext α; simp [qlik, hu_eq α]
      rw [hqlik_eq]
      have hdu : HasDerivAt u (zt ⬝ᵥ v) 0 := by
        simpa [u] using (hasDerivAt_const (0 : ℝ) (zt ⬝ᵥ θh)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (zt ⬝ᵥ v))
      have hcont : Continuous g := h2.differentiable.continuous
      have hint : HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, g s) (g (u 0)) (u 0) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 (u 0))
          (hcont.stronglyMeasurableAtFilter _ _)
          hcont.continuousAt
      have hcomp : HasDerivAt (fun α : ℝ => ∫ s in (0 : ℝ)..(u α), g s) (g (u 0) * (zt ⬝ᵥ v)) 0 :=
        hint.comp (0 : ℝ) hdu
      have hsub := (hdu.const_mul D).fun_sub hcomp
      have hu0 : u 0 = zt ⬝ᵥ θh := by simp [u]
      rw [hu0] at hsub
      have hcoef : D * (zt ⬝ᵥ v) - g (zt ⬝ᵥ θh) * (zt ⬝ᵥ v) =
          (D - g (zt ⬝ᵥ θh)) * (zt ⬝ᵥ v) := by ring
      rwa [hcoef] at hsub
    exact hquad.fun_add hsum
  have hderiv_nonpos : -(glo * (θh ⬝ᵥ v)) +
      ∑ t' ∈ Finset.Icc 1 t,
        (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ v) ≤ 0 := by
    have htend := hφ_deriv.tendsto_slope_zero_right
    have hev : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), α⁻¹ • (φ (0 + α) - φ 0) ≤ 0 := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with α hα
      rw [zero_add]
      have hmem : θh + α • v ∈ Theta d θbar := by
        have heq : θh + α • v = (1 - α) • θh + α • θstar := by ext i; simp [v]; ring
        rw [heq]
        exact mem_Theta_convex hθh.1 h1.θstar_mem hα.1.le hα.2
      have hle : φ α ≤ φ 0 := by simpa [φ] using hθh.2 (θh + α • v) hmem
      simp only [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα.1.le) (sub_nonpos.mpr hle)
    exact le_of_tendsto htend hev
  have hvΔ : v = -Δ := by ext i; simp [v, Δ]
  have hfo :
      glo * (Δ ⬝ᵥ Δ) +
        ∑ t' ∈ Finset.Icc 1 t,
          (g (zProc x p t' ω ⬝ᵥ θh) - g (zProc x p t' ω ⬝ᵥ θstar)) * (zProc x p t' ω ⬝ᵥ Δ) ≤
      (-glo • θstar +
        ∑ t' ∈ Finset.Icc 1 t, xi g θstar x ε p θstar t' ω • zProc x p t' ω) ⬝ᵥ Δ := by
    have hneg : glo * (θh ⬝ᵥ Δ) -
        ∑ t' ∈ Finset.Icc 1 t,
          (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ Δ) ≤ 0 := by
      have h1' : θh ⬝ᵥ v = -(θh ⬝ᵥ Δ) := by rw [hvΔ, dotProduct_neg]
      have h2' : ∀ t', zProc x p t' ω ⬝ᵥ v = -(zProc x p t' ω ⬝ᵥ Δ) := fun t' => by
        rw [hvΔ, dotProduct_neg]
      simp only [h1', h2', mul_neg, Finset.sum_neg_distrib] at hderiv_nonpos
      linarith
    have hθ_split : θh ⬝ᵥ Δ = θstar ⬝ᵥ Δ + Δ ⬝ᵥ Δ := by
      have : θh = θstar + Δ := by ext i; simp [Δ]
      rw [this, add_dotProduct]
    have hsum_split :
        ∑ t' ∈ Finset.Icc 1 t,
          (demand g θstar x ε p t' ω - g (zProc x p t' ω ⬝ᵥ θh)) * (zProc x p t' ω ⬝ᵥ Δ) =
        (∑ t' ∈ Finset.Icc 1 t, xi g θstar x ε p θstar t' ω • zProc x p t' ω) ⬝ᵥ Δ -
        ∑ t' ∈ Finset.Icc 1 t,
          (g (zProc x p t' ω ⬝ᵥ θh) - g (zProc x p t' ω ⬝ᵥ θstar)) * (zProc x p t' ω ⬝ᵥ Δ) := by
      rw [sum_dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t' _ => ?_
      simp only [xi, smul_dotProduct, smul_eq_mul]
      ring
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hθ_split, hsum_split] at hneg
    linarith
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have hsum_lb : glo * ∑ t' ∈ Finset.Icc 1 t, (zProc x p t' ω ⬝ᵥ Δ) ^ 2 ≤
      ∑ t' ∈ Finset.Icc 1 t,
        (g (zProc x p t' ω ⬝ᵥ θh) - g (zProc x p t' ω ⬝ᵥ θstar)) * (zProc x p t' ω ⬝ᵥ Δ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t' ht' => ?_
    have ht'T : t' ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht').1, (Finset.mem_Icc.mp ht').2.trans htT⟩
    have hsub : zProc x p t' ω ⬝ᵥ Δ = zProc x p t' ω ⬝ᵥ θh - zProc x p t' ω ⬝ᵥ θstar := by
      simp [Δ, dotProduct_sub]
    rw [hsub]
    exact glo_sq_le_diff_mul h2 (hx t' ht'T) (hp t' ht'T ω) h1.θstar_mem hθh.1
  have hrange : Finset.Icc 1 t = (Finset.range t).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hkt⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨s, hs, rfl⟩; omega
  have hquad_eq : Δ ⬝ᵥ M *ᵥ Δ = Δ ⬝ᵥ Δ +
      ∑ t' ∈ Finset.Icc 1 t, (zProc x p t' ω ⬝ᵥ Δ) ^ 2 := by
    change Δ ⬝ᵥ ((1 : ℝ) • (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ) +
      ∑ s ∈ Finset.range t, vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ Δ = _
    rw [add_mulVec, one_smul, one_mulVec, dotProduct_add]
    congr 1
    have hsmv : (∑ s ∈ Finset.range t,
        vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ Δ =
        ∑ s ∈ Finset.range t,
          (vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ Δ := by
      ext i
      simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsmv, dotProduct_sum, hrange, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hv : (vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω)) *ᵥ Δ =
        (zProc x p (s + 1) ω ⬝ᵥ Δ) • zProc x p (s + 1) ω := by
      ext i
      simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hv, dotProduct_smul, smul_eq_mul, sq, dotProduct_comm Δ (zProc x p (s + 1) ω)]
  set S := BanditAlgorithm.selfNormalizedSum (d + d)
    (fun s ω' => σbar⁻¹ * xi g θstar x ε p θstar s ω')
    (fun s ω' => if s ∈ Finset.Icc 1 T then zProc x p s ω' else 0) t ω
  have hscore_eq : ∑ t' ∈ Finset.Icc 1 t, xi g θstar x ε p θstar t' ω • zProc x p t' ω =
      σbar • S := by
    rw [hrange, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simp only [S, BanditAlgorithm.selfNormalizedSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsT : s + 1 ∈ Finset.Icc 1 T := by
      simp only [Finset.mem_range] at hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [if_pos hsT, smul_smul]
    rw [mul_inv_cancel_left₀ hσ.ne']
  set w : Fin (d + d) → ℝ := -glo • θstar + σbar • S
  have hmain : glo * mNorm M Δ ^ 2 ≤ mNorm M⁻¹ w * mNorm M Δ := by
    rw [sq_mNorm_of_posDef hM Δ, hquad_eq]
    have hw_le : w ⬝ᵥ Δ ≤ mNorm M⁻¹ w * mNorm M Δ :=
      (le_abs_self _).trans (abs_dotProduct_le_mNorm_inv_mul_mNorm hM w Δ)
    rw [hscore_eq] at hfo
    linarith
  have hdiv : glo * mNorm M Δ ≤ mNorm M⁻¹ w := by
    by_cases h0 : mNorm M Δ = 0
    · rw [h0, mul_zero]; exact Real.sqrt_nonneg _
    · have hpos : 0 < mNorm M Δ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      nlinarith
  have hM_inv : M⁻¹.PosDef := hM.inv
  have htri : mNorm M⁻¹ w ≤ glo * mNorm M⁻¹ θstar + σbar * mNorm M⁻¹ S := by
    calc mNorm M⁻¹ w
        ≤ mNorm M⁻¹ (-glo • θstar) + mNorm M⁻¹ (σbar • S) := mNorm_add_le hM_inv _ _
      _ = |-glo| * mNorm M⁻¹ θstar + |σbar| * mNorm M⁻¹ S := by
          rw [mNorm_smul M⁻¹, mNorm_smul M⁻¹]
      _ = glo * mNorm M⁻¹ θstar + σbar * mNorm M⁻¹ S := by
          rw [abs_neg, abs_of_pos h2.glo_pos, abs_of_pos hσ]
  have hθ_inv : mNorm M⁻¹ θstar ≤ θbar := by
    calc mNorm M⁻¹ θstar
        = Real.sqrt (θstar ⬝ᵥ M⁻¹ *ᵥ θstar) := rfl
      _ ≤ Real.sqrt (θstar ⬝ᵥ θstar) := Real.sqrt_le_sqrt (quad_inv_designM_one_le x p t ω θstar)
      _ ≤ θbar := h1.θstar_mem
  have hglo_le : glo * mNorm M Δ ≤ glo * θbar + σbar * mNorm M⁻¹ S := by
    have h1'' : glo * mNorm M⁻¹ θstar ≤ glo * θbar :=
      mul_le_mul_of_nonneg_left hθ_inv h2.glo_pos.le
    linarith
  have hglo_pos : 0 < glo := h2.glo_pos
  rw [div_mul_eq_mul_div]
  have := (le_div_iff₀ hglo_pos).mpr (by linarith : mNorm M Δ * glo ≤ θbar * glo + σbar * mNorm M⁻¹ S)
  simpa [add_div, mul_div_cancel_right₀ _ hglo_pos.ne'] using this

/-- Single-period regret bound when `‖θ̂ - θ*‖_M ≤ c * γ̄` with `c ≤ 1`. -/
private lemma single_period_regret_tight {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {X : Set (Fin d → ℝ)} {xt : Fin d → ℝ} (hxt : xt ∈ X)
    {θbar plo phi Dbar glo ghi σbar : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar) (h2 : Assumption2 X θbar plo phi glo ghi g)
    (hplo : 0 ≤ plo) (hσ : 0 < σbar)
    {θh : Fin (d + d) → ℝ} (hθh : θh ∈ Theta d θbar)
    {M : Matrix (Fin (d + d)) (Fin (d + d)) ℝ} (hM : M.PosDef)
    {θt : Fin (d + d) → ℝ} (hθt : θt ∈ confSet d θbar θh M (gammaBar d T θbar σbar glo))
    (hθt_max : ∀ θ ∈ confSet d θbar θh M (gammaBar d T θbar σbar glo),
      rstar g plo phi (xt ⬝ᵥ alphaOf θ) (xt ⬝ᵥ betaOf θ) ≤
        rstar g plo phi (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt))
    {pt : ℝ} (hpt : pt ∈ Set.Icc plo phi)
    (hpt_max : ∀ q ∈ Set.Icc plo phi,
      r g q (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) ≤ r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt))
    {c : ℝ} (hc : c ≤ 1)
    (hclose : mNorm M (θh - θstar) ≤ c * gammaBar d T θbar σbar glo) :
    rstar g plo phi (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) -
        r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) ≤
      (1 + c) * ghi * phi * gammaBar d T θbar σbar glo * mNorm M⁻¹ (z xt pt) := by
  have hγ_nn : 0 ≤ gammaBar d T θbar σbar glo := by
    unfold gammaBar
    have := h1.θbar_pos
    have := h2.glo_pos
    positivity
  have hgood : θstar ∈ confSet d θbar θh M (gammaBar d T θbar σbar glo) := by
    refine ⟨h1.θstar_mem, ?_⟩
    have heq : θstar - θh = -(θh - θstar) := by ext i; simp
    rw [heq, mNorm_neg]
    exact hclose.trans (by nlinarith)
  have hopt := (DynPricingCov.eq_26 hd hT hxt h1 h2 hplo hσ hθh hM hθt hθt_max hpt hpt_max hgood).1
  have hrstar_eq : rstar g plo phi (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) =
      r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) := by
    unfold rstar
    apply le_antisymm
    · apply csSup_le ⟨_, Set.mem_image_of_mem _ hpt⟩
      rintro _ ⟨q, hq, rfl⟩; exact hpt_max q hq
    · apply le_csSup
      · refine ⟨r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt), ?_⟩
        rintro _ ⟨q, hq, rfl⟩; exact hpt_max q hq
      · exact Set.mem_image_of_mem _ hpt
  have hstep1 : rstar g plo phi (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) -
      r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) ≤
      pt * (g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar)) := by
    have hsub : r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) -
        r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) =
        pt * (g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar)) := by
      simp only [r, z_dotProduct_eq]; ring
    linarith
  have hpt_nn : 0 ≤ pt := hplo.trans hpt.1
  have hphi_nn : 0 ≤ phi := hpt_nn.trans hpt.2
  have hghi_nn : 0 ≤ ghi := by
    have haZ : z xt pt ⬝ᵥ θstar ∈ Zset X θbar plo phi := by
      refine ⟨xt, hxt, θstar, h1.θstar_mem, pt, hpt, ?_⟩; rw [← z_dotProduct_eq]
    exact (h2.glo_pos.le.trans (h2.deriv_mem _ haZ).1).trans (h2.deriv_mem _ haZ).2
  have hlip := g_diff_le_ghi h2 hxt hpt h1.θstar_mem hθt.1
  have hstep2 : pt * (g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar)) ≤
      ghi * phi * |z xt pt ⬝ᵥ (θt - θstar)| := by
    have h1' := mul_le_mul_of_nonneg_left hlip hpt_nn
    have h2' := mul_le_mul_of_nonneg_right hpt.2
      (mul_nonneg hghi_nn (abs_nonneg (z xt pt ⬝ᵥ (θt - θstar))))
    linarith
  have hcs := abs_dotProduct_le_mNorm_inv_mul_mNorm hM (z xt pt) (θt - θstar)
  have htri : mNorm M (θt - θstar) ≤ (1 + c) * gammaBar d T θbar σbar glo := by
    have hsplit : θt - θstar = (θt - θh) + (θh - θstar) := by ext i; simp
    rw [hsplit]
    calc mNorm M ((θt - θh) + (θh - θstar))
        ≤ mNorm M (θt - θh) + mNorm M (θh - θstar) := mNorm_add_le hM _ _
      _ ≤ gammaBar d T θbar σbar glo + c * gammaBar d T θbar σbar glo := add_le_add hθt.2 hclose
      _ = (1 + c) * gammaBar d T θbar σbar glo := by ring
  have hstep3 : ghi * phi * |z xt pt ⬝ᵥ (θt - θstar)| ≤
      (1 + c) * ghi * phi * gammaBar d T θbar σbar glo * mNorm M⁻¹ (z xt pt) := by
    have h3a : |z xt pt ⬝ᵥ (θt - θstar)| ≤
        mNorm M⁻¹ (z xt pt) * ((1 + c) * gammaBar d T θbar σbar glo) :=
      hcs.trans (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))
    have h3b := mul_le_mul_of_nonneg_left h3a (mul_nonneg hghi_nn hphi_nn)
    linarith
  linarith

/-- Unconditional worst-case single-period regret bound: `Reg_t ≤ 4 ḡ p̄ θ̄`, valid even if `g < 0`. -/
private lemma single_period_regret_worst {d : ℕ}
    {X : Set (Fin d → ℝ)} {xt : Fin d → ℝ} (hxt : xt ∈ X)
    {θbar plo phi Dbar glo ghi : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar) (h2 : Assumption2 X θbar plo phi glo ghi g)
    (hplo : 0 ≤ plo)
    {θt : Fin (d + d) → ℝ} (hθt : θt ∈ Theta d θbar)
    {pt : ℝ} (hpt : pt ∈ Set.Icc plo phi)
    (hpt_max : ∀ q ∈ Set.Icc plo phi,
      r g q (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) ≤ r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt)) :
    rstar g plo phi (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) -
        r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) ≤
      4 * ghi * phi * θbar := by
  have hne : (Set.Icc plo phi).Nonempty := ⟨pt, hpt⟩
  have hcont : ContinuousOn (fun q => r g q (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar))
      (Set.Icc plo phi) := by
    have hg : Continuous g := h2.differentiable.continuous
    exact (continuous_id.mul (hg.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  obtain ⟨pstar, hpstar, hpstar_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hrstar_eq : rstar g plo phi (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) =
      r g pstar (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) := by
    unfold rstar
    apply le_antisymm
    · apply csSup_le ⟨_, Set.mem_image_of_mem _ hpstar⟩
      rintro _ ⟨q, hq, rfl⟩; exact hpstar_max hq
    · apply le_csSup
      · refine ⟨r g pstar (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar), ?_⟩
        rintro _ ⟨q, hq, rfl⟩; exact hpstar_max hq
      · exact Set.mem_image_of_mem _ hpstar
  rw [hrstar_eq]
  have hopt_t : r g pstar (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) ≤
      r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) := hpt_max pstar hpstar
  have hghi_nn : 0 ≤ ghi := by
    have haZ : z xt pt ⬝ᵥ θstar ∈ Zset X θbar plo phi := by
      refine ⟨xt, hxt, θstar, h1.θstar_mem, pt, hpt, ?_⟩; rw [← z_dotProduct_eq]
    exact (h2.glo_pos.le.trans (h2.deriv_mem _ haZ).1).trans (h2.deriv_mem _ haZ).2
  have hnorm_diff : Real.sqrt ((θt - θstar) ⬝ᵥ (θt - θstar)) ≤ 2 * θbar := by
    have hcs : -(θt ⬝ᵥ θstar) ≤ Real.sqrt (θt ⬝ᵥ θt) * Real.sqrt (θstar ⬝ᵥ θstar) :=
      (neg_le_abs _).trans (abs_dotProduct_le_sqrt_mul_sqrt θt θstar)
    have hdot : (θt - θstar) ⬝ᵥ (θt - θstar) =
        θt ⬝ᵥ θt - 2 * (θt ⬝ᵥ θstar) + θstar ⬝ᵥ θstar := by
      simp only [sub_dotProduct, dotProduct_sub]; rw [dotProduct_comm θstar θt]; ring
    have hsq1 : Real.sqrt (θt ⬝ᵥ θt) ^ 2 = θt ⬝ᵥ θt := Real.sq_sqrt (dotProduct_self_nonneg θt)
    have hsq2 : Real.sqrt (θstar ⬝ᵥ θstar) ^ 2 = θstar ⬝ᵥ θstar :=
      Real.sq_sqrt (dotProduct_self_nonneg θstar)
    have hsq : (θt - θstar) ⬝ᵥ (θt - θstar) ≤
        (Real.sqrt (θt ⬝ᵥ θt) + Real.sqrt (θstar ⬝ᵥ θstar)) ^ 2 := by
      rw [hdot]; nlinarith
    calc Real.sqrt ((θt - θstar) ⬝ᵥ (θt - θstar))
        ≤ Real.sqrt ((Real.sqrt (θt ⬝ᵥ θt) + Real.sqrt (θstar ⬝ᵥ θstar)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (θt ⬝ᵥ θt) + Real.sqrt (θstar ⬝ᵥ θstar) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ θbar + θbar := add_le_add hθt h1.θstar_mem
      _ = 2 * θbar := by ring
  have hterm : ∀ q ∈ Set.Icc plo phi,
      |z xt q ⬝ᵥ (θt - θstar)| ≤ 2 * θbar := fun q hq => by
    calc |z xt q ⬝ᵥ (θt - θstar)|
        ≤ Real.sqrt (z xt q ⬝ᵥ z xt q) * Real.sqrt ((θt - θstar) ⬝ᵥ (θt - θstar)) :=
          abs_dotProduct_le_sqrt_mul_sqrt _ _
      _ ≤ 1 * (2 * θbar) :=
          mul_le_mul (h1.z_norm_le xt hxt q hq) hnorm_diff (Real.sqrt_nonneg _) zero_le_one
      _ = 2 * θbar := one_mul _
  have h1_bound : r g pstar (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) -
      r g pstar (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) ≤ 2 * ghi * phi * θbar := by
    have heq : r g pstar (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) -
        r g pstar (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) =
        pstar * (g (z xt pstar ⬝ᵥ θstar) - g (z xt pstar ⬝ᵥ θt)) := by
      simp only [r, z_dotProduct_eq]; ring
    rw [heq]
    have hlip := g_diff_le_ghi h2 hxt hpstar hθt h1.θstar_mem
    have habs_eq : |z xt pstar ⬝ᵥ (θstar - θt)| = |z xt pstar ⬝ᵥ (θt - θstar)| := by
      have : θstar - θt = -(θt - θstar) := by ext i; simp
      rw [this, dotProduct_neg, abs_neg]
    rw [habs_eq] at hlip
    have hp_nn : 0 ≤ pstar := hplo.trans hpstar.1
    have h1' : g (z xt pstar ⬝ᵥ θstar) - g (z xt pstar ⬝ᵥ θt) ≤ ghi * (2 * θbar) :=
      hlip.trans (mul_le_mul_of_nonneg_left (hterm pstar hpstar) hghi_nn)
    have h2' := mul_le_mul_of_nonneg_left h1' hp_nn
    have h3' := mul_le_mul_of_nonneg_right hpstar.2
      (mul_nonneg hghi_nn (by linarith [h1.θbar_pos] : (0 : ℝ) ≤ 2 * θbar))
    linarith
  have h2_bound : r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) -
      r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) ≤ 2 * ghi * phi * θbar := by
    have heq : r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) -
        r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) =
        pt * (g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar)) := by
      simp only [r, z_dotProduct_eq]; ring
    rw [heq]
    have hlip := g_diff_le_ghi h2 hxt hpt h1.θstar_mem hθt
    have hp_nn : 0 ≤ pt := hplo.trans hpt.1
    have h1' : g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar) ≤ ghi * (2 * θbar) :=
      hlip.trans (mul_le_mul_of_nonneg_left (hterm pt hpt) hghi_nn)
    have h2' := mul_le_mul_of_nonneg_left h1' hp_nn
    have h3' := mul_le_mul_of_nonneg_right hpt.2
      (mul_nonneg hghi_nn (by linarith [h1.θbar_pos] : (0 : ℝ) ≤ 2 * θbar))
    linarith
  linarith

/-- Sum of inverse-design norms bounded via Cauchy–Schwarz and Lemma 4 (`λ = 1`). -/
private lemma sum_mNorm_inv_le {Ω : Type} {d T : ℕ} (hT : 1 ≤ T)
    {X : Set (Fin d → ℝ)} {x : ℕ → Fin d → ℝ} (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ X)
    {θbar plo phi Dbar : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar)
    {p : ℕ → Ω → ℝ} (hp : ∀ t ∈ Finset.Icc 1 T, ∀ ω, p t ω ∈ Set.Icc plo phi) (ω : Ω) :
    ∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) ≤
      2 * Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by
  let a : ℕ → Fin (d + d) → ℝ := fun s => if s ∈ Finset.Icc 1 T then zProc x p s ω else 0
  have ha : ∀ s : ℕ, 1 ≤ s → Real.sqrt (a s ⬝ᵥ a s) ≤ 1 := by
    intro s _
    by_cases hs : s ∈ Finset.Icc 1 T
    · simp only [a, if_pos hs]
      exact h1.z_norm_le (x s) (hx s hs) (p s ω) (hp s hs ω)
    · simp only [a, if_neg hs, dotProduct_zero, Real.sqrt_zero, zero_le_one]
  have hl4 := DynPricingCov.lemma_4 (d := d + d) (lam := 1) le_rfl a ha hT
  have hsum_sq :
      ∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) ^ 2 ≤
        4 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) := by
    have heq :
        ∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) ^ 2 =
          ∑ t ∈ Finset.Icc 1 T,
            a t ⬝ᵥ (BanditAlgorithm.regularizedDesignMatrix (d + d) 1
              (fun s (_ : Unit) => a s) (t - 1) ())⁻¹ *ᵥ a t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hM : (designM 1 x p (t - 1) ω).PosDef := designM_posDef zero_lt_one x p (t - 1) ω
      rw [sq_mNorm_of_posDef hM.inv]
      have hat : a t = zProc x p t ω := by simp only [a, if_pos ht]
      have hMeq : BanditAlgorithm.regularizedDesignMatrix (d + d) 1
          (fun s (_ : Unit) => a s) (t - 1) () = designM 1 x p (t - 1) ω := by
        unfold designM BanditAlgorithm.regularizedDesignMatrix
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsT : s + 1 ∈ Finset.Icc 1 T := by
          have htT := (Finset.mem_Icc.mp ht).2
          simp only [Finset.mem_range] at hs
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [a, if_pos hsT]
      rw [hat, hMeq]
    rw [heq]
    have hcast : 2 * ((d + d : ℕ) : ℝ) *
        Real.log ((1 * ((d + d : ℕ) : ℝ) + (T : ℝ)) / (1 * ((d + d : ℕ) : ℝ))) =
        4 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) := by
      push_cast; ring_nf
    linarith [hcast]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T)
    (fun _ => (1 : ℝ)) (fun t => mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω))
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hcs
  have hcard : (T + 1 - 1 : ℕ) = T := by omega
  rw [hcard] at hcs
  have hsq_le :
      (∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω)) ^ 2 ≤
        4 * ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by
    have hTnn : (0 : ℝ) ≤ T := by positivity
    calc (∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω)) ^ 2
        ≤ (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) ^ 2 := hcs
      _ ≤ (T : ℝ) * (4 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_sq hTnn
      _ = 4 * ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by ring
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  calc ∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω)
      = Real.sqrt ((∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω)) ^ 2) :=
        (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt (4 * ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))))) :=
        Real.sqrt_le_sqrt hsq_le
    _ = 2 * Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have h4 : Real.sqrt 4 = 2 := by norm_num
        rw [h4]

private lemma measurable_pi_of_coord {Ω : Type} (m : MeasurableSpace Ω) {n : ℕ}
    {f : Ω → Fin n → ℝ} (hf : ∀ i, Measurable[m] fun ω => f ω i) : Measurable[m] f :=
  @measurable_pi_lambda Ω (Fin n) (fun _ => ℝ) m _ f hf

private lemma measurable_matrix_det {Ω : Type} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, Measurable fun ω => M ω i j) :
    Measurable fun ω => (M ω).det := by
  simp only [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => ?_
  have hprod : Measurable fun ω => ∏ i : Fin n, M ω (σ i) i :=
    Finset.measurable_prod Finset.univ fun i _ => hM (σ i) i
  have hmul : Measurable fun ω => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M ω (σ i) i :=
    hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  simpa [Units.smul_def, zsmul_eq_mul] using hmul

private lemma measurable_matrix_inv_entry {Ω : Type} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, Measurable fun ω => M ω i j) (i j : Fin n) :
    Measurable fun ω => (M ω)⁻¹ i j := by
  have heq : (fun ω => (M ω)⁻¹ i j) = fun ω => (M ω).det⁻¹ * (M ω).adjugate i j := by
    ext ω
    simp [Matrix.inv_def, Ring.inverse_eq_inv', smul_eq_mul]
  rw [heq]
  refine (measurable_matrix_det hM).inv.mul ?_
  simp only [Matrix.adjugate_apply]
  have hupd : ∀ r c, Measurable fun ω => (M ω).updateRow j (Pi.single i 1) r c := by
    intro r c
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self]
      exact measurable_const
    · simp only [Matrix.updateRow_ne hr]
      exact hM r c
  exact measurable_matrix_det hupd

/-- Numerical comparison absorbing the `1 / T^3` bad-event tail into the `(2 - √3)` slack. -/
private lemma tail_le_slack {d T : ℕ} (hd : 1 ≤ d) (hT : 2 ≤ T) :
    4 * ((T : ℝ) - 1) / (T : ℝ) ^ 3 ≤
      2 * (2 - Real.sqrt 3) *
        Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hTpos : (0 : ℝ) < T := by positivity
  have hdpos : (0 : ℝ) < d := by positivity
  -- Step 1: 4(T - 1)/T^3 ≤ 1/2
  have hlhs : 4 * ((T : ℝ) - 1) / (T : ℝ) ^ 3 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (pow_pos hTpos 3) (by norm_num : (0 : ℝ) < 2)]
    have hfac : (T : ℝ) ^ 3 - 8 * (T : ℝ) + 8 = ((T : ℝ) - 2) * ((T : ℝ) ^ 2 + 2 * (T : ℝ) - 4) := by
      ring
    have h1' : 0 ≤ (T : ℝ) - 2 := by linarith
    have h2' : 0 ≤ (T : ℝ) ^ 2 + 2 * (T : ℝ) - 4 := by nlinarith
    have h3' : 0 ≤ ((T : ℝ) - 2) * ((T : ℝ) ^ 2 + 2 * (T : ℝ) - 4) := mul_nonneg h1' h2'
    linarith
  -- Step 2: 2 * log 2 ≤ T * d * log((2d + T)/(2d)) via Bernoulli
  have hlog_lb : 2 * Real.log 2 ≤
      (T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) := by
    have hbern : (2 : ℝ) ≤ (1 + 1 / (d : ℝ)) ^ d := by
      have hge : (-2 : ℝ) ≤ 1 / (d : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
        linarith
      have h1' : 1 + (d : ℝ) * (1 / (d : ℝ)) ≤ (1 + 1 / (d : ℝ)) ^ d :=
        one_add_mul_le_pow hge d
      have h2' : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hdpos.ne']
      linarith
    have hbase : 1 + 1 / (d : ℝ) ≤ (2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)) := by
      have h1' : 1 + 1 / (d : ℝ) = (2 * (d : ℝ) + 2) / (2 * (d : ℝ)) := by
        field_simp [hdpos.ne']
      rw [h1']
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpow : (2 : ℝ) ≤ ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) ^ d :=
      hbern.trans (pow_le_pow_left₀ (by positivity) hbase d)
    have hlogd : Real.log 2 ≤
        (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hpow
      rwa [Real.log_pow] at this
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    calc 2 * Real.log 2
        ≤ (T : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hT2 hlog2_nn
      _ ≤ (T : ℝ) * ((d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hlogd hTpos.le
      _ = (T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) := by ring
  -- Step 3: 1/2 ≤ 2 * (2 - √3) * √(2 * log 2)
  have hsqrt3_lt : Real.sqrt 3 < 1735 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2s3_pos : 0 < 2 - Real.sqrt 3 := by linarith
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hsq_cmp : (1 / 2 : ℝ) ^ 2 ≤ (2 * (2 - Real.sqrt 3) * Real.sqrt (2 * Real.log 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h7 : (7 : ℝ) - 4 * Real.sqrt 3 > 6 / 100 := by linarith
    have hexp : (2 * (2 - Real.sqrt 3)) ^ 2 = 4 * (7 - 4 * Real.sqrt 3) := by
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hexp]
    nlinarith
  have hnum : (1 / 2 : ℝ) ≤ 2 * (2 - Real.sqrt 3) * Real.sqrt (2 * Real.log 2) := by
    have hrhs_nn : 0 ≤ 2 * (2 - Real.sqrt 3) * Real.sqrt (2 * Real.log 2) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    nlinarith
  have hmono : 2 * (2 - Real.sqrt 3) * Real.sqrt (2 * Real.log 2) ≤
      2 * (2 - Real.sqrt 3) *
        Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_lb) (by linarith)
  exact hlhs.trans (hnum.trans hmono)

end Helpers

theorem solution {Ω : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {X : Set (Fin d → ℝ)} {x : ℕ → Fin d → ℝ} (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ X)
    {θbar plo phi Dbar glo ghi σbar : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar) (h2 : Assumption2 X θbar plo phi glo ghi g)
    (hplo : 0 ≤ plo)
    {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ} (h3 : Assumption3 P ℱ σbar ε)
    {p : ℕ → Ω → ℝ} {θhat θalg : ℕ → Ω → Fin (d + d) → ℝ}
    (hpm : ∀ t ∈ Finset.Icc 1 T, Measurable[ℱ (t - 1)] (p t))
    (hrun : IsUCBRun d T x g θbar plo phi glo σbar θstar ε p 1 θhat θalg) :
    regret P g plo phi θstar x ε p T ≤
      4 * ghi * phi * gammaBar d T θbar σbar glo *
          Real.sqrt (T * d * Real.log ((2 * d + T) / (2 * d))) + phi * Dbar := by
  have hp_mem : ∀ t ∈ Finset.Icc 1 T, ∀ ω, p t ω ∈ Set.Icc plo phi :=
    fun t ht ω => (hrun t ht ω).2.2.2.1
  have h1T : (1 : ℕ) ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hrad_eq : radius d T θbar σbar glo 1 = gammaBar d T θbar σbar glo := by
    simp [radius, gammaBar]
  -- Basic sign facts
  have hneΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    have h1 := measure_univ (μ := P)
    rw [hu, measure_empty] at h1
    exact zero_ne_one h1
  have hphi_nn : 0 ≤ phi := by
    obtain ⟨ω₀⟩ := hneΩ
    exact hplo.trans ((hp_mem 1 h1T ω₀).1.trans (hp_mem 1 h1T ω₀).2)
  have hghi_nn : 0 ≤ ghi := by
    obtain ⟨ω₀⟩ := hneΩ
    have haZ : z (x 1) (p 1 ω₀) ⬝ᵥ θstar ∈ Zset X θbar plo phi := by
      refine ⟨x 1, hx 1 h1T, θstar, h1.θstar_mem, p 1 ω₀, hp_mem 1 h1T ω₀, ?_⟩
      rw [← z_dotProduct_eq]
    exact (h2.glo_pos.le.trans (h2.deriv_mem _ haZ).1).trans (h2.deriv_mem _ haZ).2
  have hγ_nn : 0 ≤ gammaBar d T θbar σbar glo := by
    unfold gammaBar
    have := h1.θbar_pos
    have := h2.glo_pos
    have := h3.sigma_pos
    positivity
  have hphiD_nn : 0 ≤ phi * Dbar := mul_nonneg hphi_nn h1.Dbar_pos.le
  -- Step 1: Express regret as ∫ ω, ∑ t ∈ Icc 1 T, (r* - r(p_t)) ∂P
  let Reg : ℕ → Ω → ℝ := fun t ω =>
    rstar g plo phi (x t ⬝ᵥ alphaOf θstar) (x t ⬝ᵥ betaOf θstar) -
      r g (p t ω) (x t ⬝ᵥ alphaOf θstar) (x t ⬝ᵥ betaOf θstar)
  have hr_int_all : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω => r g (p t ω) (x t ⬝ᵥ alphaOf θstar) (x t ⬝ᵥ betaOf θstar)) P := by
    intro t ht
    have hpt_m : Measurable (p t) := (hpm t ht).mono (ℱ.le (t - 1)) le_rfl
    have hcont_r : Continuous (fun q => r g q (x t ⬝ᵥ alphaOf θstar) (x t ⬝ᵥ betaOf θstar)) :=
      continuous_id.mul
        (h2.differentiable.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
    have haesm : AEStronglyMeasurable
        (fun ω => r g (p t ω) (x t ⬝ᵥ alphaOf θstar) (x t ⬝ᵥ betaOf θstar)) P :=
      (hcont_r.measurable.comp hpt_m).aestronglyMeasurable
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := plo) (b := phi)).exists_bound_of_continuousOn
      hcont_r.continuousOn
    exact Integrable.of_bound haesm C (Filter.Eventually.of_forall fun ω => hC (p t ω) (hp_mem t ht ω))
  have hReg_int : ∀ t ∈ Finset.Icc 1 T, Integrable (Reg t) P :=
    fun t ht => (integrable_const _).sub (hr_int_all t ht)
  have hreg_eq : regret P g plo phi θstar x ε p T =
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, Reg t ω ∂P := by
    have hterm_int : ∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω => p t ω * demand g θstar x ε p t ω) P ∧
        ∫ ω, p t ω * demand g θstar x ε p t ω ∂P =
          ∫ ω, r g (p t ω) (x t ⬝ᵥ alphaOf θstar) (x t ⬝ᵥ betaOf θstar) ∂P := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hts : t - 1 + 1 = t := by omega
      have hr_int := hr_int_all t ht
      have hε_sg := h3.subgaussian (t - 1)
      rw [hts] at hε_sg
      have hε_meas : Measurable (ε t) := by
        have hm := h3.measurable (t - 1)
        rw [hts] at hm
        exact hm.mono (ℱ.le t) le_rfl
      have hε_int : Integrable (ε t) P := by
        have hexp1 : Integrable (fun ω => Real.exp (1 * ε t ω)) P :=
          hε_sg.integrable_exp_mul 1
        have hexp2 : Integrable (fun ω => Real.exp ((-1) * ε t ω)) P :=
          hε_sg.integrable_exp_mul (-1)
        refine (hexp1.add hexp2).mono' hε_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs, one_mul, neg_one_mul]
        have hle1 : ε t ω ≤ Real.exp (ε t ω) := (Real.add_one_le_exp _).trans' (by linarith)
        have hle2 : -ε t ω ≤ Real.exp (-ε t ω) := (Real.add_one_le_exp _).trans' (by linarith)
        have hp1 : 0 ≤ Real.exp (ε t ω) := (Real.exp_pos _).le
        have hp2 : 0 ≤ Real.exp (-ε t ω) := (Real.exp_pos _).le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hpt_m : Measurable (p t) := (hpm t ht).mono (ℱ.le (t - 1)) le_rfl
      have hpε_int : Integrable (fun ω => p t ω * ε t ω) P := by
        refine (hε_int.norm.const_mul phi).mono'
          (hpt_m.aestronglyMeasurable.mul hε_meas.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hplo.trans (hp_mem t ht ω).1),
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hp_mem t ht ω).2 (abs_nonneg _)
      have hsplit : ∀ ω, p t ω * demand g θstar x ε p t ω =
          r g (p t ω) (x t ⬝ᵥ alphaOf θstar) (x t ⬝ᵥ betaOf θstar) + p t ω * ε t ω := by
        intro ω
        simp only [demand, r, zProc, z_dotProduct_eq]
        ring
      have hpε_zero : ∫ ω, p t ω * ε t ω ∂P = 0 := by
        calc ∫ ω, p t ω * ε t ω ∂P
            = ∫ ω, P[fun ω => p t ω * ε t ω | ℱ (t - 1)] ω ∂P :=
              (integral_condExp (ℱ.le (t - 1))).symm
          _ = ∫ ω, p t ω * P[ε t | ℱ (t - 1)] ω ∂P := by
              refine integral_congr_ae ?_
              exact condExp_mul_of_stronglyMeasurable_left (hpm t ht).stronglyMeasurable hpε_int hε_int
          _ = ∫ ω, p t ω * 0 ∂P := by
              refine integral_congr_ae ?_
              have h0 := h3.condExp_eq_zero (t - 1)
              rw [hts] at h0
              filter_upwards [h0] with ω hω
              simp [hω]
          _ = 0 := by simp
      refine ⟨by simp_rw [hsplit]; exact hr_int.add hpε_int, ?_⟩
      simp_rw [hsplit]
      rw [integral_add hr_int hpε_int, hpε_zero, add_zero]
    unfold regret
    rw [integral_finsetSum _ (fun t ht => (hterm_int t ht).1)]
    have hsum_eq : ∑ t ∈ Finset.Icc 1 T, ∫ ω, p t ω * demand g θstar x ε p t ω ∂P =
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, r g (p t ω) (x t ⬝ᵥ alphaOf θstar) (x t ⬝ᵥ betaOf θstar) ∂P :=
      Finset.sum_congr rfl fun t ht => (hterm_int t ht).2
    rw [hsum_eq, integral_finsetSum _ hReg_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [integral_sub (integrable_const _) (hr_int_all t ht), integral_const]
    simp [Measure.real]
  rw [hreg_eq]
  -- Step 2: Period t = 1 always has θ̂_0 = 0, so ‖θ̂_0 - θ*‖_{M_0} ≤ θ̄ ≤ (1/2) γ̄
  have hθ0_close : ∀ ω, mNorm (designM 1 x p 0 ω) (θhat 0 ω - θstar) ≤
      (1 / 2) * gammaBar d T θbar σbar glo := by
    intro ω
    have hqm0 := (hrun 1 h1T ω).1
    simp only [Nat.sub_self] at hqm0
    have h0mem : (0 : Fin (d + d) → ℝ) ∈ Theta d θbar := by
      show Real.sqrt ((0 : Fin (d + d) → ℝ) ⬝ᵥ 0) ≤ θbar
      simp [h1.θbar_pos.le]
    have hmax0 := hqm0.2 0 h0mem
    simp only [qmleObjective, Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0),
      Finset.sum_empty, add_zero, dotProduct_zero, mul_zero, neg_zero, zero_div] at hmax0
    have hθ0_dot : θhat 0 ω ⬝ᵥ θhat 0 ω = 0 := by
      have hnn := dotProduct_self_nonneg (θhat 0 ω)
      have hglo := h2.glo_pos
      nlinarith
    have hθ0_zero : θhat 0 ω = 0 := by
      ext i
      have hle : θhat 0 ω i * θhat 0 ω i ≤ θhat 0 ω ⬝ᵥ θhat 0 ω :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (θhat 0 ω j)) (Finset.mem_univ i)
      have hsq : θhat 0 ω i * θhat 0 ω i = 0 := le_antisymm (hθ0_dot ▸ hle) (mul_self_nonneg _)
      exact mul_self_eq_zero.mp hsq
    have hM0 : designM 1 x p 0 ω = 1 := by
      simp [designM, BanditAlgorithm.regularizedDesignMatrix]
    rw [hθ0_zero, zero_sub, hM0, mNorm_neg]
    have hnorm1 : mNorm (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ) θstar ≤ θbar := by
      have hmem : Real.sqrt (θstar ⬝ᵥ θstar) ≤ θbar := h1.θstar_mem
      simpa [mNorm] using hmem
    have hθle : θbar ≤ (1 / 2) * gammaBar d T θbar σbar glo := by
      unfold gammaBar
      have := h2.glo_pos
      have := h3.sigma_pos
      have hterm_nn : 0 ≤ 2 * σbar / glo *
          Real.sqrt (2 * Real.log T + 2 * d * Real.log ((2 * d + T) / (2 * d))) := by positivity
      linarith
    exact hnorm1.trans hθle
  have hReg1_bound : ∀ ω, Reg 1 ω ≤
      (3 / 2) * ghi * phi * gammaBar d T θbar σbar glo *
        mNorm (designM 1 x p 0 ω)⁻¹ (zProc x p 1 ω) := by
    intro ω
    have hr1 := hrun 1 h1T ω
    rw [hrad_eq] at hr1
    have hM0 : (designM 1 x p 0 ω).PosDef := designM_posDef zero_lt_one x p 0 ω
    have h := single_period_regret_tight hd hT (hx 1 h1T) h1 h2 hplo h3.sigma_pos
      hr1.1.1 hM0 hr1.2.1 hr1.2.2.1 hr1.2.2.2.1 hr1.2.2.2.2 (c := 1 / 2) (by norm_num)
      (hθ0_close ω)
    have hcoef : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
    rw [hcoef] at h
    exact h
  -- Step 3: Split into T = 1 and T ≥ 2
  by_cases hT1 : T = 1
  · subst hT1
    have hpt : ∀ ω, ∑ t ∈ Finset.Icc 1 1, Reg t ω ≤
        4 * ghi * phi * gammaBar d 1 θbar σbar glo *
          Real.sqrt ((1 : ℕ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (1 : ℕ)) / (2 * (d : ℝ)))) +
          phi * Dbar := by
      intro ω
      have h1sum := sum_mNorm_inv_le hT hx h1 hp_mem ω
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.cast_one] at h1sum ⊢
      have h1b := hReg1_bound ω
      have hfac : 0 ≤ (3 / 2 : ℝ) * ghi * phi * gammaBar d 1 θbar σbar glo := by positivity
      have hstep : (3 / 2 : ℝ) * ghi * phi * gammaBar d 1 θbar σbar glo *
          mNorm (designM 1 x p 0 ω)⁻¹ (zProc x p 1 ω) ≤
          3 * ghi * phi * gammaBar d 1 θbar σbar glo *
            Real.sqrt (1 * (d : ℝ) * Real.log ((2 * (d : ℝ) + 1) / (2 * (d : ℝ)))) := by
        have := mul_le_mul_of_nonneg_left h1sum hfac
        linarith
      have hsqrt_nn : 0 ≤ Real.sqrt (1 * (d : ℝ) *
          Real.log ((2 * (d : ℝ) + 1) / (2 * (d : ℝ)))) := Real.sqrt_nonneg _
      have hcoef_nn : 0 ≤ ghi * phi * gammaBar d 1 θbar σbar glo *
          Real.sqrt (1 * (d : ℝ) * Real.log ((2 * (d : ℝ) + 1) / (2 * (d : ℝ)))) :=
        by positivity
      linarith
    have hint_sum : Integrable (fun ω => ∑ t ∈ Finset.Icc 1 1, Reg t ω) P :=
      integrable_finsetSum _ hReg_int
    calc ∫ ω, ∑ t ∈ Finset.Icc 1 1, Reg t ω ∂P
        ≤ ∫ _, (4 * ghi * phi * gammaBar d 1 θbar σbar glo *
            Real.sqrt ((1 : ℕ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (1 : ℕ)) / (2 * (d : ℝ)))) +
            phi * Dbar) ∂P := integral_mono hint_sum (integrable_const _) hpt
      _ = 4 * ghi * phi * gammaBar d 1 θbar σbar glo *
            Real.sqrt ((1 : ℕ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (1 : ℕ)) / (2 * (d : ℝ)))) +
            phi * Dbar := by simp [Measure.real]
  · have hT2 : 2 ≤ T := by omega
    -- Self-normalized martingale bound with δ = 1 / T^3
    let A' : ℕ → Ω → Fin (d + d) → ℝ :=
      fun s ω => if s ∈ Finset.Icc 1 T then zProc x p s ω else 0
    let η' : ℕ → Ω → ℝ :=
      fun s ω => σbar⁻¹ * xi g θstar x ε p θstar s ω
    have hA' : ∀ t : ℕ, Measurable[ℱ t] (A' (t + 1)) := by
      intro t
      by_cases ht : t + 1 ∈ Finset.Icc 1 T
      · have heq : A' (t + 1) = fun ω => z (x (t + 1)) (p (t + 1) ω) := by
          ext ω i; simp only [A', zProc, if_pos ht]
        rw [heq]
        have hpt : Measurable[ℱ t] (p (t + 1)) := by simpa using hpm (t + 1) ht
        refine measurable_pi_of_coord (ℱ t) fun i => ?_
        change Measurable[ℱ t] (fun ω => Fin.append (x (t + 1)) (p (t + 1) ω • x (t + 1)) i)
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [Fin.append_left]; exact measurable_const
        · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
          exact hpt.mul_const (x (t + 1) j)
      · have heq : A' (t + 1) = fun _ => 0 := by ext ω i; simp only [A', if_neg ht]
        rw [heq]; exact measurable_const
    have hη' : ∀ t : ℕ, Measurable[ℱ (t + 1)] (η' (t + 1)) := by
      intro t
      have heq : η' (t + 1) = fun ω => σbar⁻¹ * ε (t + 1) ω := by
        ext ω; simp only [η', xi, demand, add_sub_cancel_left]
      rw [heq]; exact (h3.measurable t).const_mul σbar⁻¹
    have hsg' : ∀ t : ℕ, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η' (t + 1)) 1 P := by
      intro t
      have hxi_sg : HasCondSubgaussianMGF (ℱ t) (ℱ.le t)
          (xi g θstar x ε p θstar (t + 1)) (σbar ^ 2).toNNReal P := by
        by_cases ht : t + 1 ∈ Finset.Icc 1 T
        · simpa using (DynPricingCov.lemma_3 (T := T) g θstar x h3 p ht).2
        · have heq : xi g θstar x ε p θstar (t + 1) = ε (t + 1) := by
            ext ω; simp only [xi, demand, add_sub_cancel_left]
          rw [heq]; exact h3.subgaussian t
      have hmul := hxi_sg.const_mul σbar⁻¹
      change Kernel.HasSubgaussianMGF
        (fun ω => σbar⁻¹ * xi g θstar x ε p θstar (t + 1) ω) 1
        (condExpKernel P (ℱ t)) (P.trim (ℱ.le t))
      convert hmul using 1
      apply NNReal.eq
      simp only [NNReal.coe_one, NNReal.coe_mul, NNReal.coe_mk,
        Real.coe_toNNReal _ (sq_nonneg σbar)]
      have hσ : σbar ≠ 0 := h3.sigma_pos.ne'
      field_simp [hσ]
    set δ : ℝ := 1 / (T : ℝ) ^ 3
    have hTpos : (0 : ℝ) < T := by positivity
    have hTgt1 : (1 : ℝ) < (T : ℝ) ^ 3 := by
      have h2' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
      have h18 : (1 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
      exact h18.trans_le (pow_le_pow_left₀ (by norm_num) h2' 3)
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨one_div_pos.mpr (pow_pos hTpos 3), (div_lt_one (pow_pos hTpos 3)).mpr hTgt1⟩
    set B_meas : Set Ω := {ω | ∃ s : ℕ,
      2 * Real.log (1 / δ) +
          Real.log ((BanditAlgorithm.regularizedDesignMatrix (d + d) 1 A' s ω).det / (1 : ℝ) ^ (d + d)) ≤
        BanditAlgorithm.selfNormalizedSum (d + d) η' A' s ω ⬝ᵥ
          (BanditAlgorithm.regularizedDesignMatrix (d + d) 1 A' s ω)⁻¹ *ᵥ
            BanditAlgorithm.selfNormalizedSum (d + d) η' A' s ω}
    have hB_prob : P.real B_meas ≤ 1 / (T : ℝ) ^ 3 :=
      BanditAlgorithm.self_normalized_martingale_bound (d := d + d) ℱ A' η' hA' hη' hsg'
        zero_lt_one hδ
    have hB_meas : MeasurableSet B_meas := by
      have hA_m : ∀ s, ∀ i, Measurable fun ω => A' (s + 1) ω i := fun s i =>
        (measurable_pi_apply i).comp ((hA' s).mono (ℱ.le s) le_rfl)
      have hη_m : ∀ s, Measurable fun ω => η' (s + 1) ω := fun s =>
        (hη' s).mono (ℱ.le (s + 1)) le_rfl
      have hM_m : ∀ s i j, Measurable fun ω =>
          BanditAlgorithm.regularizedDesignMatrix (d + d) 1 A' s ω i j := by
        intro s i j
        simp only [BanditAlgorithm.regularizedDesignMatrix, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sum_apply, vecMulVec_apply]
        refine measurable_const.add ?_
        exact Finset.measurable_sum _ fun r _ => (hA_m r i).mul (hA_m r j)
      have hS_m : ∀ s i, Measurable fun ω =>
          BanditAlgorithm.selfNormalizedSum (d + d) η' A' s ω i := by
        intro s i
        simp only [BanditAlgorithm.selfNormalizedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun r _ => (hη_m r).mul (hA_m r i)
      have hB_eq : B_meas = ⋃ s : ℕ, {ω |
          2 * Real.log (1 / δ) +
            Real.log ((BanditAlgorithm.regularizedDesignMatrix (d + d) 1 A' s ω).det / (1 : ℝ) ^ (d + d)) ≤
          BanditAlgorithm.selfNormalizedSum (d + d) η' A' s ω ⬝ᵥ
            (BanditAlgorithm.regularizedDesignMatrix (d + d) 1 A' s ω)⁻¹ *ᵥ
              BanditAlgorithm.selfNormalizedSum (d + d) η' A' s ω} := by
        ext ω; simp [B_meas]
      rw [hB_eq]
      refine MeasurableSet.iUnion fun s => measurableSet_le ?_ ?_
      · refine measurable_const.add ?_
        exact Real.measurable_log.comp ((measurable_matrix_det (hM_m s)).div_const _)
      · simp only [dotProduct, mulVec]
        refine Finset.measurable_sum _ fun i _ => (hS_m s i).mul ?_
        exact Finset.measurable_sum _ fun j _ =>
          (measurable_matrix_inv_entry (hM_m s) i j).mul (hS_m s j)
    -- Constants for the pointwise upper bound
    set C_good : ℝ := (2 + Real.sqrt 3) * ghi * phi * gammaBar d T θbar σbar glo *
      Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))))
    set C_bad : ℝ := 4 * ((T : ℝ) - 1) * ghi * phi * θbar
    have hsqrt3_gt1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsqrt3_lt2 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    -- Pointwise bound for every ω
    have hpt : ∀ ω, ∑ t ∈ Finset.Icc 1 T, Reg t ω ≤
        C_good + B_meas.indicator (fun _ => C_bad) ω := by
      intro ω
      by_cases hωB : ω ∈ B_meas
      · -- Bad event: keep tight bound on t = 1, worst-case bound on t ∈ Icc 2 T
        rw [Set.indicator_of_mem hωB]
        have hIcc_split : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 T := by simp
        rw [hIcc_split, Finset.sum_insert h1_not_mem]
        have h1_le_good : Reg 1 ω ≤ C_good := by
          have h1b := hReg1_bound ω
          have hle_sum : mNorm (designM 1 x p 0 ω)⁻¹ (zProc x p 1 ω) ≤
              ∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) := by
            have := Finset.single_le_sum (f := fun t => mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω))
              (fun t _ => Real.sqrt_nonneg _) h1T
            simpa using this
          have hsum := sum_mNorm_inv_le hT hx h1 hp_mem ω
          have h1_le_2 : mNorm (designM 1 x p 0 ω)⁻¹ (zProc x p 1 ω) ≤
              2 * Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) :=
            hle_sum.trans hsum
          have hfac1 : (3 / 2 : ℝ) * ghi * phi * gammaBar d T θbar σbar glo *
              mNorm (designM 1 x p 0 ω)⁻¹ (zProc x p 1 ω) ≤
              3 * ghi * phi * gammaBar d T θbar σbar glo *
                Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by
            have hfac_nn : 0 ≤ (3 / 2 : ℝ) * ghi * phi * gammaBar d T θbar σbar glo := by positivity
            have := mul_le_mul_of_nonneg_left h1_le_2 hfac_nn
            linarith
          have hfac2 : 3 * ghi * phi * gammaBar d T θbar σbar glo *
              Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) ≤ C_good := by
            have hnn : 0 ≤ ghi * phi * gammaBar d T θbar σbar glo *
                Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) :=
              by positivity
            have h3le : (3 : ℝ) ≤ 2 + Real.sqrt 3 := by linarith
            dsimp only [C_good]
            nlinarith
          exact h1b.trans (hfac1.trans hfac2)
        have hrest_le_bad : ∑ t ∈ Finset.Icc 2 T, Reg t ω ≤ C_bad := by
          have hterm : ∀ t ∈ Finset.Icc 2 T, Reg t ω ≤ 4 * ghi * phi * θbar := by
            intro t ht
            have ht1T : t ∈ Finset.Icc 1 T := by
              simp only [Finset.mem_Icc] at ht ⊢; omega
            have hr := hrun t ht1T ω
            exact single_period_regret_worst (hx t ht1T) h1 h2 hplo hr.2.1.1
              hr.2.2.2.1 hr.2.2.2.2
          calc ∑ t ∈ Finset.Icc 2 T, Reg t ω
              ≤ ∑ _t ∈ Finset.Icc 2 T, (4 * ghi * phi * θbar) := Finset.sum_le_sum hterm
            _ = ((Finset.Icc 2 T).card : ℝ) * (4 * ghi * phi * θbar) := by
                simp [nsmul_eq_mul]
            _ = C_bad := by
                have hcard : (Finset.Icc 2 T).card = T - 1 := by
                  rw [Nat.card_Icc]; omega
                rw [hcard, Nat.cast_sub hT, Nat.cast_one]
                dsimp only [C_bad]
                ring
        linarith
      · -- Good event: ω ∉ B_meas
        rw [Set.indicator_of_notMem hωB, add_zero]
        have hterm : ∀ t ∈ Finset.Icc 1 T,
            Reg t ω ≤ (1 + Real.sqrt 3 / 2) * ghi * phi * gammaBar d T θbar σbar glo *
              mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) := by
          intro t ht
          have hr := hrun t ht ω
          rw [hrad_eq] at hr
          have hM_pd : (designM 1 x p (t - 1) ω).PosDef := designM_posDef zero_lt_one x p (t - 1) ω
          have hclose : mNorm (designM 1 x p (t - 1) ω) (θhat (t - 1) ω - θstar) ≤
              (Real.sqrt 3 / 2) * gammaBar d T θbar σbar glo := by
            by_cases ht1 : t = 1
            · subst ht1
              simp only [Nat.sub_self]
              have h0 := hθ0_close ω
              nlinarith
            · have hs_mem : t - 1 ∈ Finset.Icc 1 T := by
                simp only [Finset.mem_Icc] at ht ⊢; omega
              have hqmle := qmle_mNorm_bound_one hx h1 h2 h3.sigma_pos hp_mem hs_mem ω hr.1
              -- Since ω ∉ B_meas, ‖S_{t-1}‖²_{M_{t-1}⁻¹} < 2 log(T^3) + log(det M_{t-1})
              have hnotB : ¬ (2 * Real.log (1 / δ) +
                  Real.log ((BanditAlgorithm.regularizedDesignMatrix (d + d) 1 A' (t - 1) ω).det /
                    (1 : ℝ) ^ (d + d)) ≤
                  BanditAlgorithm.selfNormalizedSum (d + d) η' A' (t - 1) ω ⬝ᵥ
                    (BanditAlgorithm.regularizedDesignMatrix (d + d) 1 A' (t - 1) ω)⁻¹ *ᵥ
                      BanditAlgorithm.selfNormalizedSum (d + d) η' A' (t - 1) ω) :=
                fun h => hωB ⟨t - 1, h⟩
              have hMeq : BanditAlgorithm.regularizedDesignMatrix (d + d) 1 A' (t - 1) ω =
                  designM 1 x p (t - 1) ω := by
                unfold designM BanditAlgorithm.regularizedDesignMatrix
                congr 1
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsT : s + 1 ∈ Finset.Icc 1 T := by
                  have htT := (Finset.mem_Icc.mp ht).2
                  simp only [Finset.mem_range] at hs
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                simp only [A', if_pos hsT]
              rw [hMeq, one_pow, div_one] at hnotB
              have hS_sq : BanditAlgorithm.selfNormalizedSum (d + d) η' A' (t - 1) ω ⬝ᵥ
                  (designM 1 x p (t - 1) ω)⁻¹ *ᵥ
                    BanditAlgorithm.selfNormalizedSum (d + d) η' A' (t - 1) ω ≤
                  2 * Real.log (1 / δ) + Real.log (designM 1 x p (t - 1) ω).det :=
                le_of_not_ge hnotB
              -- Upper bound log(det M_{t-1}) via elliptical_potential_lemma
              have hdet_le : Real.log (designM 1 x p (t - 1) ω).det ≤
                  2 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) := by
                have hd' : 0 < d + d := by omega
                have hV₀ : (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ).PosDef := Matrix.PosDef.one
                have ha_s : ∀ s ∈ Finset.range (t - 1),
                    Real.sqrt (zProc x p (s + 1) ω ⬝ᵥ zProc x p (s + 1) ω) ≤ 1 := by
                  intro s hs
                  have hsT : s + 1 ∈ Finset.Icc 1 T := by
                    have htT := (Finset.mem_Icc.mp ht).2
                    simp only [Finset.mem_range] at hs
                    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                  exact h1.z_norm_le (x (s + 1)) (hx (s + 1) hsT) (p (s + 1) ω) (hp_mem (s + 1) hsT ω)
                have hepl := (BanditAlgorithm.elliptical_potential_lemma hd' hV₀
                  (fun s => zProc x p s ω) ha_s).2
                have hM1 : (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ) +
                    ∑ s ∈ Finset.range (t - 1),
                      vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω) =
                    designM 1 x p (t - 1) ω := by
                  simp [designM, BanditAlgorithm.regularizedDesignMatrix]
                rw [hM1, Matrix.det_one, div_one, Matrix.trace_one, Fintype.card_fin,
                  Real.one_rpow, mul_one] at hepl
                have hcast : ((d + d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
                rw [hcast] at hepl
                have h1' : (2 * (d : ℝ) + ((t - 1 : ℕ) : ℝ) * 1 ^ 2) / (2 * (d : ℝ)) =
                    (2 * (d : ℝ) + ((t - 1 : ℕ) : ℝ)) / (2 * (d : ℝ)) := by ring
                rw [h1'] at hepl
                have hlog_mono :
                    Real.log ((2 * (d : ℝ) + ((t - 1 : ℕ) : ℝ)) / (2 * (d : ℝ))) ≤
                      Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) := by
                  have hdpos : (0 : ℝ) < d := by positivity
                  apply Real.log_le_log (by positivity)
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  have ht1T : ((t - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
                    have := (Finset.mem_Icc.mp ht).2
                    exact_mod_cast (by omega : t - 1 ≤ T)
                  linarith
                have h2d : 0 ≤ 2 * (d : ℝ) := by positivity
                linarith [mul_le_mul_of_nonneg_left hlog_mono h2d]
              have hlogδ : 2 * Real.log (1 / δ) = 6 * Real.log (T : ℝ) := by
                have : 1 / δ = (T : ℝ) ^ 3 := by simp [δ]
                rw [this, Real.log_pow]
                ring
              have hlog_d_nn : 0 ≤ 2 * (d : ℝ) *
                  Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))) := by
                have hdpos : (0 : ℝ) < d := by positivity
                have hge1 : (1 : ℝ) ≤ (2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)) := by
                  rw [le_div_iff₀ (by positivity)]; linarith
                exact mul_nonneg (by positivity) (Real.log_nonneg hge1)
              have hS_norm : mNorm (designM 1 x p (t - 1) ω)⁻¹
                  (BanditAlgorithm.selfNormalizedSum (d + d) η' A' (t - 1) ω) ≤
                  Real.sqrt 3 *
                    Real.sqrt (2 * Real.log (T : ℝ) +
                      2 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by
                calc mNorm (designM 1 x p (t - 1) ω)⁻¹
                      (BanditAlgorithm.selfNormalizedSum (d + d) η' A' (t - 1) ω)
                    ≤ Real.sqrt (3 * (2 * Real.log (T : ℝ) +
                        2 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))))) :=
                      Real.sqrt_le_sqrt (by linarith)
                  _ = Real.sqrt 3 * Real.sqrt (2 * Real.log (T : ℝ) +
                        2 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) :=
                      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) _
              have hcoef_nn : 0 ≤ σbar / glo := (div_pos h3.sigma_pos h2.glo_pos).le
              have hstep_s := mul_le_mul_of_nonneg_left hS_norm hcoef_nn
              have hθ_le : θbar ≤ (Real.sqrt 3 / 2) * (2 * θbar) := by
                have := h1.θbar_pos; nlinarith
              have halg : (Real.sqrt 3 / 2) * (2 * σbar / glo *
                  Real.sqrt (2 * Real.log (T : ℝ) +
                    2 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))))) =
                  σbar / glo * (Real.sqrt 3 *
                    Real.sqrt (2 * Real.log (T : ℝ) +
                      2 * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))))) := by ring
              unfold gammaBar
              linarith
          exact single_period_regret_tight hd hT (hx t ht) h1 h2 hplo h3.sigma_pos
            hr.1.1 hM_pd hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2 (c := Real.sqrt 3 / 2)
            (by linarith) hclose
        calc ∑ t ∈ Finset.Icc 1 T, Reg t ω
            ≤ ∑ t ∈ Finset.Icc 1 T,
                (1 + Real.sqrt 3 / 2) * ghi * phi * gammaBar d T θbar σbar glo *
                  mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) := Finset.sum_le_sum hterm
          _ = (1 + Real.sqrt 3 / 2) * ghi * phi * gammaBar d T θbar σbar glo *
                ∑ t ∈ Finset.Icc 1 T, mNorm (designM 1 x p (t - 1) ω)⁻¹ (zProc x p t ω) := by
              rw [Finset.mul_sum]
          _ ≤ (1 + Real.sqrt 3 / 2) * ghi * phi * gammaBar d T θbar σbar glo *
                (2 * Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))))) := by
              have hfac_nn : 0 ≤ (1 + Real.sqrt 3 / 2) * ghi * phi * gammaBar d T θbar σbar glo :=
                by positivity
              exact mul_le_mul_of_nonneg_left (sum_mNorm_inv_le hT hx h1 hp_mem ω) hfac_nn
          _ = C_good := by dsimp only [C_good]; ring
    -- Integrate both sides over Ω
    have hint_lhs : Integrable (fun ω => ∑ t ∈ Finset.Icc 1 T, Reg t ω) P :=
      integrable_finsetSum _ hReg_int
    have hint_ind : Integrable (B_meas.indicator fun _ => C_bad) P :=
      (integrable_const C_bad).indicator hB_meas
    have hint_rhs : Integrable (fun ω => C_good + B_meas.indicator (fun _ => C_bad) ω) P :=
      (integrable_const C_good).add hint_ind
    have hint_le : ∫ ω, ∑ t ∈ Finset.Icc 1 T, Reg t ω ∂P ≤
        C_good + C_bad * P.real B_meas := by
      calc ∫ ω, ∑ t ∈ Finset.Icc 1 T, Reg t ω ∂P
          ≤ ∫ ω, (C_good + B_meas.indicator (fun _ => C_bad) ω) ∂P :=
            integral_mono hint_lhs hint_rhs hpt
        _ = (∫ _, C_good ∂P) + ∫ ω, B_meas.indicator (fun _ => C_bad) ω ∂P :=
            integral_add (integrable_const C_good) hint_ind
        _ = C_good + C_bad * P.real B_meas := by
            rw [integral_const, integral_indicator hB_meas, setIntegral_const]
            simp [Measure.real, mul_comm]
    have hCbad_nn : 0 ≤ C_bad := by
      have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have := h1.θbar_pos
      dsimp only [C_bad]
      have : 0 ≤ (T : ℝ) - 1 := by linarith
      positivity
    have hbad_bound : C_bad * P.real B_meas ≤
        (2 - Real.sqrt 3) * ghi * phi * gammaBar d T θbar σbar glo *
          Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by
      have h1' : C_bad * P.real B_meas ≤ C_bad * (1 / (T : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hB_prob hCbad_nn
      have h2' : C_bad * (1 / (T : ℝ) ^ 3) =
          (4 * ((T : ℝ) - 1) / (T : ℝ) ^ 3) * (ghi * phi * θbar) := by
        dsimp only [C_bad]; ring
      have htail := tail_le_slack hd hT2
      have h3' : (4 * ((T : ℝ) - 1) / (T : ℝ) ^ 3) * (ghi * phi * θbar) ≤
          (2 * (2 - Real.sqrt 3) *
            Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))))) *
            (ghi * phi * θbar) :=
        mul_le_mul_of_nonneg_right htail (mul_nonneg (mul_nonneg hghi_nn hphi_nn) h1.θbar_pos.le)
      have hγ_ge : 2 * θbar ≤ gammaBar d T θbar σbar glo := by
        unfold gammaBar
        have := h2.glo_pos; have := h3.sigma_pos
        have : 0 ≤ 2 * σbar / glo *
            Real.sqrt (2 * Real.log T + 2 * d * Real.log ((2 * d + T) / (2 * d))) := by positivity
        linarith
      have h4' : (2 * (2 - Real.sqrt 3) *
          Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ))))) *
          (ghi * phi * θbar) ≤
          (2 - Real.sqrt 3) * ghi * phi * gammaBar d T θbar σbar glo *
            Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) := by
        have hfac : 0 ≤ (2 - Real.sqrt 3) * ghi * phi *
            Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hghi_nn) hphi_nn) (Real.sqrt_nonneg _)
        nlinarith
      linarith
    have htotal : C_good + C_bad * P.real B_meas ≤
        4 * ghi * phi * gammaBar d T θbar σbar glo *
          Real.sqrt ((T : ℝ) * (d : ℝ) * Real.log ((2 * (d : ℝ) + (T : ℝ)) / (2 * (d : ℝ)))) +
          phi * Dbar := by
      dsimp only [C_good] at *
      linarith
    exact hint_le.trans htotal
