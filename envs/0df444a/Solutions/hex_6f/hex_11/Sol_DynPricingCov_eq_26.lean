-- Prove2me | solution 1 for DynPricingCov.eq_26
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:41:49.854023+00:00
-- url     : https://prove2.me/submissions/7c3501ce-b970-4d71-aab4-3e2c6dd9ed67

import Mathlib
import Definitions.hex_96.hex_87.Def_DynPricingCov_Model
import Definitions.hex_4c.hex_56.Def_DynPricingCov_UCBPricing

open Matrix DynPricingCov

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
  have hghi_pos : 0 < ghi := lt_of_lt_of_le h2.glo_pos ((h2.deriv_mem a haZ).1.trans (h2.deriv_mem a haZ).2)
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

private lemma mNorm_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (v : Fin n → ℝ) :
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

end Helpers

theorem solution {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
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
    (hgood : θstar ∈ confSet d θbar θh M (gammaBar d T θbar σbar glo)) :
    rstar g plo phi (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) ≤
        rstar g plo phi (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) ∧
      rstar g plo phi (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) -
          r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) ≤
        2 * ghi * phi * gammaBar d T θbar σbar glo * mNorm M⁻¹ (z xt pt) := by
  have hopt : rstar g plo phi (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) ≤
      rstar g plo phi (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) :=
    hθt_max θstar hgood
  refine ⟨hopt, ?_⟩
  have hrstar_eq : rstar g plo phi (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) =
      r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) := by
    unfold rstar
    apply le_antisymm
    · apply csSup_le ⟨_, Set.mem_image_of_mem _ hpt⟩
      rintro _ ⟨q, hq, rfl⟩
      exact hpt_max q hq
    · apply le_csSup
      · refine ⟨r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt), ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact hpt_max q hq
      · exact Set.mem_image_of_mem _ hpt
  have hstep1 : rstar g plo phi (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) -
      r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) ≤
      pt * (g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar)) := by
    have hsub : r g pt (xt ⬝ᵥ alphaOf θt) (xt ⬝ᵥ betaOf θt) -
        r g pt (xt ⬝ᵥ alphaOf θstar) (xt ⬝ᵥ betaOf θstar) =
        pt * (g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar)) := by
      simp only [r, z_dotProduct_eq]
      ring
    linarith
  have hpt_nn : 0 ≤ pt := hplo.trans hpt.1
  have hpt_le : pt ≤ phi := hpt.2
  have hghi_nn : 0 ≤ ghi := by
    have haZ : z xt pt ⬝ᵥ θstar ∈ Zset X θbar plo phi := by
      refine ⟨xt, hxt, θstar, h1.θstar_mem, pt, hpt, ?_⟩; rw [← z_dotProduct_eq]
    exact (h2.glo_pos.le.trans (h2.deriv_mem _ haZ).1).trans (h2.deriv_mem _ haZ).2
  have hlip := g_diff_le_ghi h2 hxt hpt h1.θstar_mem hθt.1
  have hstep2 : pt * (g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar)) ≤
      ghi * phi * |z xt pt ⬝ᵥ (θt - θstar)| := by
    have h1' : pt * (g (z xt pt ⬝ᵥ θt) - g (z xt pt ⬝ᵥ θstar)) ≤
        pt * (ghi * |z xt pt ⬝ᵥ (θt - θstar)|) :=
      mul_le_mul_of_nonneg_left hlip hpt_nn
    have h2' : pt * (ghi * |z xt pt ⬝ᵥ (θt - θstar)|) ≤
        phi * (ghi * |z xt pt ⬝ᵥ (θt - θstar)|) :=
      mul_le_mul_of_nonneg_right hpt_le (mul_nonneg hghi_nn (abs_nonneg _))
    linarith
  have hcs := abs_dotProduct_le_mNorm_inv_mul_mNorm hM (z xt pt) (θt - θstar)
  have htri : mNorm M (θt - θstar) ≤ 2 * gammaBar d T θbar σbar glo := by
    have hsplit : θt - θstar = (θt - θh) + -(θstar - θh) := by ext i; simp
    rw [hsplit]
    calc mNorm M ((θt - θh) + -(θstar - θh))
        ≤ mNorm M (θt - θh) + mNorm M (-(θstar - θh)) := mNorm_add_le hM _ _
      _ = mNorm M (θt - θh) + mNorm M (θstar - θh) := by rw [mNorm_neg]
      _ ≤ gammaBar d T θbar σbar glo + gammaBar d T θbar σbar glo := add_le_add hθt.2 hgood.2
      _ = 2 * gammaBar d T θbar σbar glo := by ring
  have hphi_nn : 0 ≤ phi := hpt_nn.trans hpt_le
  have hnorm_nn : 0 ≤ mNorm M⁻¹ (z xt pt) := Real.sqrt_nonneg _
  have hstep3 : ghi * phi * |z xt pt ⬝ᵥ (θt - θstar)| ≤
      2 * ghi * phi * gammaBar d T θbar σbar glo * mNorm M⁻¹ (z xt pt) := by
    have h3a : |z xt pt ⬝ᵥ (θt - θstar)| ≤
        mNorm M⁻¹ (z xt pt) * (2 * gammaBar d T θbar σbar glo) :=
      hcs.trans (mul_le_mul_of_nonneg_left htri hnorm_nn)
    have h3b := mul_le_mul_of_nonneg_left h3a (mul_nonneg hghi_nn hphi_nn)
    linarith
  linarith
