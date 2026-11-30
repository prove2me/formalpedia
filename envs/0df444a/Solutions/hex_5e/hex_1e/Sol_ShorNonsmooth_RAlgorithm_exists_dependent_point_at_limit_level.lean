-- Prove2me | solution 1 for ShorNonsmooth.RAlgorithm.exists_dependent_point_at_limit_level
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:23:12.998514+00:00
-- url     : https://prove2.me/submissions/41381b82-e326-4b5c-9325-6da8516e9203

import Mathlib
import Definitions.hex_91.hex_48.Def_ShorNonsmooth_RAlgorithm_RAlgorithm

open scoped InnerProductSpace
open Filter Topology Metric Set
open scoped Pointwise


-- ===== Widths =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

lemma dilation_apply' (β : ℝ) (ξ x : En) :
    dilation β ξ x = x + ((β - 1) * ⟪ξ, x⟫_ℝ) • ξ := by
  simp [dilation, mul_smul]

lemma inner_dilation_left (β : ℝ) (ξ x y : En) :
    ⟪dilation β ξ x, y⟫_ℝ = ⟪x, y⟫_ℝ + (β - 1) * ⟪ξ, x⟫_ℝ * ⟪ξ, y⟫_ℝ := by
  simp only [dilation_apply', inner_add_left, inner_smul_left, conj_trivial]

lemma dilation_symm (β : ℝ) (ξ x y : En) :
    ⟪dilation β ξ x, y⟫_ℝ = ⟪x, dilation β ξ y⟫_ℝ := by
  simp only [dilation_apply', inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial]
  have := real_inner_comm x ξ
  linear_combination (β - 1) * ⟪ξ, y⟫_ℝ * this

lemma adjoint_dilation (β : ℝ) (ξ : En) :
    ContinuousLinearMap.adjoint (dilation β ξ) = dilation β ξ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  exact dilation_symm β ξ x y

lemma inner_dilation_unit (β : ℝ) {ξ : En} (hξ : ‖ξ‖ = 1) (x : En) :
    ⟪dilation β ξ x, ξ⟫_ℝ = β * ⟪x, ξ⟫_ℝ := by
  rw [inner_dilation_left, real_inner_self_eq_norm_sq, hξ, real_inner_comm ξ x]
  ring

lemma norm_sq_dilation_unit (β : ℝ) {ξ : En} (hξ : ‖ξ‖ = 1) (x : En) :
    ‖dilation β ξ x‖ ^ 2 = ‖x‖ ^ 2 + (β ^ 2 - 1) * ⟪x, ξ⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [dilation_apply', inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial]
  rw [real_inner_self_eq_norm_sq ξ, hξ, real_inner_comm ξ x]
  ring

/-! ### Support functions of compact sets -/

lemma bddAbove_inner_image {W : Set En} (hW : IsCompact W) (η : En) :
    BddAbove ((fun x => ⟪η, x⟫_ℝ) '' W) :=
  (hW.image (continuous_const.inner continuous_id)).bddAbove

lemma bddBelow_inner_image {W : Set En} (hW : IsCompact W) (η : En) :
    BddBelow ((fun x => ⟪η, x⟫_ℝ) '' W) :=
  (hW.image (continuous_const.inner continuous_id)).bddBelow

lemma inner_le_upperSupport {W : Set En} (hW : IsCompact W) (η : En) {x : En} (hx : x ∈ W) :
    ⟪η, x⟫_ℝ ≤ upperSupport η W :=
  le_csSup (bddAbove_inner_image hW η) ⟨x, hx, rfl⟩

lemma lowerSupport_le_inner {W : Set En} (hW : IsCompact W) (η : En) {x : En} (hx : x ∈ W) :
    lowerSupport η W ≤ ⟪η, x⟫_ℝ :=
  csInf_le (bddBelow_inner_image hW η) ⟨x, hx, rfl⟩

lemma dirWidth_nonneg {W : Set En} (hW : IsCompact W) (hne : W.Nonempty) (η : En) :
    0 ≤ dirWidth η W := by
  obtain ⟨x, hx⟩ := hne
  unfold dirWidth
  linarith [inner_le_upperSupport hW η hx, lowerSupport_le_inner hW η hx]

lemma inner_sub_le_dirWidth {W : Set En} (hW : IsCompact W) (η : En) {x y : En}
    (hx : x ∈ W) (hy : y ∈ W) : ⟪η, x - y⟫_ℝ ≤ dirWidth η W := by
  unfold dirWidth
  rw [inner_sub_right]
  linarith [inner_le_upperSupport hW η hx, lowerSupport_le_inner hW η hy]

lemma abs_inner_sub_le_dirWidth {W : Set En} (hW : IsCompact W) (η : En) {x y : En}
    (hx : x ∈ W) (hy : y ∈ W) : |⟪η, x - y⟫_ℝ| ≤ dirWidth η W := by
  rw [abs_le]
  refine ⟨?_, inner_sub_le_dirWidth hW η hx hy⟩
  have := inner_sub_le_dirWidth hW η hy hx
  rw [← neg_sub, inner_neg_right] at this
  linarith

lemma dirWidth_le_of_bounds {W : Set En} (hne : W.Nonempty) (η : En) {l u : ℝ}
    (h : ∀ x ∈ W, l ≤ ⟪η, x⟫_ℝ ∧ ⟪η, x⟫_ℝ ≤ u) : dirWidth η W ≤ u - l := by
  unfold dirWidth upperSupport lowerSupport
  have h1 : sSup ((fun x => ⟪η, x⟫_ℝ) '' W) ≤ u :=
    csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (h x hx).2)
  have h2 : l ≤ sInf ((fun x => ⟪η, x⟫_ℝ) '' W) :=
    le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (h x hx).1)
  linarith

lemma dirWidth_smul {W : Set En} (η : En) {c : ℝ} (hc : 0 ≤ c) :
    dirWidth (c • η) W = c * dirWidth η W := by
  have himg : (fun x => ⟪c • η, x⟫_ℝ) '' W = c • ((fun x => ⟪η, x⟫_ℝ) '' W) := by
    rw [← Set.image_smul, Set.image_image]
    congr 1
    ext x
    simp [inner_smul_left]
  unfold dirWidth upperSupport lowerSupport
  rw [himg, Real.sSup_smul_of_nonneg hc, Real.sInf_smul_of_nonneg hc, smul_eq_mul, smul_eq_mul]
  ring

lemma dirWidth_image (T : En →L[ℝ] En) (η : En) (W : Set En) :
    dirWidth η (T '' W) = dirWidth (ContinuousLinearMap.adjoint T η) W := by
  have himg : (fun x => ⟪η, x⟫_ℝ) '' (T '' W) =
      (fun x => ⟪ContinuousLinearMap.adjoint T η, x⟫_ℝ) '' W := by
    rw [Set.image_image]
    congr 1
    ext x
    simp [ContinuousLinearMap.adjoint_inner_left]
  unfold dirWidth upperSupport lowerSupport
  rw [himg]

lemma dirWidth_image_adjoint (T : En →L[ℝ] En) (η : En) (W : Set En) :
    dirWidth η (ContinuousLinearMap.adjoint T '' W) = dirWidth (T η) W := by
  rw [dirWidth_image, ContinuousLinearMap.adjoint_adjoint]

/-! ### Widths -/

lemma sphere_nonempty_of_pos (hn : 0 < n) : (sphere (0 : En) 1).Nonempty := by
  have : Nontrivial En := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  exact NormedSpace.sphere_nonempty.mpr zero_le_one

lemma width_le_dirWidth {W : Set En} (hW : IsCompact W) (hne : W.Nonempty) {η : En}
    (hη : ‖η‖ = 1) : width W ≤ dirWidth η W := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨ρ, _, rfl⟩
    exact dirWidth_nonneg hW hne ρ
  · exact ⟨η, by simpa using hη, rfl⟩

lemma le_width {W : Set En} (hn : 0 < n) {c : ℝ} (h : ∀ η : En, ‖η‖ = 1 → c ≤ dirWidth η W) :
    c ≤ width W := by
  apply le_csInf ((sphere_nonempty_of_pos hn).image _)
  rintro _ ⟨η, hη, rfl⟩
  exact h η (by simpa using hη)

lemma width_nonneg {W : Set En} (hn : 0 < n) (hW : IsCompact W) (hne : W.Nonempty) :
    0 ≤ width W :=
  le_width hn (fun η _ => dirWidth_nonneg hW hne η)

lemma mul_width_le_dirWidth {W : Set En} (hW : IsCompact W) (hne : W.Nonempty) (η : En) :
    ‖η‖ * width W ≤ dirWidth η W := by
  rcases eq_or_ne η 0 with rfl | hη
  · rw [norm_zero, zero_mul]; exact dirWidth_nonneg hW hne 0
  have hu : ‖‖η‖⁻¹ • η‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  have h1 := width_le_dirWidth hW hne hu
  have h2 : η = ‖η‖ • (‖η‖⁻¹ • η) := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hη), one_smul]
  rw [h2, dirWidth_smul _ (norm_nonneg _), ← h2]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- Generalized Lemma 3.3: dilation along a chord which is long relative to the width. -/
theorem width_dilation_ge (hn : 0 < n) {W : Set En} (hW : IsCompact W) (hne : W.Nonempty)
    {z₁ z₂ : En} (hz₁ : z₁ ∈ W) (hz₂ : z₂ ∈ W) (hz : z₁ ≠ z₂)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {θ : ℝ} (hθ : 0 < θ)
    (hw : width W ≤ θ * ‖z₁ - z₂‖) :
    width W / Real.sqrt (1 + (1 - β ^ 2) * θ ^ 2 / β ^ 2) ≤
      width (dilation β (‖z₁ - z₂‖⁻¹ • (z₁ - z₂)) '' W) := by
  set L := ‖z₁ - z₂‖ with hL
  have hLpos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  set ξ : En := L⁻¹ • (z₁ - z₂) with hξdef
  have hξ : ‖ξ‖ = 1 := by
    rw [hξdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hLpos.ne']
  set d := width W with hd
  have hd0 : 0 ≤ d := width_nonneg hn hW hne
  set s := (1 - β ^ 2) * θ ^ 2 / β ^ 2 with hs
  have hs0 : 0 ≤ s := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg _ (by positivity)
    nlinarith
  have hsq : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith)
  apply le_width hn
  intro η hη
  set D := dirWidth η (dilation β ξ '' W) with hD
  have hDeq : D = dirWidth (dilation β ξ η) W := by
    rw [hD, dirWidth_image, adjoint_dilation]
  have hD0 : 0 ≤ D := by rw [hDeq]; exact dirWidth_nonneg hW hne _
  -- first bound
  have hA : ‖dilation β ξ η‖ * d ≤ D := by rw [hDeq]; exact mul_width_le_dirWidth hW hne _
  -- second bound
  have hB : β * L * |⟪η, ξ⟫_ℝ| ≤ D := by
    rw [hDeq]
    have := abs_inner_sub_le_dirWidth hW (dilation β ξ η) hz₁ hz₂
    have hz12 : z₁ - z₂ = L • ξ := by
      rw [hξdef, smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
    rw [hz12, inner_smul_right, inner_dilation_unit β hξ, abs_mul, abs_mul,
      abs_of_pos hLpos, abs_of_pos hβ0] at this
    linarith
  set t := ⟪η, ξ⟫_ℝ ^ 2 with ht
  have hnorm : ‖dilation β ξ η‖ ^ 2 = 1 + (β ^ 2 - 1) * t := by
    rw [norm_sq_dilation_unit β hξ, hη]; ring
  have hA2 : (1 + (β ^ 2 - 1) * t) * d ^ 2 ≤ D ^ 2 := by
    rw [← hnorm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hA 2
  have hB2 : β ^ 2 * L ^ 2 * t ≤ D ^ 2 := by
    have : (β * L * |⟪η, ξ⟫_ℝ|) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
    rw [mul_pow, mul_pow, sq_abs] at this
    linarith
  have hdL : d ^ 2 ≤ θ ^ 2 * L ^ 2 := by
    have : d ^ 2 ≤ (θ * L) ^ 2 := pow_le_pow_left₀ hd0 hw 2
    linarith [mul_pow θ L 2]
  -- combine
  have key : d ^ 2 ≤ D ^ 2 * (1 + s) := by
    have hβ2 : 0 < β ^ 2 := by positivity
    have ht0 : 0 ≤ t := sq_nonneg _
    have e1 : D ^ 2 * s * β ^ 2 = D ^ 2 * (1 - β ^ 2) * θ ^ 2 := by
      rw [hs]; field_simp
    have h1b : 0 ≤ 1 - β ^ 2 := by nlinarith
    -- D^2 s ≥ (1-β^2) t d^2
    have h3 : (1 - β ^ 2) * t * d ^ 2 ≤ D ^ 2 * s := by
      have : (1 - β ^ 2) * t * d ^ 2 * β ^ 2 ≤ D ^ 2 * s * β ^ 2 := by
        rw [e1]
        have := mul_le_mul_of_nonneg_left hdL (mul_nonneg h1b (mul_nonneg ht0 hβ2.le))
        nlinarith [mul_le_mul_of_nonneg_left hB2 (mul_nonneg h1b (sq_nonneg θ))]
      exact le_of_mul_le_mul_right this hβ2
    nlinarith
  rw [div_le_iff₀ hsq]
  have : Real.sqrt (d ^ 2) ≤ Real.sqrt (D ^ 2 * (1 + s)) := Real.sqrt_le_sqrt key
  rwa [Real.sqrt_sq hd0, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD0] at this

end ShorNonsmooth.RAlgorithm


-- ===== KClass =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

namespace KRep

lemma forms_eq {P : KRep n} {f : En → ℝ} (hf : P.Forms f) {i : Fin P.m} {x : En}
    (hx : x ∈ P.D i) : f x = P.fi i x :=
  (hf.2 i i x ⟨hx, hx⟩).1

lemma exists_mem_D (P : KRep n) (x : En) : ∃ i, x ∈ P.D i := by
  have : x ∈ ⋃ i, P.D i := by rw [P.iUnion_D]; trivial
  simpa using this

lemma eventually_mem_D_imp (P : KRep n) (x : En) :
    ∀ᶠ y in 𝓝 x, ∀ i, y ∈ P.D i → x ∈ P.D i := by
  rw [Filter.eventually_all]
  intro i
  by_cases hx : x ∈ P.D i
  · exact Filter.Eventually.of_forall (fun _ _ => hx)
  · filter_upwards [(P.isClosed_D i).isOpen_compl.mem_nhds hx] with y hy h
    exact absurd h hy

lemma differentiableAt_fi (P : KRep n) {i : Fin P.m} {x : En} (hx : x ∈ P.U i) :
    DifferentiableAt ℝ (P.fi i) x :=
  ((P.contDiffOn_fi i).differentiableOn one_ne_zero).differentiableAt
    ((P.isOpen_U i).mem_nhds hx)

lemma continuousOn_gradient (P : KRep n) (i : Fin P.m) :
    ContinuousOn (gradient (P.fi i)) (P.U i) := by
  have h := (P.contDiffOn_fi i).continuousOn_fderiv_of_isOpen (P.isOpen_U i) le_rfl
  have : gradient (P.fi i) = fun x => (InnerProductSpace.toDual ℝ En).symm (fderiv ℝ (P.fi i) x) :=
    rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ En).symm.continuous.comp_continuousOn h

lemma inner_gradient (g : En → ℝ) (x v : En) :
    ⟪gradient g x, v⟫_ℝ = fderiv ℝ g x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

lemma continuous_of_forms {P : KRep n} {f : En → ℝ} (hf : P.Forms f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hfi : ∀ i, ∀ᶠ y in 𝓝 x, x ∈ P.D i → dist (P.fi i y) (P.fi i x) < ε := by
    intro i
    by_cases hx : x ∈ P.D i
    · have hc : ContinuousAt (P.fi i) x :=
        (P.differentiableAt_fi (P.D_subset_U i hx)).continuousAt
      filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with y hy _ using hy
    · exact Filter.Eventually.of_forall (fun _ h => absurd h hx)
  filter_upwards [(Filter.eventually_all.mpr hfi), P.eventually_mem_D_imp x] with y hy1 hy2
  obtain ⟨j, hj⟩ := P.exists_mem_D y
  have hxj := hy2 j hj
  rw [forms_eq hf hj, forms_eq hf hxj]
  exact hy1 j hxj

/-- Piecewise mean value inequality. -/
theorem le_of_inner_gradient_ge {P : KRep n} {f : En → ℝ} (hf : P.Forms f) {w v : En} {κ : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, w + t • v ∈ P.D i →
      κ ≤ ⟪gradient (P.fi i) (w + t • v), v⟫_ℝ) :
    f w + κ ≤ f (w + v) := by
  have hfc := continuous_of_forms hf
  set φ : ℝ → ℝ := fun t => f (w + t • v) with hφ
  have hφc : Continuous φ := hfc.comp (continuous_const.add (continuous_id.smul continuous_const))
  -- for every κ' < κ, φ t ≥ φ 0 + κ' t on [0,1]
  have main : ∀ κ' < κ, ∀ t ∈ Icc (0 : ℝ) 1, φ 0 + κ' * t ≤ φ t := by
    intro κ' hκ'
    have := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun t => -φ t)
      (f' := fun _ => -κ) (a := 0) (b := 1) hφc.neg.continuousOn ?_
      (B := fun t => -φ 0 - κ' * t) (B' := fun _ => -κ') (by simp)
      (by fun_prop) ?_ ?_
    · intro t ht
      have := this ht
      linarith
    · intro x hx r hr
      apply Filter.Eventually.frequently
      -- local analysis at y = w + x • v
      set y := w + x • v with hy
      obtain ⟨κ3, hκ3a, hκ3b⟩ := exists_between (show -r < κ by linarith)
      have hline : ∀ i, x ∈ Icc (0:ℝ) 1 → y ∈ P.D i →
          ∀ᶠ z in 𝓝[>] x, κ3 < slope (fun t => P.fi i (w + t • v)) x z := by
        intro i hxI hyi
        have hd : HasFDerivAt (P.fi i) (fderiv ℝ (P.fi i) y) y :=
          (P.differentiableAt_fi (P.D_subset_U i hyi)).hasFDerivAt
        have hl : HasDerivAt (fun t : ℝ => w + t • v) v x := by
          simpa using ((hasDerivAt_id x).smul_const v).const_add w
        have hcomp : HasDerivAt (fun t => P.fi i (w + t • v)) (fderiv ℝ (P.fi i) y v) x := by
          have := hd.comp_hasDerivAt x hl
          simpa [Function.comp_def] using this
        have hge : κ ≤ fderiv ℝ (P.fi i) y v := by
          rw [← inner_gradient]; exact h x hxI i hyi
        have ht := hcomp.tendsto_slope_zero_right
        have ht2 : Tendsto (fun z => slope (fun t => P.fi i (w + t • v)) x z) (𝓝[>] x)
            (𝓝 (fderiv ℝ (P.fi i) y v)) := by
          have := (hasDerivAt_iff_tendsto_slope.mp hcomp)
          exact this.mono_left (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))
        exact ht2.eventually (lt_mem_nhds (lt_of_lt_of_le hκ3b hge))
      have hxI : x ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hx
      have hall : ∀ᶠ z in 𝓝[>] x, ∀ i, y ∈ P.D i →
          κ3 < slope (fun t => P.fi i (w + t • v)) x z := by
        rw [Filter.eventually_all]
        intro i
        by_cases hyi : y ∈ P.D i
        · filter_upwards [hline i hxI hyi] with z hz _ using hz
        · exact Filter.Eventually.of_forall (fun _ h => absurd h hyi)
      have hloc : ∀ᶠ z in 𝓝[>] x, ∀ i, w + z • v ∈ P.D i → y ∈ P.D i := by
        have hcl : Tendsto (fun t : ℝ => w + t • v) (𝓝[>] x) (𝓝 y) :=
          ((continuous_const.add (continuous_id.smul continuous_const)).tendsto x).mono_left
            nhdsWithin_le_nhds
        exact hcl.eventually (P.eventually_mem_D_imp y)
      filter_upwards [hall, hloc, self_mem_nhdsWithin] with z hz1 hz2 hz3
      obtain ⟨j, hj⟩ := P.exists_mem_D (w + z • v)
      have hyj := hz2 j hj
      have hs := hz1 j hyj
      have hzx : 0 < z - x := sub_pos.mpr hz3
      rw [slope_def_field] at hs ⊢
      rw [lt_div_iff₀ hzx] at hs
      rw [div_lt_iff₀ hzx]
      simp only [hφ]
      rw [forms_eq hf hj, forms_eq hf hyj]
      nlinarith
    · intro x _
      have h2 : HasDerivAt (fun t => -φ 0 - κ' * t) (-κ') x := by
        simpa using ((hasDerivAt_id x).const_mul κ').const_sub (-φ 0)
      exact h2.hasDerivWithinAt
    · intro x _ _
      show -κ < -κ'
      linarith
  by_contra hcon
  push Not at hcon
  have h1 := main (κ - (f w + κ - f (w + v)) / 2) (by linarith) 1 ⟨zero_le_one, le_rfl⟩
  simp only [hφ, zero_smul, add_zero, one_smul, mul_one] at h1
  linarith

end KRep

end ShorNonsmooth.RAlgorithm


-- ===== Slab =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

lemma exists_inner_eq_one_of_linearIndependent {s : Set En}
    (hli : LinearIndependent ℝ ((↑) : s → En)) :
    ∃ ρ : En, ∀ g ∈ s, ⟪ρ, g⟫_ℝ = 1 := by
  classical
  have hs : LinearIndepOn ℝ id s := hli
  let b := Module.Basis.extend hs
  let φ : En →ₗ[ℝ] ℝ := b.constr ℝ (fun i => if (i : En) ∈ s then (1 : ℝ) else 0)
  refine ⟨(InnerProductSpace.toDual ℝ En).symm (LinearMap.toContinuousLinearMap φ), ?_⟩
  intro g hg
  rw [InnerProductSpace.toDual_symm_apply]
  have hgs : g ∈ hs.extend (subset_univ s) := hs.subset_extend _ hg
  have hb : b ⟨g, hgs⟩ = g := by simp [b]
  show φ g = 1
  rw [← hb]
  simp only [φ]
  rw [Module.Basis.constr_basis]
  simp [hg]


/-- Slab structure of the almost-gradients near a point with linearly independent `G_f`. -/
theorem slab_of_linearIndependent (P : KRep n) {p : En}
    (hp : LinearIndependent ℝ ((↑) : P.Gf p → En)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ : En, ‖ρ‖ = 1 ∧ ∃ e > 0, ∃ s > 0, ∃ M : ℝ, ∀ y ∈ ball p s, ∀ i, y ∈ P.D i →
      e ≤ ⟪ρ, gradient (P.fi i) y⟫_ℝ ∧ ⟪ρ, gradient (P.fi i) y⟫_ℝ ≤ (1 + θ) * e ∧
        ‖gradient (P.fi i) y‖ ≤ M := by
  obtain ⟨ρ0, hρ0⟩ := exists_inner_eq_one_of_linearIndependent hp
  obtain ⟨i0, hi0⟩ := P.exists_mem_D p
  have hg0 : gradient (P.fi i0) p ∈ P.Gf p := ⟨i0, hi0, rfl⟩
  have hρ0ne : ρ0 ≠ 0 := by
    intro h
    have := hρ0 _ hg0
    rw [h, inner_zero_left] at this
    exact zero_ne_one this
  have hN : 0 < ‖ρ0‖ := norm_pos_iff.mpr hρ0ne
  set e0 := ‖ρ0‖⁻¹ with he0
  have he0pos : 0 < e0 := inv_pos.mpr hN
  set ρ := ‖ρ0‖⁻¹ • ρ0 with hρ
  have hρn : ‖ρ‖ = 1 := by
    rw [hρ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  have hρg : ∀ g ∈ P.Gf p, ⟪ρ, g⟫_ℝ = e0 := by
    intro g hg
    rw [hρ, inner_smul_left, hρ0 g hg]
    simp [he0]
  set η := θ * e0 / (2 + θ) with hη
  have hηpos : 0 < η := by positivity
  have hev : ∀ᶠ y in 𝓝 p, ∀ i, (p ∈ P.D i → ‖gradient (P.fi i) y - gradient (P.fi i) p‖ < η) ∧
      (y ∈ P.D i → p ∈ P.D i) := by
    have h1 : ∀ᶠ y in 𝓝 p, ∀ i,
        (p ∈ P.D i → ‖gradient (P.fi i) y - gradient (P.fi i) p‖ < η) := by
      rw [Filter.eventually_all]
      intro i
      by_cases hpi : p ∈ P.D i
      · have hc : ContinuousAt (gradient (P.fi i)) p :=
          (P.continuousOn_gradient i).continuousAt
            ((P.isOpen_U i).mem_nhds (P.D_subset_U i hpi))
        have := Metric.tendsto_nhds.mp hc η hηpos
        filter_upwards [this] with y hy _
        rw [← dist_eq_norm]; exact hy
      · exact Filter.Eventually.of_forall (fun _ h => absurd h hpi)
    filter_upwards [h1, P.eventually_mem_D_imp p] with y hy1 hy2 i
    exact ⟨hy1 i, hy2 i⟩
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨ρ, hρn, e0 - η, ?_, s, hs, (∑ i, ‖gradient (P.fi i) p‖) + η, ?_⟩
  · rw [hη]
    have : θ * e0 / (2 + θ) < e0 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  intro y hy i hyi
  have hpi := (hball y hy i).2 hyi
  have hclose := (hball y hy i).1 hpi
  have hgp : ⟪ρ, gradient (P.fi i) p⟫_ℝ = e0 := hρg _ ⟨i, hpi, rfl⟩
  have hdiff : |⟪ρ, gradient (P.fi i) y⟫_ℝ - e0| ≤ ‖gradient (P.fi i) y - gradient (P.fi i) p‖ := by
    rw [← hgp, ← inner_sub_right]
    calc |⟪ρ, gradient (P.fi i) y - gradient (P.fi i) p⟫_ℝ|
        ≤ ‖ρ‖ * ‖gradient (P.fi i) y - gradient (P.fi i) p‖ := abs_real_inner_le_norm _ _
      _ = _ := by rw [hρn, one_mul]
  rw [abs_le] at hdiff
  refine ⟨by linarith, ?_, ?_⟩
  · have : e0 + η ≤ (1 + θ) * (e0 - η) := by
      rw [hη]
      have h2 : (0:ℝ) < 2 + θ := by linarith
      rw [show (1 + θ) * (e0 - θ * e0 / (2 + θ)) = e0 + θ * e0 / (2 + θ) by
        field_simp; ring]
    linarith
  · have h1 : ‖gradient (P.fi i) y‖ ≤ ‖gradient (P.fi i) p‖ + η := by
      have := norm_le_norm_add_norm_sub' (gradient (P.fi i) y) (gradient (P.fi i) p)
      linarith
    have h2 : ‖gradient (P.fi i) p‖ ≤ ∑ j, ‖gradient (P.fi j) p‖ :=
      Finset.single_le_sum (f := fun j => ‖gradient (P.fi j) p‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ i)
    linarith

end ShorNonsmooth.RAlgorithm


-- ===== Det =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

lemma det_dilation (β : ℝ) {ξ : En} (hξ : ‖ξ‖ = 1) :
    LinearMap.det (dilation β ξ : En →ₗ[ℝ] En) = β := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b (dilation β ξ : En →ₗ[ℝ] En) =
      1 + Matrix.replicateCol Unit (fun i => (β - 1) * ξ i) *
        Matrix.replicateRow Unit (fun j => ξ j) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [b, dilation, Matrix.one_apply]
    rw [Matrix.mul_apply]
    simp [EuclideanSpace.inner_single_right]
    ring
  rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have : ∑ i, ξ i * ξ i = 1 := by
    have h := EuclideanSpace.norm_sq_eq ξ
    rw [hξ] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    simpa [sq] using h.symm
  simp only [dotProduct]
  rw [show ∑ i, ξ i * ((β - 1) * ξ i) = (β - 1) * ∑ i, ξ i * ξ i by
    rw [Finset.mul_sum]; congr 1; ext i; ring, this]
  ring


lemma bijective_of_det_ne_zero {B : En →L[ℝ] En} (hB : LinearMap.det (B : En →ₗ[ℝ] En) ≠ 0) :
    Function.Bijective B := by
  have h := (LinearMap.isUnit_iff_isUnit_det (B : En →ₗ[ℝ] En)).mpr (isUnit_iff_ne_zero.mpr hB)
  exact (Module.End.isUnit_iff _).mp h

/-- The least stretch `min_{‖η‖=1} ‖Bη‖` of an operator. -/
noncomputable def sigmaMin (B : En →L[ℝ] En) : ℝ :=
  sInf ((fun η => ‖B η‖) '' sphere (0 : En) 1)

lemma sigmaMin_le (B : En →L[ℝ] En) {η : En} (hη : ‖η‖ = 1) : sigmaMin B ≤ ‖B η‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨η, by simpa using hη, rfl⟩

lemma sigmaMin_nonneg (hn : 0 < n) (B : En →L[ℝ] En) : 0 ≤ sigmaMin B :=
  le_csInf ((sphere_nonempty_of_pos hn).image _) (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

lemma sigmaMin_mul_norm_le (B : En →L[ℝ] En) (x : En) : sigmaMin B * ‖x‖ ≤ ‖B x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hN : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  have := sigmaMin_le B hu
  rw [map_smul, norm_smul, norm_inv, norm_norm] at this
  rw [le_inv_mul_iff₀ hN] at this
  linarith

lemma sigmaMin_pos (hn : 0 < n) {B : En →L[ℝ] En} (hB : LinearMap.det (B : En →ₗ[ℝ] En) ≠ 0) :
    0 < sigmaMin B := by
  have hc : IsCompact ((fun η => ‖B η‖) '' sphere (0 : En) 1) :=
    (isCompact_sphere 0 1).image (B.continuous.norm)
  have hmem := hc.sInf_mem ((sphere_nonempty_of_pos hn).image _)
  obtain ⟨η, hη, heq⟩ := hmem
  unfold sigmaMin
  rw [← heq]
  apply norm_pos_iff.mpr
  intro h0
  have : η = 0 := (bijective_of_det_ne_zero hB).1 (by rw [h0, map_zero])
  rw [this] at hη
  simp at hη

lemma sigmaMin_pow_le_det (hn : 0 < n) (B : En →L[ℝ] En) :
    sigmaMin B ^ n ≤ |LinearMap.det (B : En →ₗ[ℝ] En)| := by
  set σ := sigmaMin B with hσ
  have hσ0 : 0 ≤ σ := sigmaMin_nonneg hn B
  rcases hσ0.lt_or_eq with hpos | hzero
  swap
  · rw [← hzero, zero_pow hn.ne']; exact abs_nonneg _
  have hinj : Function.Injective B := by
    intro x y hxy
    have h := sigmaMin_mul_norm_le B (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    have : ‖x - y‖ ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective (f := (B : En →ₗ[ℝ] En))).mp hinj
  have hsub : closedBall (0 : En) σ ⊆ B '' closedBall 0 1 := by
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hy ⊢
    have := sigmaMin_mul_norm_le B x
    by_contra hc; push Not at hc; nlinarith
  have hvol := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [MeasureTheory.Measure.addHaar_image_continuousLinearMap,
    MeasureTheory.Measure.addHaar_closedBall _ _ hσ0,
    MeasureTheory.Measure.addHaar_closedBall _ _ zero_le_one, finrank_euclideanSpace_fin,
    one_pow, ENNReal.ofReal_one, one_mul] at hvol
  have hV0 : MeasureTheory.volume (ball (0 : En) 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ zero_lt_one).ne'
  have hVt : MeasureTheory.volume (ball (0 : En) 1) ≠ ⊤ := (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)).ne
  have := (ENNReal.mul_le_mul_iff_left hV0 hVt).mp hvol
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp this

/-- The width of `B* W` is comparable to `σ_min(B)`. -/
lemma width_adjoint_image_ge (hn : 0 < n) {W : Set En} (hW : IsCompact W) (hne : W.Nonempty)
    (B : En →L[ℝ] En) : sigmaMin B * width W ≤ width (ContinuousLinearMap.adjoint B '' W) := by
  apply le_width hn
  intro η hη
  rw [dirWidth_image_adjoint]
  calc sigmaMin B * width W ≤ ‖B η‖ * width W :=
        mul_le_mul_of_nonneg_right (sigmaMin_le B hη) (width_nonneg hn hW hne)
    _ ≤ dirWidth (B η) W := mul_width_le_dirWidth hW hne _

lemma dirWidth_le_of_subset_closedBall {W : Set En} (hne : W.Nonempty) {M : ℝ}
    (hWM : W ⊆ closedBall 0 M) (ρ : En) : dirWidth ρ W ≤ 2 * M * ‖ρ‖ := by
  have := dirWidth_le_of_bounds hne ρ (l := -(M * ‖ρ‖)) (u := M * ‖ρ‖) (by
    intro x hx
    have hx' : ‖x‖ ≤ M := by simpa using hWM hx
    have h1 := abs_real_inner_le_norm ρ x
    rw [abs_le] at h1
    constructor <;> nlinarith [norm_nonneg ρ])
  linarith

lemma width_adjoint_image_le (hn : 0 < n) {W : Set En} (hW : IsCompact W) (hne : W.Nonempty)
    {M : ℝ} (hM : 0 < M) (hWM : W ⊆ closedBall 0 M) (B : En →L[ℝ] En) :
    width (ContinuousLinearMap.adjoint B '' W) ≤ 2 * M * sigmaMin B := by
  have hc : IsCompact (ContinuousLinearMap.adjoint B '' W) :=
    hW.image (ContinuousLinearMap.adjoint B).continuous
  have hne' := hne.image (ContinuousLinearMap.adjoint B)
  have : width (ContinuousLinearMap.adjoint B '' W) / (2 * M) ≤ sigmaMin B := by
    apply le_csInf ((sphere_nonempty_of_pos hn).image _)
    rintro _ ⟨η, hη, rfl⟩
    have hη' : ‖η‖ = 1 := by simpa using hη
    have h1 := width_le_dirWidth hc hne' hη'
    rw [dirWidth_image_adjoint] at h1
    have h2 := dirWidth_le_of_subset_closedBall hne hWM (B η)
    rw [div_le_iff₀ (by positivity)]
    linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at this

end ShorNonsmooth.RAlgorithm


-- ===== Run =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

lemma norm_unitDir {v : En} (hv : v ≠ 0) : ‖unitDir v‖ = 1 := by
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

namespace IsRun

variable {P : KRep n} {f : EuclideanSpace ℝ (Fin n) → ℝ} {α μ : ℝ}
  {x gt g : ℕ → EuclideanSpace ℝ (Fin n)}
  {B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {h : ℕ → ℝ}

lemma adjoint_B_succ (hr : IsRun P f α μ x gt g B h) (k : ℕ) :
    ContinuousLinearMap.adjoint (B (k + 1)) =
      (dilation (1 / α) (unitDir (ContinuousLinearMap.adjoint (B k) (g k) - gt k))).comp
        (ContinuousLinearMap.adjoint (B k)) := by
  rw [hr.B_succ k, ContinuousLinearMap.adjoint_comp, adjoint_dilation]

lemma gt_succ_eq (hr : IsRun P f α μ x gt g B h) (k : ℕ) :
    gt (k + 1) = ContinuousLinearMap.adjoint (B (k + 1)) (g k) := by
  rw [hr.adjoint_B_succ k, hr.gt_succ k]
  rfl

lemma det_B (hr : IsRun P f α μ x gt g B h) (k : ℕ) :
    LinearMap.det (B k : En →ₗ[ℝ] En) = (1 / α) ^ k * LinearMap.det (B 0 : En →ₗ[ℝ] En) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hr.B_succ k]
    have hc : ∀ (A C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        ((A.comp C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
          (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := fun _ _ => rfl
    rw [hc, LinearMap.det_comp, det_dilation _ (norm_unitDir (hr.r_ne_zero k)), ih]
    ring

lemma det_B_zero_ne (hr : IsRun P f α μ x gt g B h) :
    LinearMap.det (B 0 : En →ₗ[ℝ] En) ≠ 0 := by
  have h1 : IsUnit (B 0 : En →ₗ[ℝ] En) :=
    hr.isUnit_B_zero.map (ContinuousLinearMap.toLinearMapRingHom)
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp h1).ne_zero

lemma det_B_ne (hr : IsRun P f α μ x gt g B h) (hα : 0 < α) (k : ℕ) :
    LinearMap.det (B k : En →ₗ[ℝ] En) ≠ 0 := by
  rw [hr.det_B k]
  exact mul_ne_zero (pow_ne_zero _ (by positivity)) hr.det_B_zero_ne

lemma f_succ_le (hr : IsRun P f α μ x gt g B h) (k : ℕ) : f (x (k + 1)) ≤ f (x k) := by
  have h0 := hr.h_nonneg k
  have := hr.antitoneOn_step k ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [zero_smul, sub_zero] at this
  rwa [← hr.x_succ k] at this

lemma f_le_f_zero (hr : IsRun P f α μ x gt g B h) (k : ℕ) : f (x k) ≤ f (x 0) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (hr.f_succ_le k).trans ih

lemma f_antitone (hr : IsRun P f α μ x gt g B h) : Antitone (fun k => f (x k)) :=
  antitone_nat_of_succ_le hr.f_succ_le

end IsRun

end ShorNonsmooth.RAlgorithm


-- ===== Step =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

theorem step_width (hn : 0 < n) {P : KRep n} {f : En → ℝ} {α : ℝ} (hα : 1 < α)
    {x gt g : ℕ → En} {B : ℕ → En →L[ℝ] En} {h : ℕ → ℝ}
    (hr : IsRun P f α 0 x gt g B h) (k : ℕ) {W : Set En} (hW : IsCompact W)
    (hne : W.Nonempty) {ρ : En} (hρ : ‖ρ‖ = 1) {e θ : ℝ} (he : 0 < e) (hθ : 0 < θ)
    (hslab : ∀ w ∈ W, e ≤ ⟪ρ, w⟫_ℝ ∧ ⟪ρ, w⟫_ℝ ≤ (1 + θ) * e)
    (hg1 : g (k + 1) ∈ W) (hg0 : g k ∈ W) :
    width (ContinuousLinearMap.adjoint (B (k + 1)) '' W) /
        Real.sqrt (1 + (1 - (1 / α) ^ 2) * θ ^ 2 / (1 / α) ^ 2) ≤
      width (ContinuousLinearMap.adjoint (B (k + 2)) '' W) := by
  have hα0 : 0 < α := by linarith
  set C := ContinuousLinearMap.adjoint (B (k + 1)) with hC
  set a := C (g (k + 1)) with ha
  set b := gt (k + 1) with hb
  have hbC : b = C (g k) := hr.gt_succ_eq k
  have hab : ⟪a, b⟫_ℝ ≤ 0 := by
    have := hr.g_angle (k + 1)
    simpa using this
  have hne_ab : a - b ≠ 0 := hr.r_ne_zero (k + 1)
  have hz : a ≠ b := sub_ne_zero.mp hne_ab
  have hbij := bijective_of_det_ne_zero (hr.det_B_ne hα0 (k + 1))
  obtain ⟨u, hu⟩ := hbij.2 ρ
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    rw [← hu, norm_zero] at hρ
    exact zero_ne_one hρ
  have hN : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set η := ‖u‖⁻¹ • u with hη
  have hηn : ‖η‖ = 1 := by
    rw [hη, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  have hBη : B (k + 1) η = ‖u‖⁻¹ • ρ := by rw [hη, map_smul, hu]
  have hWC : IsCompact (C '' W) := hW.image C.continuous
  have hneC : (C '' W).Nonempty := hne.image C
  have hdir : dirWidth η (C '' W) ≤ ‖u‖⁻¹ * (θ * e) := by
    rw [hC, dirWidth_image_adjoint, hBη, dirWidth_smul _ (inv_nonneg.mpr (norm_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
    have := dirWidth_le_of_bounds hne ρ hslab
    linarith
  have hanorm : ‖u‖⁻¹ * e ≤ ‖a‖ := by
    have h1 : ⟪η, a⟫_ℝ = ‖u‖⁻¹ * ⟪ρ, g (k + 1)⟫_ℝ := by
      rw [ha, hC, ContinuousLinearMap.adjoint_inner_right, hBη, inner_smul_left]
      simp
    have h2 : ⟪η, a⟫_ℝ ≤ ‖a‖ := by
      have := real_inner_le_norm η a
      rwa [hηn, one_mul] at this
    have h3 := (hslab _ hg1).1
    have h4 : ‖u‖⁻¹ * e ≤ ‖u‖⁻¹ * ⟪ρ, g (k + 1)⟫_ℝ :=
      mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (norm_nonneg _))
    linarith
  have hab2 : ‖a‖ ≤ ‖a - b‖ := by
    have h1 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
    have h2 : ‖a‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by nlinarith [sq_nonneg ‖b‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hwidth : width (C '' W) ≤ θ * ‖a - b‖ := by
    have h1 := width_le_dirWidth hWC hneC hηn
    have h2 : ‖u‖⁻¹ * (θ * e) ≤ θ * ‖a - b‖ := by
      have : ‖u‖⁻¹ * (θ * e) = θ * (‖u‖⁻¹ * e) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hanorm.trans hab2) hθ.le
    linarith
  have hamem : a ∈ C '' W := ⟨_, hg1, rfl⟩
  have hbmem : b ∈ C '' W := ⟨_, hg0, hbC.symm⟩
  have key := width_dilation_ge hn hWC hneC hamem hbmem hz (β := 1 / α) (by positivity)
    (by rw [div_le_one hα0]; exact hα.le) hθ hwidth
  have himg : ContinuousLinearMap.adjoint (B (k + 2)) '' W =
      dilation (1 / α) (‖a - b‖⁻¹ • (a - b)) '' (C '' W) := by
    rw [show k + 2 = (k + 1) + 1 by ring, hr.adjoint_B_succ (k + 1), Set.image_image]
    rfl
  rw [himg]
  exact key

end ShorNonsmooth.RAlgorithm


-- ===== Core =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

lemma width_ge_of_closedBall_subset (hn : 0 < n) {W : Set En} (hW : IsCompact W) {c : En}
    {r : ℝ} (hr : 0 ≤ r) (h : closedBall c r ⊆ W) : 2 * r ≤ width W := by
  apply le_width hn
  intro η hη
  have h1 : c + r • η ∈ W := h (by simp [norm_smul, hη, abs_of_nonneg hr])
  have h2 : c - r • η ∈ W := h (by simp [norm_smul, hη, abs_of_nonneg hr])
  have := inner_sub_le_dirWidth hW η h1 h2
  rw [show c + r • η - (c - r • η) = (2 * r) • η by module, inner_smul_right,
    real_inner_self_eq_norm_sq, hη] at this
  linarith

lemma exists_pos_le_finset {ι : Type*} (t : Finset ι) (F : ι → ℝ) (hF : ∀ y ∈ t, 0 < F y) :
    ∃ ω > 0, ∀ y ∈ t, ω ≤ F y := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a t ha ih =>
    obtain ⟨ω, hω, hle⟩ := ih (fun y hy => hF y (Finset.mem_insert_of_mem hy))
    refine ⟨min (F a) ω, lt_min (hF a (Finset.mem_insert_self a t)) hω, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle y hy)


lemma close_of_ratio {d A lam0 L Mb ω σ V Ψ : ℝ} (hω : 0 < ω) (hMb : 0 < Mb)
    (hσ : 0 < σ) (hL : L = Real.log (2 * Mb / ω)) (hAL : L < A * (lam0 / 4))
    (hΨ : Ψ = Real.exp (-A * d) * V) (hV : V ≤ 2 * Mb * σ)
    (hlo : Real.exp (-A * (lam0 / 4)) * (σ * ω) ≤ Ψ) (hA : 0 < A) : d < lam0 / 2 := by
  by_contra hcon
  push Not at hcon
  have h1 : Real.exp (-A * d) < Real.exp (-A * (lam0 / 4) - L) := by
    apply Real.exp_lt_exp.mpr
    have : A * (lam0 / 2) ≤ A * d := mul_le_mul_of_nonneg_left hcon hA.le
    linarith
  rw [Real.exp_sub, hL, Real.exp_log (by positivity)] at h1
  have h2 : Real.exp (-A * d) * (2 * Mb) < Real.exp (-A * (lam0 / 4)) * ω := by
    rw [lt_div_iff₀ (by positivity)] at h1
    have := mul_lt_mul_of_pos_right h1 hω
    rwa [mul_assoc, div_mul_cancel₀ _ hω.ne'] at this
  have h3 : Ψ ≤ Real.exp (-A * d) * (2 * Mb * σ) := by
    rw [hΨ]; exact mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le
  have h4 : Real.exp (-A * d) * (2 * Mb * σ) < Real.exp (-A * (lam0 / 4)) * (σ * ω) := by
    have := mul_lt_mul_of_pos_right h2 hσ
    linarith
  linarith

lemma geom_contra {r0 α C Ψ1 : ℝ} {n : ℕ} (hα : 0 < α) (hgrow : 1 < r0 ^ n * α)
    (hΨ1 : 0 < Ψ1) (h : ∀ j : ℕ, (r0 ^ j * Ψ1) ^ n ≤ C * (1 / α) ^ j) : False := by
  have hT := tendsto_pow_atTop_atTop_of_one_lt hgrow
  have hΨn : 0 < Ψ1 ^ n := pow_pos hΨ1 n
  obtain ⟨j, hj⟩ := (hT.eventually (eventually_gt_atTop (C / Ψ1 ^ n))).exists
  have hj2 := h j
  rw [div_lt_iff₀ hΨn] at hj
  have hαj : 0 < α ^ j := pow_pos hα j
  have e1 : (r0 ^ j * Ψ1) ^ n * α ^ j = (r0 ^ n * α) ^ j * Ψ1 ^ n := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j n]; ring
  have e2 : C * (1 / α) ^ j * α ^ j = C := by
    rw [mul_assoc, ← mul_pow, one_div_mul_cancel hα.ne', one_pow, mul_one]
  have := mul_le_mul_of_nonneg_right hj2 hαj.le
  rw [e1, e2] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- Core: the iterates of the `r(α)`-algorithm cannot eventually stay in a compact set of points
with linearly independent almost-gradients. -/
theorem core' (hn : 0 < n) (P : KRep n) {f : En → ℝ} {α : ℝ} (hα : 1 < α)
    {x gt g : ℕ → En} {B : ℕ → En →L[ℝ] En} {h : ℕ → ℝ}
    (hr : IsRun P f α 0 x gt g B h)
    (hstep : Tendsto (fun k => ‖x (k + 1) - x k‖) atTop (𝓝 0))
    {Q : Set En} (hQ : IsCompact Q)
    (hreg : ∀ p ∈ Q, LinearIndependent ℝ ((↑) : P.Gf p → En))
    (hnear : ∀ δ > 0, ∀ᶠ k in atTop, ∃ q ∈ Q, dist (x k) q < δ) : False := by
  have hα0 : 0 < α := by linarith
  -- the rate constants
  set a1 : ℝ := α ^ ((n : ℝ)⁻¹) with ha1def
  have ha1 : 1 < a1 := Real.one_lt_rpow hα (by positivity)
  have ha1n : a1 ^ n = α := Real.rpow_inv_natCast_pow hα0.le hn.ne'
  set q0 : ℝ := (1 + a1) / 2 with hq0def
  have hq01 : 1 < q0 := by rw [hq0def]; linarith
  have hq0a : q0 < a1 := by rw [hq0def]; linarith
  have hα2 : 0 < α ^ 2 - 1 := by nlinarith
  set θ : ℝ := Real.sqrt ((q0 ^ 2 - 1) / (α ^ 2 - 1)) with hθdef
  have hθ : 0 < θ := Real.sqrt_pos.mpr (div_pos (by nlinarith) hα2)
  have hq : Real.sqrt (1 + (1 - (1 / α) ^ 2) * θ ^ 2 / (1 / α) ^ 2) = q0 := by
    have hθ2 : θ ^ 2 = (q0 ^ 2 - 1) / (α ^ 2 - 1) :=
      Real.sq_sqrt (div_nonneg (by nlinarith) hα2.le)
    have : 1 + (1 - (1 / α) ^ 2) * θ ^ 2 / (1 / α) ^ 2 = q0 ^ 2 := by
      rw [hθ2]; field_simp; ring
    rw [this, Real.sqrt_sq (by linarith)]
  -- slab data on `Q`
  have hslab := fun p (hp : p ∈ Q) => slab_of_linearIndependent P (hreg p hp) hθ
  choose! ρ hρ e he s hs M hM using hslab
  obtain ⟨lam0, hlam0, hleb⟩ := lebesgue_number_lemma_of_metric hQ
    (c := fun p : Q => ball (p : En) (s p)) (fun _ => isOpen_ball) (by
      intro y hy
      simp only [mem_iUnion]
      exact ⟨⟨y, hy⟩, mem_ball_self (hs y hy)⟩)
  have hdata : ∀ y ∈ Q, ∃ ρ' : En, ‖ρ'‖ = 1 ∧ ∃ e' > 0, ∃ M' : ℝ, ∀ z ∈ ball y lam0, ∀ i,
      z ∈ P.D i → e' ≤ ⟪ρ', gradient (P.fi i) z⟫_ℝ ∧
        ⟪ρ', gradient (P.fi i) z⟫_ℝ ≤ (1 + θ) * e' ∧ ‖gradient (P.fi i) z‖ ≤ M' := by
    intro y hy
    obtain ⟨⟨p, hp⟩, hsub⟩ := hleb y hy
    exact ⟨ρ p, hρ p hp, e p, he p hp, M p, fun z hz => hM p hp z (hsub hz)⟩
  clear hleb
  choose! ρ' hρ' e' he' M' hM' using hdata
  obtain ⟨t, htQ, hcover⟩ := hQ.elim_nhds_subcover (fun y => ball y (lam0 / 8))
    (fun y _ => ball_mem_nhds y (by positivity))
  -- uniform constants
  set Mb : ℝ := ∑ y ∈ t, (|M' y| + (1 + θ) * e' y) + 1 with hMb
  have hMb_ge : ∀ y ∈ t, |M' y| + (1 + θ) * e' y ≤ Mb - 1 := by
    intro y hy
    have := Finset.single_le_sum (f := fun y => |M' y| + (1 + θ) * e' y)
      (fun z hz => by have := he' z (htQ z hz); positivity) hy
    linarith
  have hMb1 : 1 ≤ Mb := by
    have : 0 ≤ ∑ y ∈ t, (|M' y| + (1 + θ) * e' y) :=
      Finset.sum_nonneg (fun z hz => by have := he' z (htQ z hz); positivity)
    linarith
  obtain ⟨ω0, hω0, hω0le⟩ := exists_pos_le_finset t (fun y => θ * e' y)
    (fun y hy => mul_pos hθ (he' y (htQ y hy)))
  set ω : ℝ := min ω0 1 with hωdef
  have hω : 0 < ω := lt_min hω0 one_pos
  have hω1 : ω ≤ 1 := min_le_right _ _
  have hωle : ∀ y ∈ t, ω ≤ θ * e' y := fun y hy => (min_le_left _ _).trans (hω0le y hy)
  -- the sets `W y`
  set W : En → Set En := fun y => {w | e' y ≤ ⟪ρ' y, w⟫_ℝ ∧ ⟪ρ' y, w⟫_ℝ ≤ (1 + θ) * e' y ∧
    ‖w‖ ≤ Mb} with hWdef
  have hWball : ∀ y, W y ⊆ closedBall 0 Mb := fun y w hw => by simpa using hw.2.2
  have hWc : ∀ y, IsCompact (W y) := by
    intro y
    apply (isCompact_closedBall (0 : En) Mb).of_isClosed_subset _ (hWball y)
    have hc : Continuous (fun w : En => ⟪ρ' y, w⟫_ℝ) := continuous_const.inner continuous_id
    exact (isClosed_le continuous_const hc).inter
      ((isClosed_le hc continuous_const).inter (isClosed_le continuous_norm continuous_const))
  have hWball' : ∀ y ∈ t, closedBall (((1 + θ / 2) * e' y) • ρ' y) (θ * e' y / 2) ⊆ W y := by
    intro y hy w hw
    have hey := he' y (htQ y hy)
    have hρy := hρ' y (htQ y hy)
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : |⟪ρ' y, w - ((1 + θ / 2) * e' y) • ρ' y⟫_ℝ| ≤ θ * e' y / 2 := by
      calc _ ≤ ‖ρ' y‖ * ‖w - ((1 + θ / 2) * e' y) • ρ' y‖ := abs_real_inner_le_norm _ _
        _ ≤ _ := by rw [hρy, one_mul]; exact hw
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hρy, abs_le] at h1
    have h2 : ‖w‖ ≤ (1 + θ) * e' y := by
      have := norm_le_norm_add_norm_sub' w (((1 + θ / 2) * e' y) • ρ' y)
      rw [norm_smul, hρy, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
      linarith
    have h3 := hMb_ge y hy
    refine ⟨by nlinarith, by nlinarith, by linarith [abs_nonneg (M' y)]⟩
  have hWne : ∀ y ∈ t, (W y).Nonempty := fun y hy =>
    ⟨_, hWball' y hy (mem_closedBall_self (by have := he' y (htQ y hy); positivity))⟩
  have hWwidth : ∀ y ∈ t, ω ≤ width (W y) := by
    intro y hy
    have := width_ge_of_closedBall_subset hn (hWc y)
      (by have := he' y (htQ y hy); positivity) (hWball' y hy)
    linarith [hωle y hy]
  have hgW : ∀ y ∈ t, ∀ k, x k ∈ ball y lam0 → g k ∈ W y := by
    intro y hy k hk
    obtain ⟨i, hi, hgi⟩ := hr.g_mem k
    obtain ⟨h1, h2, h3⟩ := hM' y (htQ y hy) (x k) hk i hi
    rw [hgi]
    have hp1 : (0:ℝ) < 1 + θ := by linarith
    have hp2 := mul_pos hp1 (he' y (htQ y hy))
    exact ⟨h1, h2, h3.trans (by linarith [hMb_ge y hy, le_abs_self (M' y)])⟩
  have hslabW : ∀ y ∈ t, ∀ w ∈ W y, e' y ≤ ⟪ρ' y, w⟫_ℝ ∧ ⟪ρ' y, w⟫_ℝ ≤ (1 + θ) * e' y :=
    fun y _ w hw => ⟨hw.1, hw.2.1⟩
  -- σ and V
  set σ : ℕ → ℝ := fun k => sigmaMin (B k) with hσdef
  have hσpos : ∀ k, 0 < σ k := fun k => sigmaMin_pos hn (hr.det_B_ne hα0 k)
  set V : En → ℕ → ℝ := fun y k => width (ContinuousLinearMap.adjoint (B k) '' W y) with hVdef
  have hVlo : ∀ y ∈ t, ∀ k, σ k * ω ≤ V y k := by
    intro y hy k
    have := width_adjoint_image_ge hn (hWc y) (hWne y hy) (B k)
    exact (mul_le_mul_of_nonneg_left (hWwidth y hy) (hσpos k).le).trans this
  have hVhi : ∀ y ∈ t, ∀ k, V y k ≤ 2 * Mb * σ k := fun y hy k =>
    width_adjoint_image_le hn (hWc y) (hWne y hy) (by linarith) (hWball y) (B k)
  -- nonemptiness of `t`
  have htne : t.Nonempty := by
    obtain ⟨k, q, hq, _⟩ := (hnear (lam0 / 8) (by positivity)).exists
    have := hcover hq
    simp only [mem_iUnion] at this
    obtain ⟨y, hy, _⟩ := this
    exact ⟨y, hy⟩
  -- weights and the potential
  set L : ℝ := Real.log (2 * Mb / ω) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hω]; linarith)
  set A : ℝ := 4 * L / lam0 + 1 with hAdef
  have hA : 0 < A := by positivity
  have hAL : L < A * (lam0 / 4) := by
    rw [hAdef]
    have : 4 * L / lam0 * (lam0 / 4) = L := by field_simp
    nlinarith
  set τ : ℝ := min (lam0 / 4) (Real.log (a1 / q0) / (2 * A)) with hτdef
  have hlogq : 0 < Real.log (a1 / q0) := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτlam : τ ≤ lam0 / 4 := min_le_left _ _
  set r0 : ℝ := Real.exp (-A * τ) / q0 with hr0def
  have hr0a : 1 < r0 * a1 := by
    have h1 : -Real.log (a1 / q0) < -A * τ := by
      have : A * τ ≤ Real.log (a1 / q0) / 2 := by
        have := min_le_right (lam0 / 4) (Real.log (a1 / q0) / (2 * A))
        rw [← hτdef] at this
        calc A * τ ≤ A * (Real.log (a1 / q0) / (2 * A)) := mul_le_mul_of_nonneg_left this hA.le
          _ = _ := by field_simp
      linarith
    have h2 : Real.exp (-Real.log (a1 / q0)) < Real.exp (-A * τ) := Real.exp_lt_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
    rw [hr0def, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    rw [div_lt_iff₀ (by linarith)] at h2
    linarith
  set wt : En → En → ℝ := fun y z => Real.exp (-A * ‖z - y‖) with hwtdef
  set Ψ : ℕ → ℝ := fun k => t.sup' htne (fun y => wt y (x k) * V y k) with hΨdef
  -- the time from which everything holds
  have hev : ∀ᶠ k in atTop, (∃ q ∈ Q, dist (x k) q < lam0 / 8) ∧ ‖x (k + 1) - x k‖ < τ := by
    have := (tendsto_order.mp hstep).2 τ hτ
    filter_upwards [hnear (lam0 / 8) (by positivity), this] with k hk1 hk2 using ⟨hk1, hk2⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  -- lower bound of the potential at a time with `x k ∈ Q`
  have hdeep : ∀ k, (∃ q ∈ Q, dist (x k) q < lam0 / 8) → ∃ y0 ∈ t, ‖x k - y0‖ < lam0 / 4 := by
    intro k ⟨q, hq, hqd⟩
    have := hcover hq
    simp only [mem_iUnion] at this
    obtain ⟨y0, hy0, hb⟩ := this
    refine ⟨y0, hy0, ?_⟩
    rw [mem_ball] at hb
    have := dist_triangle (x k) q y0
    rw [← dist_eq_norm]
    linarith
  have hΨlo : ∀ k, (∃ q ∈ Q, dist (x k) q < lam0 / 8) → Real.exp (-A * (lam0 / 4)) * (σ k * ω) ≤ Ψ k := by
    intro k hk
    obtain ⟨y0, hy0, hd⟩ := hdeep k hk
    have h1 : wt y0 (x k) * V y0 k ≤ Ψ k := Finset.le_sup' (fun y => wt y (x k) * V y k) hy0
    have h2 : Real.exp (-A * (lam0 / 4)) ≤ wt y0 (x k) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 := hVlo y0 hy0 k
    calc _ ≤ wt y0 (x k) * (σ k * ω) :=
          mul_le_mul_of_nonneg_right h2 (by have := hσpos k; positivity)
      _ ≤ wt y0 (x k) * V y0 k := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ ≤ Ψ k := h1
  have hΨhi : ∀ k, Ψ k ≤ 2 * Mb * σ k := by
    intro k
    apply Finset.sup'_le
    intro y hy
    have h1 : wt y (x k) ≤ 1 := by
      rw [hwtdef, Real.exp_le_one_iff]
      have := norm_nonneg (x k - y)
      nlinarith
    have h2 := hVhi y hy k
    have h3 : 0 ≤ V y k := (mul_pos (hσpos k) hω).le.trans (hVlo y hy k)
    calc wt y (x k) * V y k ≤ 1 * V y k := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := by linarith
  -- one step of the potential
  have hΨstep : ∀ j ≥ K, r0 * Ψ (j + 1) ≤ Ψ (j + 2) := by
    intro j hj
    have hk1 := hK (j + 1) (by omega)
    have hk0 := hK j hj
    obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' htne (fun y => wt y (x (j + 1)) * V y (j + 1))
    have hΨy : Ψ (j + 1) = wt y (x (j + 1)) * V y (j + 1) := hyeq
    -- the maximizer is close to `x (j+1)`
    have hclose : ‖x (j + 1) - y‖ < lam0 / 2 :=
      close_of_ratio hω (by linarith) (hσpos (j + 1)) hLdef hAL hΨy (hVhi y hy (j + 1))
        (hΨlo (j + 1) hk1.1) hA
    have hstepj : ‖x (j + 1) - x j‖ < τ := hk0.2
    have hstepj1 : ‖x (j + 2) - x (j + 1)‖ < τ := hk1.2
    have hxj1 : x (j + 1) ∈ ball y lam0 := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hxj : x j ∈ ball y lam0 := by
      rw [mem_ball, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (x j) (x (j + 1)) y
      rw [norm_sub_rev (x j) (x (j + 1))] at this
      linarith
    have hstepW := step_width hn hα hr j (hWc y) (hWne y hy) (hρ' y (htQ y hy))
      (he' y (htQ y hy)) hθ (hslabW y hy) (hgW y hy (j + 1) hxj1) (hgW y hy j hxj)
    rw [hq] at hstepW
    have hwt : Real.exp (-A * τ) * wt y (x (j + 1)) ≤ wt y (x (j + 2)) := by
      show Real.exp (-A * τ) * Real.exp (-A * ‖x (j + 1) - y‖) ≤ Real.exp (-A * ‖x (j + 2) - y‖)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := norm_sub_le_norm_sub_add_norm_sub (x (j + 2)) (x (j + 1)) y
      have hd : ‖x (j + 2) - y‖ ≤ τ + ‖x (j + 1) - y‖ := by linarith
      have := mul_le_mul_of_nonneg_left hd hA.le
      linarith
    have hV0 : 0 ≤ V y (j + 1) := (mul_pos (hσpos _) hω).le.trans (hVlo y hy _)
    have h1 : wt y (x (j + 2)) * V y (j + 2) ≤ Ψ (j + 2) :=
      Finset.le_sup' (fun y => wt y (x (j + 2)) * V y (j + 2)) hy
    have h2 : V y (j + 1) / q0 ≤ V y (j + 2) := hstepW
    calc r0 * Ψ (j + 1) = (Real.exp (-A * τ) * wt y (x (j + 1))) * (V y (j + 1) / q0) := by
          rw [hΨy, hr0def]; ring
      _ ≤ wt y (x (j + 2)) * (V y (j + 1) / q0) :=
          mul_le_mul_of_nonneg_right hwt (div_nonneg hV0 (by linarith))
      _ ≤ wt y (x (j + 2)) * V y (j + 2) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ _ := h1
  -- iterate
  have hr0pos : 0 < r0 := by positivity
  have hiter : ∀ j, r0 ^ j * Ψ (K + 1) ≤ Ψ (K + 1 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hΨstep (K + j) (by omega)
      rw [show K + j + 1 = K + 1 + j by ring, show K + j + 2 = K + 1 + (j + 1) by ring] at this
      calc r0 ^ (j + 1) * Ψ (K + 1) = r0 * (r0 ^ j * Ψ (K + 1)) := by ring
        _ ≤ r0 * Ψ (K + 1 + j) := mul_le_mul_of_nonneg_left ih hr0pos.le
        _ ≤ _ := this
  have hΨ1 : 0 < Ψ (K + 1) := by
    have := hΨlo (K + 1) (hK (K + 1) (by omega)).1
    have := hσpos (K + 1)
    nlinarith [Real.exp_pos (-A * (lam0 / 4)), mul_pos (Real.exp_pos (-A * (lam0 / 4))) (mul_pos this hω)]
  -- upper bound through the determinant
  set D0 : ℝ := |LinearMap.det (B 0 : En →ₗ[ℝ] En)| with hD0
  have hupper : ∀ j, (r0 ^ j * Ψ (K + 1)) ^ n ≤ (2 * Mb) ^ n * ((1 / α) ^ (K + 1 + j) * D0) := by
    intro j
    have h1 : 0 ≤ r0 ^ j * Ψ (K + 1) := by positivity
    have h2 := hiter j
    have h3 := hΨhi (K + 1 + j)
    have h4 := sigmaMin_pow_le_det hn (B (K + 1 + j))
    rw [hr.det_B, abs_mul, abs_of_pos (by positivity)] at h4
    calc (r0 ^ j * Ψ (K + 1)) ^ n ≤ (2 * Mb * σ (K + 1 + j)) ^ n :=
          pow_le_pow_left₀ h1 (h2.trans h3) n
      _ = (2 * Mb) ^ n * σ (K + 1 + j) ^ n := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hgrow : 1 < r0 ^ n * α := by
    rw [← ha1n, ← mul_pow]
    exact one_lt_pow₀ hr0a hn.ne'
  refine geom_contra (C := (2 * Mb) ^ n * ((1 / α) ^ (K + 1) * D0)) hα0 hgrow hΨ1 ?_
  intro j
  have := hupper j
  rw [pow_add] at this
  linarith [this]


theorem core (hn : 0 < n) (P : KRep n) {f : En → ℝ} {α : ℝ} (hα : 1 < α)
    {x gt g : ℕ → En} {B : ℕ → En →L[ℝ] En} {h : ℕ → ℝ}
    (hr : IsRun P f α 0 x gt g B h)
    (hstep : Tendsto (fun k => ‖x (k + 1) - x k‖) atTop (𝓝 0))
    {Q : Set En} (hQ : IsCompact Q)
    (hreg : ∀ p ∈ Q, LinearIndependent ℝ ((↑) : P.Gf p → En))
    (hxQ : ∀ᶠ k in atTop, x k ∈ Q) : False :=
  core' hn P hα hr hstep hQ hreg (fun δ hδ => hxQ.mono (fun k hk => ⟨x k, hk, by simpa using hδ⟩))

end ShorNonsmooth.RAlgorithm


-- ===== Deform =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 1000000 in
/-- Deformation lemma: near a compact set of points with linearly independent almost-gradients,
`f` can be pushed down continuously by a uniform amount. -/
theorem deform (P : KRep n) {f : En → ℝ} (hf : P.Forms f) {Mset : Set En}
    (hMc : IsCompact Mset) (hreg : ∀ p ∈ Mset, LinearIndependent ℝ ((↑) : P.Gf p → En))
    (ψ : En → ℝ) (hψc : Continuous ψ) (hψ0 : ∀ w, 0 ≤ ψ w) (hψ1 : ∀ w, ψ w ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : En → En, Continuous Φ ∧ ∃ Δ > 0, ∀ w,
      (ψ w = 0 → Φ w = w) ∧ f (Φ w) ≤ f w ∧ f w - ε ≤ f (Φ w) ∧
        (w ∈ Mset → ψ w = 1 → f (Φ w) ≤ f w - Δ) := by
  have hslab := fun p (hp : p ∈ Mset) => slab_of_linearIndependent P (hreg p hp) one_pos
  choose! ρ hρ e he s hs M hM using hslab
  obtain ⟨lam0, hlam0, hleb⟩ := lebesgue_number_lemma_of_metric hMc
    (c := fun p : Mset => ball (p : En) (s p)) (fun _ => isOpen_ball) (by
      intro y hy
      simp only [mem_iUnion]
      exact ⟨⟨y, hy⟩, mem_ball_self (hs y hy)⟩)
  have hdata : ∀ y ∈ Mset, ∃ ρ' : En, ‖ρ'‖ = 1 ∧ ∃ e' > 0, ∃ M' : ℝ, ∀ z ∈ ball y lam0, ∀ i,
      z ∈ P.D i → e' ≤ ⟪ρ', gradient (P.fi i) z⟫_ℝ ∧ ‖gradient (P.fi i) z‖ ≤ M' := by
    intro y hy
    obtain ⟨⟨p, hp⟩, hsub⟩ := hleb y hy
    exact ⟨ρ p, hρ p hp, e p, he p hp, M p, fun z hz i hi =>
      ⟨(hM p hp z (hsub hz) i hi).1, (hM p hp z (hsub hz) i hi).2.2⟩⟩
  clear hleb hM
  choose! ρ' hρ' e' he' M' hM' using hdata
  obtain ⟨t, htM, hcover⟩ := hMc.elim_nhds_subcover (fun y => ball y (lam0 / 4))
    (fun y _ => ball_mem_nhds y (by positivity))
  obtain ⟨emin, hemin, hemin_le⟩ := exists_pos_le_finset t e' (fun y hy => he' y (htM y hy))
  set Gs : ℝ := ∑ y ∈ t, |M' y| + 1 with hGs
  have hGs1 : 1 ≤ Gs := by
    have : 0 ≤ ∑ y ∈ t, |M' y| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hGsM : ∀ y ∈ t, M' y ≤ Gs := by
    intro y hy
    have := Finset.single_le_sum (f := fun y => |M' y|) (fun _ _ => abs_nonneg _) hy
    linarith [le_abs_self (M' y)]
  set N : ℝ := (t.card : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by have : (0:ℝ) ≤ t.card := Nat.cast_nonneg _; linarith
  set φ : En → En → ℝ := fun y w => max 0 (lam0 / 2 - ‖w - y‖) with hφ
  have hφ0 : ∀ y w, 0 ≤ φ y w := fun y w => le_max_left _ _
  have hφle : ∀ y w, φ y w ≤ lam0 / 2 := fun y w => by
    show max 0 (lam0 / 2 - ‖w - y‖) ≤ lam0 / 2
    exact max_le (by positivity) (by linarith [norm_nonneg (w - y)])
  have hφpos : ∀ y w, 0 < φ y w → ‖w - y‖ < lam0 / 2 := by
    intro y w hpos
    simp only [hφ] at hpos
    by_contra hc
    push Not at hc
    have : max 0 (lam0 / 2 - ‖w - y‖) = 0 := max_eq_left (by linarith)
    linarith
  set V : En → En := fun w => ∑ y ∈ t, φ y w • ρ' y with hV
  have hsumφ : ∀ w, ∑ y ∈ t, φ y w ≤ N * (lam0 / 2) := by
    intro w
    calc ∑ y ∈ t, φ y w ≤ ∑ _y ∈ t, lam0 / 2 := Finset.sum_le_sum (fun y _ => hφle y w)
      _ = t.card * (lam0 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (lam0 / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  have hVnorm : ∀ w, ‖V w‖ ≤ ∑ y ∈ t, φ y w := by
    intro w
    calc ‖V w‖ ≤ ∑ y ∈ t, ‖φ y w • ρ' y‖ := norm_sum_le _ _
      _ = ∑ y ∈ t, φ y w := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [norm_smul, hρ' y (htM y hy), mul_one, Real.norm_eq_abs, abs_of_nonneg (hφ0 y w)]
  -- inner product bounds for points near `w`
  have hinner : ∀ w p, ‖p - w‖ ≤ lam0 / 2 → ∀ i, p ∈ P.D i →
      ∑ y ∈ t, φ y w * e' y ≤ ⟪gradient (P.fi i) p, V w⟫_ℝ ∧
        ⟪gradient (P.fi i) p, V w⟫_ℝ ≤ Gs * ∑ y ∈ t, φ y w := by
    intro w p hp i hpi
    rw [hV, inner_sum, Finset.mul_sum]
    constructor
    · apply Finset.sum_le_sum
      intro y hy
      rw [inner_smul_right]
      rcases (hφ0 y w).lt_or_eq with hpos | hzero
      · have hw := hφpos y w hpos
        have hpy : p ∈ ball y lam0 := by
          rw [mem_ball, dist_eq_norm]
          have := norm_sub_le_norm_sub_add_norm_sub p w y
          linarith
        have := (hM' y (htM y hy) p hpy i hpi).1
        rw [real_inner_comm]
        exact mul_le_mul_of_nonneg_left this (hφ0 y w)
      · rw [← hzero]; simp
    · apply Finset.sum_le_sum
      intro y hy
      rw [inner_smul_right]
      rcases (hφ0 y w).lt_or_eq with hpos | hzero
      · have hw := hφpos y w hpos
        have hpy : p ∈ ball y lam0 := by
          rw [mem_ball, dist_eq_norm]
          have := norm_sub_le_norm_sub_add_norm_sub p w y
          linarith
        have h1 := (hM' y (htM y hy) p hpy i hpi).2
        have h2 : ⟪gradient (P.fi i) p, ρ' y⟫_ℝ ≤ Gs := by
          calc _ ≤ ‖gradient (P.fi i) p‖ * ‖ρ' y‖ := real_inner_le_norm _ _
            _ ≤ Gs := by rw [hρ' y (htM y hy), mul_one]; linarith [hGsM y hy]
        nlinarith [hφ0 y w]
      · rw [← hzero]; simp
  -- the step size
  set τ : ℝ := min (1 / N) (ε / (N * lam0 * Gs)) with hτ
  have hτpos : 0 < τ := lt_min (by positivity) (by positivity)
  have hτN : τ * N ≤ 1 := by
    have := min_le_left (1 / N) (ε / (N * lam0 * Gs))
    rw [← hτ] at this
    calc τ * N ≤ 1 / N * N := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 := by field_simp
  have hτε : τ * (Gs * (N * (lam0 / 2))) ≤ ε := by
    have := min_le_right (1 / N) (ε / (N * lam0 * Gs))
    rw [← hτ] at this
    calc τ * (Gs * (N * (lam0 / 2))) ≤ ε / (N * lam0 * Gs) * (Gs * (N * (lam0 / 2))) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε / 2 := by field_simp
      _ ≤ ε := by linarith
  set Φ : En → En := fun w => w - (τ * ψ w) • V w with hΦ
  refine ⟨Φ, ?_, τ * (lam0 / 4) * emin, by positivity, ?_⟩
  · have hVc : Continuous V := by
      apply continuous_finsetSum
      intro y _
      exact (continuous_const.max (continuous_const.sub
        (continuous_id.sub continuous_const).norm)).smul continuous_const
    exact continuous_id.sub ((continuous_const.mul hψc).smul hVc)
  intro w
  set u : En := (τ * ψ w) • V w with hu
  have hc0 : 0 ≤ τ * ψ w := mul_nonneg hτpos.le (hψ0 w)
  have hunorm : ‖u‖ ≤ lam0 / 2 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    calc τ * ψ w * ‖V w‖ ≤ τ * 1 * (N * (lam0 / 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hψ1 w) hτpos.le)
            ((hVnorm w).trans (hsumφ w)) (norm_nonneg _) (by positivity)
      _ = (τ * N) * (lam0 / 2) := by ring
      _ ≤ 1 * (lam0 / 2) := mul_le_mul_of_nonneg_right hτN (by positivity)
      _ = lam0 / 2 := one_mul _
  have hΦw : Φ w = w - u := rfl
  -- decrease along the segment
  have hdec : f (Φ w) + τ * ψ w * ∑ y ∈ t, φ y w * e' y ≤ f w := by
    have := KRep.le_of_inner_gradient_ge hf (w := Φ w) (v := u)
      (κ := τ * ψ w * ∑ y ∈ t, φ y w * e' y) (by
        intro s hs i hi
        have hp : ‖Φ w + s • u - w‖ ≤ lam0 / 2 := by
          rw [hΦw, show w - u + s • u - w = -((1 - s) • u) by module, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
          calc (1 - s) * ‖u‖ ≤ 1 * ‖u‖ :=
                mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)
            _ ≤ lam0 / 2 := by rw [one_mul]; exact hunorm
        have := (hinner w _ hp i hi).1
        rw [hu, inner_smul_right]
        exact mul_le_mul_of_nonneg_left this hc0)
    rwa [hΦw, sub_add_cancel] at this
  have hinc : f w - τ * ψ w * (Gs * ∑ y ∈ t, φ y w) ≤ f (Φ w) := by
    have := KRep.le_of_inner_gradient_ge hf (w := w) (v := -u)
      (κ := -(τ * ψ w * (Gs * ∑ y ∈ t, φ y w))) (by
        intro s hs i hi
        have hp : ‖w + s • -u - w‖ ≤ lam0 / 2 := by
          rw [show w + s • -u - w = -(s • u) by module, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg hs.1]
          calc s * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
            _ ≤ lam0 / 2 := by rw [one_mul]; exact hunorm
        have := (hinner w _ hp i hi).2
        rw [hu, inner_neg_right, inner_smul_right, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left this hc0)
    rw [show w + -u = Φ w by rw [hΦw, sub_eq_add_neg]] at this
    linarith
  have hsum_nonneg : 0 ≤ ∑ y ∈ t, φ y w * e' y :=
    Finset.sum_nonneg (fun y hy => mul_nonneg (hφ0 y w) (he' y (htM y hy)).le)
  refine ⟨fun h0 => by rw [hΦw, hu, h0, mul_zero, zero_smul, sub_zero], ?_, ?_, ?_⟩
  · have : 0 ≤ τ * ψ w * ∑ y ∈ t, φ y w * e' y := mul_nonneg hc0 hsum_nonneg
    linarith
  · have h1 : τ * ψ w * (Gs * ∑ y ∈ t, φ y w) ≤ ε := by
      calc τ * ψ w * (Gs * ∑ y ∈ t, φ y w) ≤ τ * 1 * (Gs * (N * (lam0 / 2))) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (hψ1 w) hτpos.le)
              (mul_le_mul_of_nonneg_left (hsumφ w) (by linarith))
              (mul_nonneg (by linarith) (Finset.sum_nonneg (fun y _ => hφ0 y w))) (by positivity)
        _ ≤ ε := by rw [mul_one]; exact hτε
    linarith
  · intro hwM hψw
    have := hcover hwM
    simp only [mem_iUnion] at this
    obtain ⟨y0, hy0, hb⟩ := this
    rw [mem_ball, dist_eq_norm] at hb
    have hφy0 : lam0 / 4 ≤ φ y0 w := by
      simp only [hφ]; exact le_max_of_le_right (by linarith)
    have h1 : lam0 / 4 * emin ≤ ∑ y ∈ t, φ y w * e' y := by
      calc lam0 / 4 * emin ≤ φ y0 w * e' y0 :=
            mul_le_mul hφy0 (hemin_le y0 hy0) hemin.le (hφ0 _ _)
        _ ≤ _ := Finset.single_le_sum (f := fun y => φ y w * e' y)
            (fun y hy => mul_nonneg (hφ0 y w) (he' y (htM y hy)).le) hy0
    rw [hψw, mul_one] at hdec
    have := mul_le_mul_of_nonneg_left h1 hτpos.le
    linarith

end ShorNonsmooth.RAlgorithm


-- ===== MP =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

lemma isClosed_connectedComponentIn' {X : Type*} [TopologicalSpace X] {F : Set X}
    (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · apply closure_subset_iff_isClosed.mp
    apply (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
    exact closure_minimal (connectedComponentIn_subset F x) hF
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

set_option maxHeartbeats 1000000 in
/-- Mountain pass: inside the component, the only point at the bottom level is `xs`. -/
theorem mountain_pass (hn : 0 < n) (P : KRep n) {f : En → ℝ} (hf : P.Forms f) {a b : ℝ}
    {xs : En} (hfxs : f xs = a) (hScomp : IsCompact {y | a ≤ f y ∧ f y ≤ b})
    {r : ℝ} (hr : 0 < r) (hstrict : ∀ y ∈ ball xs r, y ≠ xs → a < f y)
    (hreg : ∀ z ∈ connectedComponentIn {y | a ≤ f y ∧ f y ≤ b} xs, z ≠ xs →
      LinearIndependent ℝ ((↑) : P.Gf z → En)) :
    ∀ z ∈ connectedComponentIn {y | a ≤ f y ∧ f y ≤ b} xs, f z = a → z = xs := by
  set S : Set En := {y | a ≤ f y ∧ f y ≤ b} with hSdef
  set C := connectedComponentIn S xs with hCdef
  intro z hzC hfz
  by_contra hne
  have hfc := KRep.continuous_of_forms hf
  have hzS : z ∈ S := connectedComponentIn_subset S xs hzC
  have hab : a ≤ b := hzS.1.trans hzS.2
  have hxsS : xs ∈ S := ⟨hfxs.ge, hfxs ▸ hab⟩
  have hSclosed : IsClosed S :=
    (isClosed_le continuous_const hfc).inter (isClosed_le hfc continuous_const)
  have hCc : IsCompact C :=
    hScomp.of_isClosed_subset (isClosed_connectedComponentIn' hSclosed xs)
      (connectedComponentIn_subset S xs)
  -- the sphere around `xs`
  have hdz : 0 < dist z xs := dist_pos.mpr hne
  set r0 := min r (dist z xs) / 2 with hr0
  have hr0pos : 0 < r0 := by positivity
  have hr0r : r0 < r := by have := min_le_left r (dist z xs); rw [hr0]; linarith
  have hr0z : r0 < dist z xs := by have := min_le_right r (dist z xs); rw [hr0]; linarith
  have hsph_ne : (sphere xs r0).Nonempty := by
    have : Nontrivial En := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    exact NormedSpace.sphere_nonempty.mpr hr0pos.le
  obtain ⟨ym, hym, hmin⟩ := (isCompact_sphere xs r0).exists_isMinOn hsph_ne hfc.continuousOn
  set m := f ym with hm
  have hma : a < m := by
    apply hstrict ym
    · rw [mem_ball, mem_sphere.mp hym]; exact hr0r
    · intro h; rw [h, mem_sphere, dist_self] at hym; linarith
  -- the minimax value
  set T : Set ℝ := {t | ∃ K ⊆ S, IsPreconnected K ∧ xs ∈ K ∧ z ∈ K ∧ ∀ y ∈ K, f y ≤ t}
    with hTdef
  have hbT : b ∈ T := ⟨C, connectedComponentIn_subset S xs, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn hxsS, hzC, fun y hy => (connectedComponentIn_subset S xs hy).2⟩
  have hTm : ∀ t ∈ T, m ≤ t := by
    rintro t ⟨K, _, hK, hxsK, hzK, hft⟩
    have := hK.intermediate_value hxsK hzK (f := fun y => dist y xs)
      (continuous_id.dist continuous_const).continuousOn
    obtain ⟨y, hyK, hy⟩ := this ⟨by rw [dist_self]; exact hr0pos.le, hr0z.le⟩
    have hys : y ∈ sphere xs r0 := hy
    exact (hmin hys).trans (hft y hyK)
  have hTne : T.Nonempty := ⟨b, hbT⟩
  have hTbdd : BddBelow T := ⟨m, hTm⟩
  set c := sInf T with hc
  have hmc : m ≤ c := le_csInf hTne hTm
  set η := (c - a) / 2 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  -- the regular compact set near level `c`
  set Mset := C ∩ {y | c - η ≤ f y ∧ f y ≤ c + η} with hMset
  have hMc : IsCompact Mset :=
    hCc.inter_right ((isClosed_le continuous_const hfc).inter (isClosed_le hfc continuous_const))
  have hMreg : ∀ p ∈ Mset, LinearIndependent ℝ ((↑) : P.Gf p → En) := by
    intro p hp
    apply hreg p hp.1
    intro h
    have := hp.2.1
    rw [h, hfxs] at this
    linarith
  -- the cutoff
  set ψ : En → ℝ := fun w => min 1 (max 0 ((f w - (c - η)) / (η / 2))) with hψ
  have hψc : Continuous ψ :=
    continuous_const.min (continuous_const.max ((hfc.sub continuous_const).div_const _))
  have hψ0 : ∀ w, 0 ≤ ψ w := fun w => le_min zero_le_one (le_max_left _ _)
  have hψ1 : ∀ w, ψ w ≤ 1 := fun w => min_le_left _ _
  have hψzero : ∀ w, f w ≤ c - η → ψ w = 0 := by
    intro w hw
    have : (f w - (c - η)) / (η / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)
    simp only [hψ, max_eq_left this, min_eq_right zero_le_one]
  have hψone : ∀ w, c - η / 2 ≤ f w → ψ w = 1 := by
    intro w hw
    have : 1 ≤ (f w - (c - η)) / (η / 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    simp only [hψ, max_eq_right (zero_le_one.trans this), min_eq_left this]
  obtain ⟨Φ, hΦc, Δ, hΔ, hΦ⟩ := deform P hf hMc hMreg ψ hψc hψ0 hψ1 (ε := η / 2) (by positivity)
  -- pick a nearly optimal connected set
  obtain ⟨t, htT, htlt⟩ := exists_lt_of_csInf_lt hTne
    (show c < c + min η (Δ / 2) by have := lt_min hηpos (half_pos hΔ); linarith)
  obtain ⟨K, hKS, hK, hxsK, hzK, hft⟩ := htT
  have hKC : K ⊆ C := hK.subset_connectedComponentIn hxsK hKS
  set t' := max (c - η / 2) (t - Δ) with ht'
  have ht'c : t' < c := by
    have h1 := min_le_right η (Δ / 2)
    apply max_lt <;> linarith
  have ht'T : t' ∈ T := by
    refine ⟨Φ '' K, ?_, hK.image _ hΦc.continuousOn, ⟨xs, hxsK, ?_⟩, ⟨z, hzK, ?_⟩, ?_⟩
    · rintro _ ⟨w, hwK, rfl⟩
      have hwS := hKS hwK
      obtain ⟨h0, h1, h2, _⟩ := hΦ w
      refine ⟨?_, h1.trans hwS.2⟩
      by_cases hw : f w ≤ c - η
      · rw [h0 (hψzero w hw)]; exact hwS.1
      · push Not at hw; linarith
    · exact (hΦ xs).1 (hψzero xs (by rw [hfxs]; linarith))
    · exact (hΦ z).1 (hψzero z (by rw [hfz]; linarith))
    · rintro _ ⟨w, hwK, rfl⟩
      obtain ⟨_, h1, _, h3⟩ := hΦ w
      by_cases hw : f w < c - η / 2
      · exact (h1.trans hw.le).trans (le_max_left _ _)
      · push Not at hw
        have hwM : w ∈ Mset := ⟨hKC hwK, by linarith, by
          have := hft w hwK; have := min_le_left η (Δ / 2); linarith⟩
        have := h3 hwM (hψone w hw)
        have := hft w hwK
        exact le_max_of_le_right (by linarith)
  have := csInf_le hTbdd ht'T
  linarith

end ShorNonsmooth.RAlgorithm


-- ===== Main =====


namespace ShorNonsmooth.RAlgorithm

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

lemma crossing (d : ℕ → ℝ) (u s : ℝ) (k1 : ℕ) (hstep : ∀ k ≥ k1, d (k + 1) < d k + s)
    (h1 : d k1 < u) : ∀ k2, k1 ≤ k2 → u ≤ d k2 → ∃ k, k1 ≤ k ∧ u ≤ d k ∧ d k < u + s := by
  intro k2 hk2
  induction k2, hk2 using Nat.le_induction with
  | base => intro h; linarith
  | succ k2 hk ih =>
    intro hu
    by_cases h : u ≤ d k2
    · exact ih h
    · push Not at h
      exact ⟨k2 + 1, by omega, hu, by linarith [hstep k2 hk]⟩

lemma isCompact_sublevel {f : En → ℝ} (hfc : Continuous f)
    (hcoer : Tendsto f (cocompact En) atTop) (b : ℝ) : IsCompact {y | f y ≤ b} := by
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp (hcoer.eventually (eventually_gt_atTop b))
  apply hK.of_isClosed_subset (isClosed_le hfc continuous_const)
  intro y hy
  by_contra h
  have := hKs h
  simp only [mem_ofPred_eq] at this hy
  linarith


set_option maxHeartbeats 1000000 in
theorem main_thm {n : ℕ} (hn : 0 < n) (P : KRep n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : P.Forms f)
    (hf_coercive : Tendsto f (cocompact (EuclideanSpace ℝ (Fin n))) atTop)
    (α : ℝ) (hα : 1 < α)
    (x gt g : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ)
    (hrun : IsRun P f α 0 x gt g B h)
    (hstep : Tendsto (fun k => ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (xs : EuclideanSpace ℝ (Fin n)) (hxs_min : IsLocalMin f xs)
    (hxs_isolated : ∃ V ∈ 𝓝 xs, ∀ y ∈ V, IsLocalMin f y → y = xs)
    (hxs_comp : xs ∈ connectedComponentIn {y | f xs ≤ f y ∧ f y ≤ f (x 0)} (x 0))
    (hindep : ∀ z ∈ connectedComponentIn {y | f xs ≤ f y ∧ f y ≤ f (x 0)} (x 0), z ≠ xs →
      LinearIndependent ℝ ((↑) : P.Gf z → EuclideanSpace ℝ (Fin n))) :
    Tendsto x atTop (𝓝 xs) := by
  obtain ⟨a, ha⟩ : ∃ a, f xs = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, f (x 0) = b := ⟨_, rfl⟩
  rw [ha, hb] at hxs_comp hindep
  have hmin' : ∀ᶠ y in 𝓝 xs, a ≤ f y := by rw [← ha]; exact hxs_min
  set S : Set (EuclideanSpace ℝ (Fin n)) := {y | a ≤ f y ∧ f y ≤ b} with hSdef
  have hfc := KRep.continuous_of_forms hf
  have hCeq : connectedComponentIn S (x 0) = connectedComponentIn S xs :=
    connectedComponentIn_eq hxs_comp
  set C := connectedComponentIn S xs with hCdef
  rw [hCeq] at hindep
  have hSclosed : IsClosed S :=
    (isClosed_le continuous_const hfc).inter (isClosed_le hfc continuous_const)
  have hScomp : IsCompact S :=
    (isCompact_sublevel hfc hf_coercive b).of_isClosed_subset hSclosed (fun y hy => hy.2)
  have hCclosed : IsClosed C := isClosed_connectedComponentIn' hSclosed xs
  have hCcomp : IsCompact C :=
    hScomp.of_isClosed_subset hCclosed (connectedComponentIn_subset S xs)
  -- strict local minimum
  obtain ⟨V, hV, hViso⟩ := hxs_isolated
  have hnb : {y | a ≤ f y} ∩ V ∈ 𝓝 xs := Filter.inter_mem hmin' hV
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnb
  have hstrict : ∀ y ∈ ball xs r, y ≠ xs → a < f y := by
    intro y hy hne
    rcases (show a ≤ f y from (hrsub hy).1).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hne
      apply hViso y (hrsub hy).2
      have : ball xs r ∈ 𝓝 y := isOpen_ball.mem_nhds hy
      filter_upwards [this] with z hz
      rw [← heq]
      exact (hrsub hz).1
  have hMP := mountain_pass hn P hf (a := a) (b := b) ha hScomp hr hstrict hindep
  -- the iterates stay in `C`
  have hx0S : x 0 ∈ S := by
    by_contra h0
    rw [connectedComponentIn_eq_empty h0] at hxs_comp
    exact hxs_comp
  have hxC : ∀ k, x k ∈ C := by
    intro k
    induction k with
    | zero => rw [← hCeq]; exact mem_connectedComponentIn hx0S
    | succ k ih =>
      have hkS : x k ∈ S := connectedComponentIn_subset S xs ih
      have hCk : connectedComponentIn S (x k) = C := (connectedComponentIn_eq ih).symm
      set v := B (k + 1) (gt (k + 1)) with hv
      set hk := h (k + 1) with hhk
      have hk0 : 0 ≤ hk := hrun.h_nonneg k
      set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s => x k - s • v with hγ
      have hγc : Continuous γ := continuous_const.sub (continuous_id.smul continuous_const)
      have hanti := hrun.antitoneOn_step k
      have hγhk : γ hk = x (k + 1) := (hrun.x_succ k).symm
      have hγ0 : γ 0 = x k := by simp [hγ]
      -- segment pieces in `S` stay in `C`
      have hseg : ∀ s ∈ Icc 0 hk, a ≤ f (γ s) → γ s ∈ C := by
        intro s hs has
        have hsub : γ '' Icc 0 s ⊆ S := by
          rintro _ ⟨u, hu, rfl⟩
          have hu' : u ∈ Icc 0 hk := ⟨hu.1, hu.2.trans hs.2⟩
          refine ⟨has.trans (hanti hu' hs hu.2), ?_⟩
          have := hanti ⟨le_rfl, hk0⟩ hu' hu.1
          simp only [zero_smul, sub_zero] at this
          exact this.trans hkS.2
        have hpc : IsPreconnected (γ '' Icc 0 s) :=
          isPreconnected_Icc.image _ hγc.continuousOn
        have h0mem : x k ∈ γ '' Icc 0 s := ⟨0, ⟨le_rfl, hs.1⟩, hγ0⟩
        rw [← hCk]
        exact hpc.subset_connectedComponentIn h0mem hsub ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
      by_cases hend : a ≤ f (γ hk)
      · rw [← hγhk]; exact hseg hk ⟨hk0, le_rfl⟩ hend
      · exfalso
        push Not at hend
        set I := {s | s ∈ Icc 0 hk ∧ a ≤ f (γ s)} with hI
        have hIclosed : IsClosed I :=
          isClosed_Icc.inter (isClosed_le continuous_const (hfc.comp hγc))
        have hIne : I.Nonempty := ⟨0, ⟨le_rfl, hk0⟩, by rw [hγ0]; exact hkS.1⟩
        have hIbdd : BddAbove I := ⟨hk, fun s hs => hs.1.2⟩
        set s0 := sSup I with hs0
        have hs0I : s0 ∈ I := hIclosed.csSup_mem hIne hIbdd
        have hs0lt : s0 < hk := by
          rcases hs0I.1.2.lt_or_eq with h1 | h1
          · exact h1
          · exfalso; have := hs0I.2; rw [h1] at this; linarith
        have hgt : ∀ s, s0 < s → s ≤ hk → f (γ s) < a := by
          intro s hs1 hs2
          by_contra hc
          push Not at hc
          have : s ≤ s0 := le_csSup hIbdd ⟨⟨by linarith [hs0I.1.1], hs2⟩, hc⟩
          linarith
        have hfs0 : f (γ s0) ≤ a := by
          have htend : Tendsto (fun s => f (γ s)) (𝓝[>] s0) (𝓝 (f (γ s0))) :=
            ((hfc.comp hγc).tendsto s0).mono_left nhdsWithin_le_nhds
          apply le_of_tendsto htend
          filter_upwards [Ioo_mem_nhdsGT hs0lt] with s hs
          exact (hgt s hs.1 hs.2.le).le
        have hγs0 : γ s0 = xs := hMP (γ s0) (hseg s0 hs0I.1 hs0I.2) (le_antisymm hfs0 hs0I.2)
        have hloc : ∀ᶠ s in 𝓝 s0, a ≤ f (γ s) := by
          have := (hγc.tendsto s0)
          rw [hγs0] at this
          exact this.eventually hmin'
        obtain ⟨s, hs1, hs2⟩ := ((hloc.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT hs0lt)).exists
        have := hgt s hs2.1 hs2.2.le
        linarith
  have hxS : ∀ k, x k ∈ S := fun k => connectedComponentIn_subset S xs (hxC k)
  -- Step 1: the iterates come arbitrarily close to `xs`
  have hfreq : ∀ δ > 0, ∃ᶠ k in atTop, dist (x k) xs < δ := by
    intro δ hδ
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    apply core hn P hα hrun hstep (Q := C ∩ (ball xs δ)ᶜ) (hCcomp.diff isOpen_ball)
    · intro p hp
      apply hindep p hp.1
      intro hpx
      apply hp.2
      rw [hpx]; exact mem_ball_self hδ
    · filter_upwards [hcon] with k hk
      exact ⟨hxC k, fun hb => hk (mem_ball.mp hb)⟩
  -- Step 2: `f (x k) → a`
  have hfa : ∀ ε > 0, ∀ᶠ k in atTop, f (x k) < a + ε := by
    intro ε hε
    have hct := (hfc.tendsto xs)
    obtain ⟨δ, hδ, hδf⟩ := Metric.tendsto_nhds_nhds.mp hct ε hε
    obtain ⟨k0, hk0⟩ := (hfreq δ hδ).exists
    rw [eventually_atTop]
    refine ⟨k0, fun k hk => ?_⟩
    have h1 := hδf hk0
    rw [Real.dist_eq, abs_lt, ha] at h1
    have := hrun.f_antitone hk
    simp only at this
    linarith
  -- Step 3: convergence
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := min ε (r / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by positivity)
  have hε'r : ε' < r := by have := min_le_right ε (r / 2); linarith
  by_contra hcon
  push Not at hcon
  -- frequently far
  have hfar : ∀ N, ∃ k ≥ N, ε' ≤ dist (x k) xs := by
    intro N
    obtain ⟨k, hk, hd⟩ := hcon N
    exact ⟨k, hk, (min_le_left _ _).trans hd⟩
  -- the annulus
  set Ann := C ∩ {y | ε' / 2 ≤ dist y xs ∧ dist y xs ≤ ε'} with hAnn
  have hAnnc : IsCompact Ann :=
    hCcomp.inter_right ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
  -- small steps
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp ((tendsto_order.mp hstep).2 (ε' / 2) (by positivity))
  -- find a point in the annulus beyond any time
  have hinAnn : ∀ N, ∃ k ≥ N, x k ∈ Ann := by
    intro N
    obtain ⟨k1, hk1, hd1⟩ := (Filter.frequently_atTop.mp (hfreq (ε' / 2) (by positivity)))
      (max N K1)
    obtain ⟨k2, hk2, hd2⟩ := hfar k1
    obtain ⟨k, hk, hk3, hk4⟩ := crossing (fun k => dist (x k) xs) (ε' / 2) (ε' / 2) k1
      (by
        intro k hk
        have := dist_triangle (x (k + 1)) (x k) xs
        have h2 := hK1 k (le_trans (le_max_right _ _) (hk1.trans hk))
        rw [dist_eq_norm (x (k + 1)) (x k)] at this
        show dist (x (k + 1)) xs < dist (x k) xs + ε' / 2
        linarith) hd1 k2 hk2 (by linarith)
    exact ⟨k, le_trans (le_max_left _ _) (hk1.trans hk), hxC k, hk3, by linarith⟩
  obtain ⟨k0, _, hk0⟩ := hinAnn 0
  obtain ⟨ym, hym, hmin⟩ := hAnnc.exists_isMinOn ⟨_, hk0⟩ hfc.continuousOn
  have hma : a < f ym := by
    apply hstrict ym
    · rw [mem_ball]; linarith [hym.2.2]
    · intro h0; have := hym.2.1; rw [h0, dist_self] at this; linarith
  obtain ⟨K2, hK2⟩ := eventually_atTop.mp (hfa (f ym - a) (by linarith))
  obtain ⟨k, hk, hkA⟩ := hinAnn K2
  have h1 := hK2 k hk
  have h2 : f ym ≤ f (x k) := hmin hkA
  linarith

end ShorNonsmooth.RAlgorithm


-- ===== T312 =====


namespace ShorNonsmooth.RAlgorithm

set_option maxHeartbeats 1000000 in
theorem thm312 {n : ℕ} (hn : 0 < n) (P : KRep n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : P.Forms f)
    (hf_coercive : Tendsto f (cocompact (EuclideanSpace ℝ (Fin n))) atTop)
    (α : ℝ) (hα : 1 < α)
    (x gt g : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ)
    (hrun : IsRun P f α 0 x gt g B h)
    (hstep : Tendsto (fun k => ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    ∃ xs : EuclideanSpace ℝ (Fin n), f xs = ⨅ k, f (x k) ∧
      ¬ LinearIndependent ℝ ((↑) : P.Gf xs → EuclideanSpace ℝ (Fin n)) := by
  have hfc := KRep.continuous_of_forms hf
  set b := f (x 0) with hb
  have hK0 : IsCompact {y | f y ≤ b} := isCompact_sublevel hfc hf_coercive b
  have hxK : ∀ k, f (x k) ≤ b := fun k => hrun.f_le_f_zero k
  have hbdd : BddBelow (range fun k => f (x k)) := by
    obtain ⟨c, hc⟩ := (hK0.image hfc).bddBelow
    exact ⟨c, by rintro _ ⟨k, rfl⟩; exact hc ⟨x k, hxK k, rfl⟩⟩
  set L := ⨅ k, f (x k) with hL
  have hLle : ∀ k, L ≤ f (x k) := fun k => ciInf_le hbdd k
  have htend : Tendsto (fun k => f (x k)) atTop (𝓝 L) := tendsto_atTop_ciInf hrun.f_antitone hbdd
  by_contra hcon
  push Not at hcon
  set Q := {y | f y = L} ∩ {y | f y ≤ b} with hQ
  have hQc : IsCompact Q := hK0.inter_left (isClosed_eq hfc continuous_const)
  apply core' hn P hα hrun hstep hQc (fun p hp => by
    by_contra hp'
    exact hp' (hcon p hp.1) |>.elim)
  intro δ hδ
  set K1 := {y | L ≤ f y ∧ f y ≤ b} ∩ {y | ∀ q ∈ Q, δ ≤ dist y q} with hK1
  have hK1closed : IsClosed {y | ∀ q ∈ Q, δ ≤ dist y q} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hK1c : IsCompact K1 :=
    hK0.of_isClosed_subset (((isClosed_le continuous_const hfc).inter
      (isClosed_le hfc continuous_const)).inter hK1closed) (fun y hy => hy.1.2)
  have hev : ∀ᶠ k in atTop, x k ∉ K1 := by
    rcases K1.eq_empty_or_nonempty with he | hne
    · exact Eventually.of_forall (fun k => by rw [he]; exact notMem_empty _)
    · obtain ⟨ym, hym, hmin⟩ := hK1c.exists_isMinOn hne hfc.continuousOn
      have hgt : L < f ym := by
        rcases hym.1.1.lt_or_eq with h1 | h1
        · exact h1
        · exfalso
          have := hym.2 ym ⟨h1.symm, hym.1.2⟩
          rw [dist_self] at this
          linarith
      filter_upwards [(tendsto_order.mp htend).2 _ hgt] with k hk hkK
      have : f ym ≤ f (x k) := hmin hkK
      linarith
  filter_upwards [hev] with k hk
  by_contra hfar
  push Not at hfar
  exact hk ⟨⟨hLle k, hxK k⟩, hfar⟩

end ShorNonsmooth.RAlgorithm

open ShorNonsmooth.RAlgorithm in
theorem solution {n : ℕ} (hn : 0 < n) (P : KRep n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : P.Forms f)
    (hf_coercive : Tendsto f (cocompact (EuclideanSpace ℝ (Fin n))) atTop)
    (α : ℝ) (hα : 1 < α)
    (x gt g : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ)
    (hrun : IsRun P f α 0 x gt g B h)
    (hstep : Tendsto (fun k => ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    ∃ xs : EuclideanSpace ℝ (Fin n), f xs = ⨅ k, f (x k) ∧
      ¬ LinearIndependent ℝ ((↑) : P.Gf xs → EuclideanSpace ℝ (Fin n)) :=
  thm312 hn P f hf hf_coercive α hα x gt g B h hrun hstep
