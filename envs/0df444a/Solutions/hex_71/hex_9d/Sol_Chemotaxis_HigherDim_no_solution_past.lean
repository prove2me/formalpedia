-- Prove2me | solution 1 for Chemotaxis.HigherDim.no_solution_past
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:07:03.071111+00:00
-- url     : https://prove2.me/submissions/a7773ddd-e5b4-4be0-9073-f7e0f328e8f9

import Definitions.hex_22.hex_30.Def_Chemotaxis_HigherDim_DomainGeometry
import Definitions.hex_b9.hex_c1.Def_Chemotaxis_HigherDim_Mass
import Mathlib
import Theorems.hex_b9.hex_e1.Thm_Chemotaxis_HigherDim_FlatCore_false_of_flat_core
import Theorems.hex_6c.hex_4e.Thm_Chemotaxis_HigherDim_exists_vanishing_data
import Theorems.hex_1d.hex_f6.Thm_Chemotaxis_HigherDim_integral_divergence_eq_zero
import Theorems.hex_df.hex_19.Thm_Chemotaxis_HigherDim_le_initial_add_linear
import Theorems.hex_73.hex_b4.Thm_Chemotaxis_HigherDim_lip_doubled_nonpos

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
namespace Chemotaxis.HigherDim
open Laplacian InnerProductSpace
open scoped ContDiff
/-- A smooth defining function is twice continuously differentiable at each point. -/
lemma contDiffAt_two_of_smooth {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin n)) : ContDiffAt ℝ 2 φ x :=
  (contDiff_infty.1 h 2).contDiffAt
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
namespace Chemotaxis.HigherDim
variable {n : ℕ}
/-- A solution on `[0, T)` is a solution on every shorter interval `[0, S)`. -/
theorem IsSolution.mono {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : Parameters} {S T : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsSolution Ω φ P T u₀ u v) (hST : S ≤ T) : IsSolution Ω φ P S u₀ u v where
  continuousOn := h.continuousOn.mono (prod_mono_left (Ico_subset_Ico_right hST))
  initial := h.initial
  pos t ht := h.pos t (Ico_subset_Ico_right hST ht)
  contDiffOn t ht := h.contDiffOn t (Ioo_subset_Ioo_right hST ht)
  differentiableAt t ht := h.differentiableAt t (Ioo_subset_Ioo_right hST ht)
  continuousOn_deriv :=
    h.continuousOn_deriv.mono (prod_mono_left (Ioo_subset_Ioo_right hST))
  neumann t ht := h.neumann t (Ioo_subset_Ioo_right hST ht)
  signal t ht := h.signal t (Ioo_subset_Ioo_right hST ht)
  equation t ht := h.equation t (Ioo_subset_Ioo_right hST ht)
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped Topology BigOperators
namespace Chemotaxis.HigherDim
/-- The gradient of a twice continuously differentiable real-valued function
on Euclidean space is continuous. -/
 lemma cg_gradient_continuous {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V) :
    Continuous (gradient V) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hV.continuous_fderiv (by norm_num))
/-- The signal divergence expression has a strictly positive uniform margin
when the signal, source and gradient are close to one, zero and zero. -/
 lemma cg_positive_near {n : ℕ} (P : Parameters) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (y s : ℝ) (p : EuclideanSpace ℝ (Fin n)),
      |y - 1| < ε → |s| < ε → ‖p‖ < ε →
      ((2 : ℝ) ^ (-P.β) * P.μ) / 2 ≤
        (1 + y) ^ (-P.β) * (P.μ * y - P.ν * s ^ P.γ)
          - P.β * (1 + y) ^ (-P.β - 1) * ‖p‖ ^ 2 := by
  let q : ℝ × ℝ × EuclideanSpace ℝ (Fin n) := (1, 0, 0)
  let F : ℝ × ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun t =>
    (1 + t.1) ^ (-P.β) * (P.μ * t.1 - P.ν * t.2.1 ^ P.γ)
      - P.β * (1 + t.1) ^ (-P.β - 1) * ‖t.2.2‖ ^ 2
  let D : ℝ := (2 : ℝ) ^ (-P.β) * P.μ
  have hD : 0 < D :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _) P.μ_pos
  have hFq : F q = D := by
    norm_num [F, q, D, Real.zero_rpow P.γ_pos.ne']
  have hy : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => t.1) :=
    continuous_fst
  have hs : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => t.2.1) :=
    continuous_fst.comp continuous_snd
  have hp : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => t.2.2) :=
    continuous_snd.comp continuous_snd
  have hb : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => 1 + t.1) q :=
    continuousAt_const.add hy.continuousAt
  have hbq : 1 + q.1 ≠ 0 := by norm_num [q]
  have hpow : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => (1 + t.1) ^ (-P.β)) q :=
    hb.rpow_const (Or.inl hbq)
  have hpow' : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => (1 + t.1) ^ (-P.β - 1)) q :=
    hb.rpow_const (Or.inl hbq)
  have hsource : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => t.2.1 ^ P.γ) q :=
    hs.continuousAt.rpow_const (Or.inr P.γ_pos.le)
  have hnorm : ContinuousAt
      (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => ‖t.2.2‖ ^ (2 : ℕ)) q :=
    hp.continuousAt.norm.pow 2
  have hF : ContinuousAt F q := by
    unfold F
    exact (hpow.mul ((continuousAt_const.mul hy.continuousAt).sub
      (continuousAt_const.mul hsource))).sub
        ((continuousAt_const.mul hpow').mul hnorm)
  obtain ⟨ε, hε, hnear⟩ :=
    Metric.continuousAt_iff.mp hF (D / 2) (div_pos hD (by norm_num))
  refine ⟨ε, hε, ?_⟩
  intro y s p hy' hs' hp'
  have hdist : dist (y, s, p) q < ε := by
    change max (dist y (1 : ℝ))
      (max (dist s (0 : ℝ)) (dist p (0 : EuclideanSpace ℝ (Fin n)))) < ε
    simp only [dist_eq_norm, sub_zero, max_lt_iff]
    exact ⟨hy', hs', hp'⟩
  have he := hnear hdist
  rw [Real.dist_eq, hFq] at he
  have hlo := (abs_lt.mp he).1
  change D / 2 ≤ F (y, s, p)
  linarith only [hlo]
/-- A small error in the gradient preserves half of the radial lower bound
on an annulus. -/
 lemma cg_inner_perturb {n : ℕ}
    {a p z : EuclideanSpace ℝ (Fin n)} {c ρ η : ℝ}
    (hc : 0 ≤ c) (hρ : ρ ≤ ‖z‖) (hη : η ≤ c * ρ / 2)
    (ha : c * ‖z‖ ^ 2 ≤ inner ℝ a z) (hp : ‖p - a‖ ≤ η) :
    (c * ρ / 2) * ‖z‖ ≤ inner ℝ p z := by
  have he := real_inner_le_norm (a - p) z
  rw [inner_sub_left, norm_sub_rev a p] at he
  have hpz := mul_le_mul_of_nonneg_right hp (norm_nonneg z)
  have hρz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hρ hc) (norm_nonneg z)
  have hηz := mul_le_mul_of_nonneg_right hη (norm_nonneg z)
  nlinarith only [he, hpz, hρz, hηz, ha]
/-- A twice smooth manufactured potential with a positive radial derivative
admits a smaller core with uniform, perturbation-stable divergence and
outward-field bounds. -/
theorem exists_core_geometry {n : ℕ} (P : Parameters) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 2 V) {x₀ : EuclideanSpace ℝ (Fin n)} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hV₀ : V x₀ = 1) (hV₁ : fderiv ℝ V x₀ = 0)
    (hout : ∀ x ∈ Metric.closedBall x₀ r, c * ‖x - x₀‖ ^ 2 ≤ inner ℝ (gradient V x) (x - x₀)) :
    ∃ ρ R d c' η : ℝ, 0 < ρ ∧ ρ < R ∧ R < r ∧ 0 < d ∧ 0 < c' ∧ 0 < η ∧
      ∀ x ∈ Metric.ball x₀ R, ∀ (y s : ℝ) (p : EuclideanSpace ℝ (Fin n)),
        0 ≤ y → |y - V x| ≤ η → ‖p - gradient V x‖ ≤ η → 0 ≤ s → s ≤ η →
        d ≤ (1 + y) ^ (-P.β) * (P.μ * y - P.ν * s ^ P.γ)
            - P.β * (1 + y) ^ (-P.β - 1) * ‖p‖ ^ 2 ∧
        (ρ ≤ ‖x - x₀‖ →
          c' * ‖x - x₀‖ ≤ inner ℝ ((1 + y) ^ (-P.β) • p) (x - x₀)) := by
  obtain ⟨ε, hε, hnear⟩ := cg_positive_near (n := n) P
  let k : ℝ := min (ε / 4) (1 / 4)
  have hk : 0 < k := by
    exact lt_min_iff.mpr ⟨by linarith only [hε], by norm_num⟩
  have hkε : k ≤ ε / 4 := min_le_left _ _
  have hk1 : k ≤ 1 / 4 := min_le_right _ _
  have hgrad : Continuous (gradient V) := cg_gradient_continuous hV
  have hgrad₀ : gradient V x₀ = 0 := by
    rw [gradient, hV₁, map_zero]
  have hVat : ContinuousAt V x₀ := hV.continuous.continuousAt
  have hgat : ContinuousAt (gradient V) x₀ := hgrad.continuousAt
  obtain ⟨R₁, hR₁, hnearV⟩ := Metric.continuousAt_iff.mp hVat k hk
  obtain ⟨R₂, hR₂, hnearg⟩ := Metric.continuousAt_iff.mp hgat k hk
  let R := min (r / 2) (min R₁ R₂)
  have hR : 0 < R :=
    lt_min_iff.mpr ⟨by linarith only [hr], lt_min_iff.mpr ⟨hR₁, hR₂⟩⟩
  have hRr : R < r := (min_le_left _ _).trans_lt (by linarith only [hr])
  have hRle₁ : R ≤ R₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hRle₂ : R ≤ R₂ := (min_le_right _ _).trans (min_le_right _ _)
  let ρ := R / 2
  have hρ : 0 < ρ := div_pos hR (by norm_num)
  have hρR : ρ < R := by
    dsimp only [ρ]
    linarith only [hR]
  have hcoeff : 0 < c * ρ / 2 := div_pos (mul_pos hc hρ) (by norm_num)
  let η := min k (c * ρ / 2)
  have hη : 0 < η := lt_min_iff.mpr ⟨hk, hcoeff⟩
  have hηk : η ≤ k := min_le_left _ _
  have hηρ : η ≤ c * ρ / 2 := min_le_right _ _
  let d := ((2 : ℝ) ^ (-P.β) * P.μ) / 2
  let c' := (3 : ℝ) ^ (-P.β) * (c * ρ / 2)
  have hd : 0 < d :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _) P.μ_pos)
      (by norm_num)
  have hc' : 0 < c' :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num : 0 < (3 : ℝ)) _) hcoeff
  refine ⟨ρ, R, d, c', η, hρ, hρR, hRr, hd, hc', hη, ?_⟩
  intro x hx y s p hy hye hpe hs hse
  have hxR : dist x x₀ < R := Metric.mem_ball.mp hx
  have hvx := hnearV (hxR.trans_le hRle₁)
  rw [Real.dist_eq, hV₀] at hvx
  have hgx := hnearg (hxR.trans_le hRle₂)
  rw [hgrad₀, dist_eq_norm, sub_zero] at hgx
  have hsumY : |y - 1| ≤ |y - V x| + |V x - 1| := by
    calc
      |y - 1| = |(y - V x) + (V x - 1)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
  have hsumP : ‖p‖ ≤ ‖p - gradient V x‖ + ‖gradient V x‖ := by
    calc
      ‖p‖ = ‖(p - gradient V x) + gradient V x‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hyε : |y - 1| < ε := by
    linarith only [hsumY, hye, hvx, hηk, hkε, hε]
  have hpε : ‖p‖ < ε := by
    linarith only [hsumP, hpe, hgx, hηk, hkε, hε]
  have hsε : |s| < ε := by
    rw [abs_of_nonneg hs]
    linarith only [hse, hηk, hkε, hε]
  refine ⟨hnear y s p hyε hsε hpε, ?_⟩
  intro hxρ
  have hxr : x ∈ Metric.closedBall x₀ r :=
    Metric.closedBall_subset_closedBall hRr.le (Metric.ball_subset_closedBall hx)
  have hi : (c * ρ / 2) * ‖x - x₀‖ ≤ inner ℝ p (x - x₀) :=
    cg_inner_perturb hc.le hxρ hηρ (hout x hxr) hpe
  have hbase : 0 < 1 + y := by linarith only [hy]
  have hY : 1 + y ≤ 3 := by
    linarith only [le_abs_self (y - 1), hsumY, hye, hvx, hηk, hk1]
  have hweight : (3 : ℝ) ^ (-P.β) ≤ (1 + y) ^ (-P.β) :=
    Real.rpow_le_rpow_of_nonpos hbase hY (neg_nonpos.mpr P.β_nonneg)
  rw [real_inner_smul_left]
  calc
    c' * ‖x - x₀‖ = (3 : ℝ) ^ (-P.β) * ((c * ρ / 2) * ‖x - x₀‖) := by
      dsimp only [c']
      ring
    _ ≤ (1 + y) ^ (-P.β) * ((c * ρ / 2) * ‖x - x₀‖) :=
      mul_le_mul_of_nonneg_right hweight (mul_nonneg hcoeff.le (norm_nonneg _))
    _ ≤ (1 + y) ^ (-P.β) * inner ℝ p (x - x₀) :=
      mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hbase.le _)
/-- Uniform continuity on a compact interval gives an affine upper bound
for increments of a positive real power, with arbitrary positive intercept. -/
 lemma cg_rpow_affine {γ M ζ : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) (hζ : 0 < ζ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : ℝ, u ∈ Icc 0 M → v ∈ Icc 0 M →
      |u ^ γ - v ^ γ| ≤ ζ + B * |u - v| := by
  have hcont : Continuous (fun t : ℝ => t ^ γ) :=
    Real.continuous_rpow_const hγ.le
  have hK : IsCompact (Icc (0 : ℝ) M) := isCompact_Icc
  have hu : UniformContinuousOn (fun t : ℝ => t ^ γ) (Icc 0 M) :=
    hK.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨κ, hκ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp hu ζ hζ
  let B := M ^ γ / κ
  have hB : 0 ≤ B := div_nonneg (Real.rpow_nonneg hM γ) hκ.le
  refine ⟨B, hB, ?_⟩
  intro u v hu hv
  by_cases h : |u - v| < κ
  · have hh : dist u v < κ := by rw [Real.dist_eq]; exact h
    have hval : |u ^ γ - v ^ γ| < ζ := by
      have hh' := hsmall u hu v hv hh
      simpa only [Real.dist_eq] using hh'
    exact hval.le.trans (le_add_of_nonneg_right (mul_nonneg hB (abs_nonneg _)))
  · have hu₁ := Real.rpow_nonneg hu.1 γ
    have hv₁ := Real.rpow_nonneg hv.1 γ
    have hu₂ := Real.rpow_le_rpow hu.1 hu.2 hγ.le
    have hv₂ := Real.rpow_le_rpow hv.1 hv.2 hγ.le
    have hval : |u ^ γ - v ^ γ| ≤ M ^ γ := by
      apply abs_le.mpr
      exact ⟨by linarith only [hu₁, hv₂], by linarith only [hv₁, hu₂]⟩
    have hBκ : B * κ = M ^ γ := div_mul_cancel₀ _ hκ.ne'
    have hlarge := mul_le_mul_of_nonneg_left (le_of_not_gt h) hB
    rw [hBκ] at hlarge
    linarith only [hval, hlarge, hζ]
/-- A positive budget divided by twice one plus a nonnegative factor
is positive, and multiplying it by that factor uses at most half the budget. -/
 lemma cg_half_budget {a e : ℝ} (ha : 0 ≤ a) (he : 0 < e) :
    0 < e / (2 * (a + 1)) ∧ a * (e / (2 * (a + 1))) ≤ e / 2 := by
  have hd : 0 < 2 * (a + 1) := by linarith only [ha]
  refine ⟨div_pos he hd, ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).2
  nlinarith only [he]
/-- A function continuous on the closure of a bounded Euclidean set is
integrable over the set, using compactness of the closure. -/
 lemma cg_integrableOn_of_continuousOn_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hbd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn f Ω volume := by
  have hK : IsCompact (closure Ω) := hbd.isCompact_closure
  have hI : IntegrableOn f (closure Ω) volume :=
    ContinuousOn.integrableOn_compact (μ := volume) hK hf
  exact hI.mono_set subset_closure
/-- On bounded nonnegative continuous data, positive real powers preserve
smallness of integral differences, uniformly over both functions. -/
theorem exists_integral_rpow_sub_small {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ho : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {γ M η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      (∀ x ∈ closure Ω, 0 ≤ f x ∧ f x ≤ M) → (∀ x ∈ closure Ω, 0 ≤ g x ∧ g x ≤ M) →
      (∫ x in Ω, |f x - g x|) ≤ δ → (∫ x in Ω, |f x ^ γ - g x ^ γ|) ≤ η := by
  by_cases hM : 0 ≤ M
  · let A : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real Ω
    have hA : 0 ≤ A := measureReal_nonneg
    let ζ := η / (2 * (A + 1))
    obtain ⟨hζ, hAζ⟩ := cg_half_budget hA hη
    change 0 < ζ at hζ
    change A * ζ ≤ η / 2 at hAζ
    obtain ⟨B, hB, hpoint⟩ := cg_rpow_affine hγ hM hζ
    let δ := η / (2 * (B + 1))
    obtain ⟨hδ, hBδ⟩ := cg_half_budget hB hη
    change 0 < δ at hδ
    change B * δ ≤ η / 2 at hBδ
    refine ⟨δ, hδ, ?_⟩
    intro f g hf hg hfb hgb hsmall
    have hc : ContinuousOn (fun x => |f x - g x|) (closure Ω) :=
      (hf.sub hg).abs
    have hfr : ContinuousOn (fun x => f x ^ γ) (closure Ω) :=
      hf.rpow_const (fun _ _ => Or.inr hγ.le)
    have hgr : ContinuousOn (fun x => g x ^ γ) (closure Ω) :=
      hg.rpow_const (fun _ _ => Or.inr hγ.le)
    have hcγ : ContinuousOn (fun x => |f x ^ γ - g x ^ γ|) (closure Ω) :=
      (hfr.sub hgr).abs
    have hI : IntegrableOn (fun x => |f x - g x|) Ω volume :=
      cg_integrableOn_of_continuousOn_closure hbd hc
    have hIγ : IntegrableOn (fun x => |f x ^ γ - g x ^ γ|) Ω volume :=
      cg_integrableOn_of_continuousOn_closure hbd hcγ
    have hfinite : (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω < ⊤ :=
      hbd.measure_lt_top
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => ζ) Ω volume :=
      integrableOn_const hfinite.ne
    have hmul : IntegrableOn (fun x => B * |f x - g x|) Ω volume :=
      Integrable.const_mul hI B
    have hsum : IntegrableOn (fun x => ζ + B * |f x - g x|) Ω volume :=
      Integrable.add hconst hmul
    have hmono : (∫ x in Ω, |f x ^ γ - g x ^ γ|) ≤
        (∫ x in Ω, ζ + B * |f x - g x|) := by
      apply setIntegral_mono_on hIγ hsum ho.measurableSet
      intro x hx
      exact hpoint (f x) (g x) (hfb x (subset_closure hx)) (hgb x (subset_closure hx))
    have hadd : (∫ x in Ω, ζ + B * |f x - g x|) =
        (∫ _x in Ω, ζ) + (∫ x in Ω, B * |f x - g x|) :=
      integral_add hconst hmul
    have hscaled := mul_le_mul_of_nonneg_left hsmall hB
    calc
      (∫ x in Ω, |f x ^ γ - g x ^ γ|) ≤ (∫ x in Ω, ζ + B * |f x - g x|) := hmono
      _ = A * ζ + B * (∫ x in Ω, |f x - g x|) := by
        rw [hadd, setIntegral_const, smul_eq_mul, integral_const_mul]
      _ ≤ η := by linarith only [hAζ, hBδ, hscaled]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro f g _hf _hg hfb _hgb _hsmall
    have hempty : Ω = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hb := hfb x (subset_closure hx)
      exact hM (hb.1.trans hb.2)
    rw [hempty, setIntegral_empty]
    exact hη.le
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- A twice differentiated function has nonpositive second derivative at a local maximum. -/
lemma second_deriv_nonpos_of_isLocalMax {m m' : ℝ → ℝ} {m'' : ℝ} (hmax : IsLocalMax m 0)
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt m (m' s) s) (h2 : HasDerivAt m' m'' 0) : m'' ≤ 0 := by
  have hc : ContinuousAt (fun s => -m s) 0 := h1.self_of_nhds.continuousAt.neg
  have h := deriv_deriv_nonneg_of_isLocalMin (f := fun s => -m s) hmax.neg hc
  have h3 : deriv (fun s => -m s) =ᶠ[𝓝 0] fun s => -m' s := by
    filter_upwards [h1] with s hs using hs.fun_neg.deriv
  rw [h3.deriv_eq, h2.fun_neg.deriv] at h
  linarith
/-- First and second derivatives of a C² function along a line. -/
lemma line_derivs {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (v : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (x + s • v))
      (fderiv ℝ f (x + s • v) v) s) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using hcont.tendsto 0
  refine ⟨?_, ?_⟩
  · filter_upwards [ht.eventually hev] with s hs
    exact hs.hasFDerivAt.comp_hasDerivAt s (hpath s)
  · have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        ((fun s : ℝ => x + s • v) 0) := by simpa using hfd.hasFDerivAt
    have hc := hfd'.comp_hasDerivAt (0 : ℝ) (hpath 0)
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
/-- Uniform constants describing the geometry of the domain. -/
theorem exists_geometry_constants {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ κ G H P : ℝ, 0 < κ ∧ 0 ≤ G ∧ 0 ≤ H ∧ 0 ≤ P ∧
      (∀ x ∈ closure Ω, x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ G) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) ∧
      (∀ x ∈ closure Ω, |φ x| ≤ P) ∧
      ∀ x ∈ closure Ω, x ∉ Ω → ∀ y ∈ closure Ω,
        -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y) := by
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hD1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (contDiff_infty.1 hΩ.smooth 2).fderiv_right (by norm_num)
  obtain ⟨P, hP⟩ := hcl.exists_bound_of_continuousOn hΩ.smooth.continuous.continuousOn
  obtain ⟨G, hG⟩ := hcl.exists_bound_of_continuousOn hD1.continuous.continuousOn
  obtain ⟨ρ, hρ⟩ := hcl.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hD2c : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ φ) z‖)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    (continuous_norm.comp (hD1.continuous_fderiv (by norm_num))).continuousOn
  obtain ⟨H, hHn⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
    |>.exists_bound_of_continuousOn hD2c
  have hH : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H := fun z hz => (le_abs_self _).trans (hHn z hz)
  have hH' : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ |H| := fun z hz => (hH z hz).trans (le_abs_self H)
  have hgradcont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hD1.continuous
  have hbd : IsCompact (closure Ω \ Ω) := hcl.diff hΩ.isOpen
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ closure Ω \ Ω, κ ≤ ‖gradient φ x‖ ^ 2 := by
    rcases (closure Ω \ Ω).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hbd.exists_isMinOn h (hgradcont.norm.pow 2).continuousOn
      refine ⟨‖gradient φ z‖ ^ 2, ?_, fun x hx => hmin hx⟩
      exact pow_pos (norm_pos_iff.2
        (hΩ.gradient_ne_zero z (phi_eq_zero hΩ hz.1 hz.2))) 2
  refine ⟨κ, |G|, |H|, |P|, hκ0, abs_nonneg _, abs_nonneg _, abs_nonneg _,
    fun x hx hx' => hκ x ⟨hx, hx'⟩, fun x hx => (hG x hx).trans (le_abs_self G),
    fun x hx => hH' x (hρ hx), fun x hx => (hP x hx).trans (le_abs_self P), ?_⟩
  intro x hx hx' y hy
  -- Taylor's estimate on the convex set cut out by the two balls
  set s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ∩ Metric.closedBall x ‖y - x‖
    with hs
  have hsconv : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hxs : x ∈ s := ⟨hρ hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hys : y ∈ s := ⟨hρ hy, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have hgradbd : ∀ z ∈ s, ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ |H| * ‖y - x‖ := by
    intro z hz
    have h1 := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fderiv ℝ φ)
      (f' := fderiv ℝ (fderiv ℝ φ)) (C := |H|)
      (fun w _ => ((hD1.differentiable (by norm_num)) w).hasFDerivAt.hasFDerivWithinAt)
      hH' hxs.1 hz.1
    have h2 : ‖z - x‖ ≤ ‖y - x‖ := by
      have := hz.2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg H))
  have hT := hsconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := φ)
    (f' := fderiv ℝ φ) (φ := fderiv ℝ φ x) (C := |H| * ‖y - x‖)
    (fun z _ => ((hΩ.smooth.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt)
    hgradbd hxs hys
  rw [phi_eq_zero hΩ hx hx', sub_zero, Real.norm_eq_abs] at hT
  have h1 := (abs_le.1 hT).1
  have h2 := phi_nonpos hΩ hy
  have h3 : fderiv ℝ φ x (x - y) = -fderiv ℝ φ x (y - x) := by
    rw [← map_neg, neg_sub]
  rw [h3, norm_sub_rev x y]
  have h4 : |H| * ‖y - x‖ * ‖y - x‖ = |H| * ‖y - x‖ ^ 2 := by ring
  linarith
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim
/-- Balls centred in the closure of a bounded open set meet the set in
uniformly positive
volume. -/
theorem exists_uniform_ball_volume {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ho : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧ ∀ x ∈ closure Ω, v ≤ volume.real (Metric.ball x ρ ∩ Ω) := by
  have hcl : IsCompact (closure Ω) := hbd.isCompact_closure
  have hpos : ∀ z ∈ closure Ω, 0 < volume.real (Metric.ball z (ρ / 2) ∩ Ω) := by
    intro z hz
    have hne : (Metric.ball z (ρ / 2) ∩ Ω).Nonempty :=
      mem_closure_iff_nhds.1 hz _ (Metric.ball_mem_nhds z (by positivity))
    have h1 : 0 < volume (Metric.ball z (ρ / 2) ∩ Ω) :=
      (Metric.isOpen_ball.inter ho).measure_pos volume hne
    exact ENNReal.toReal_pos h1.ne' (hbd.subset inter_subset_right).measure_lt_top.ne
  obtain ⟨t, htsub, htcov⟩ := hcl.elim_nhds_subcover (fun z => Metric.ball z (ρ / 2))
    (fun z _ => Metric.ball_mem_nhds z (by positivity))
  rcases t.eq_empty_or_nonempty with ht | ht
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have := htcov hx
    simp [ht] at this
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      t.exists_min_image (fun z => volume.real (Metric.ball z (ρ / 2) ∩ Ω)) ht
    refine ⟨_, hpos z₀ (htsub z₀ hz₀), fun x hx => ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htcov hx)
    refine (hmin z hz).trans ?_
    refine measureReal_mono ?_ (hbd.subset inter_subset_right).measure_lt_top.ne
    refine inter_subset_inter_left _ fun y hy => ?_
    have h1 : dist y z < ρ / 2 := hy
    have h2 : dist x z < ρ / 2 := hxz
    have h3 := dist_triangle_right y x z
    exact Metric.mem_ball.2 (by linarith)
/-- The derivative of the regularized sign function. -/
 noncomputable def regSlope (ε t : ℝ) : ℝ :=
  ε ^ 2 / (Real.sqrt (t ^ 2 + ε ^ 2)) ^ 3
/-- The denominator of the regularized sign is strictly positive. -/
 lemma regRoot_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 < Real.sqrt (t ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.2 (by positivity)
/-- The regularized sign has absolute value at most one. -/
 lemma regSign_abs_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |regSign ε t| ≤ 1 := by
  have hq := regRoot_pos hε t
  have ha : |t| ≤ Real.sqrt (t ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs t]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  rw [regSign, abs_div, abs_of_pos hq]
  exact (div_le_iff₀ hq).2 (by simpa using ha)
/-- The regularized sign is continuously differentiable. -/
 lemma regSign_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (regSign ε) := by
  have hp : ContDiff ℝ 1 (fun t : ℝ => t ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  have hq : ContDiff ℝ 1 (fun t : ℝ => Real.sqrt (t ^ 2 + ε ^ 2)) :=
    hp.sqrt (fun t => ne_of_gt (show 0 < t ^ 2 + ε ^ 2 by positivity))
  exact contDiff_id.div hq (fun t => ne_of_gt (regRoot_pos hε t))
/-- The slope of the regularized sign is continuous. -/
 lemma regSlope_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (regSlope ε) := by
  have hq : Continuous (fun t : ℝ => Real.sqrt (t ^ 2 + ε ^ 2)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  exact continuous_const.div (hq.pow 3)
    (fun t => pow_ne_zero _ (ne_of_gt (regRoot_pos hε t)))
/-- The slope is nonnegative. -/
 lemma regSlope_nonneg (ε t : ℝ) : 0 ≤ regSlope ε t := by
  unfold regSlope
  positivity
/-- Differentiation of the regularized sign, with its nonnegative slope. -/
 lemma regSign_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (regSign ε) (regSlope ε t) t := by
  have hp : HasDerivAt (fun y : ℝ => y ^ 2 + ε ^ 2) (2 * t) t := by
    simpa [pow_one] using ((hasDerivAt_id t).pow 2).add_const (ε ^ 2)
  set q := Real.sqrt (t ^ 2 + ε ^ 2) with hqdef
  have hq : 0 < q := regRoot_pos hε t
  have hq2 : q ^ 2 = t ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd : HasDerivAt (regSign ε)
      ((1 * q - t * ((2 * t) / (2 * q))) / q ^ 2) t :=
    (hasDerivAt_id t).div
      (hp.sqrt (ne_of_gt (show 0 < t ^ 2 + ε ^ 2 by positivity))) (ne_of_gt hq)
  have hhalf : (2 * t) / (2 * q) = t / q := by
    field_simp [ne_of_gt hq]
  have hnum : q - t * (t / q) = ε ^ 2 / q := by
    apply (eq_div_iff (ne_of_gt hq)).2
    calc
      (q - t * (t / q)) * q = q ^ 2 - t ^ 2 := by
        field_simp [ne_of_gt hq]
      _ = ε ^ 2 := by linarith
  have heq : (1 * q - t * ((2 * t) / (2 * q))) / q ^ 2 = regSlope ε t := by
    rw [hhalf, one_mul, hnum]
    change (ε ^ 2 / q) / q ^ 2 = ε ^ 2 / q ^ 3
    field_simp [ne_of_gt hq]
  rw [heq] at hd
  exact hd
/-- The regularized absolute value is dominated by the absolute value. -/
 lemma regSign_product_norm_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ‖t * regSign ε t‖ ≤ |t| := by
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |t| * |regSign ε t| ≤ |t| * 1 :=
      mul_le_mul_of_nonneg_left (regSign_abs_le hε t) (abs_nonneg t)
    _ = |t| := mul_one _
/-- Along positive parameters tending to zero, the regularized absolute value converges. -/
 lemma regSign_product_tendsto (t : ℝ) :
    Tendsto (fun k : ℕ => t * regSign (1 / ((k : ℝ) + 1)) t)
      atTop (𝓝 |t|) := by
  by_cases ht : t = 0
  · subst t
    simp
  have ha : |t| ≠ 0 := by simpa [abs_eq_zero] using ht
  have hq : Real.sqrt (t ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
    simpa [Real.sqrt_sq_eq_abs] using ha
  have hcq : Continuous (fun d : ℝ => Real.sqrt (t ^ 2 + d ^ 2)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hc : ContinuousAt (fun d : ℝ => t * regSign d t) 0 := by
    unfold regSign
    exact continuousAt_const.mul (continuousAt_const.div hcq.continuousAt hq)
  have hv : t * regSign 0 t = |t| := by
    unfold regSign
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    calc
      t * (t / |t|) = (t * t) / |t| := by ring
      _ = |t| := (div_eq_iff ha).2 (by nlinarith [sq_abs t])
  have hpar : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
      atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := hc.tendsto.comp hpar
  simpa only [Function.comp_def, hv] using h
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {Ω : Set (E n)} {φ w : E n → ℝ}
/-- The closure is a neighbourhood of any interior point. -/
lemma closure_nhds (hΩ : IsSmoothBoundedDomain Ω φ)
    {x : E n} (hx : x ∈ Ω) : closure Ω ∈ 𝓝 x :=
  mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
/-- A continuous function on the compact closure is integrable on the domain. -/
lemma integrableOn_of_closure_continuous
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : E n → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
/-- The closure gradient is continuously differentiable on the closure. -/
lemma gradC_contDiffOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) :
    ContDiffOn ℝ 1 (gradC Ω w) (closure Ω) := by
  have hd : ContDiffOn ℝ 1 (fderivWithin ℝ w (closure Ω)) (closure Ω) :=
    hw.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  exact (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp_contDiffOn hd
/-- The closure gradient equals the ordinary gradient in the interior. -/
lemma gradC_eq_gradient (hΩ : IsSmoothBoundedDomain Ω φ)
    {x : E n} (hx : x ∈ Ω) : gradC Ω w x = gradient w x := by
  rw [gradC, gradient, fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]
/-- A coordinate of the Riesz representative is the functional on the corresponding basis vector. -/
lemma dual_coord (l : E n →L[ℝ] ℝ) (i : Fin n) :
    ((InnerProductSpace.toDual ℝ (E n)).symm l) i =
      l (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  calc
    ((InnerProductSpace.toDual ℝ (E n)).symm l) i =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          ((InnerProductSpace.toDual ℝ (E n)).symm l) :=
      (EuclideanSpace.basisFun_inner _ _ _ _).symm
    _ = l (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
/-- The interior gradient coordinate is the ordinary directional derivative. -/
lemma gradC_coord (hΩ : IsSmoothBoundedDomain Ω φ)
    {x : E n} (hx : x ∈ Ω) (i : Fin n) :
    gradC Ω w x i = fderiv ℝ w x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [gradC, fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]
  exact dual_coord _ _
/-- Each diagonal derivative of the closure gradient is the corresponding second derivative. -/
lemma gradC_derivative_coord
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : E n} (hx : x ∈ Ω) (i : Fin n) :
    (fderiv ℝ (gradC Ω w) x (EuclideanSpace.basisFun (Fin n) ℝ i)) i =
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let T : (E n →L[ℝ] ℝ) →L[ℝ] E n :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd1 : ContDiffAt ℝ 1 (fderiv ℝ w) x :=
    (hw.contDiffAt (closure_nhds hΩ hx)).fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    (hd1.differentiableAt (by norm_num)).hasFDerivAt
  have hT : HasFDerivAt (T ∘ fderiv ℝ w)
      (T.comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    T.hasFDerivAt.comp x hd
  have he : gradC Ω w =ᶠ[𝓝 x] T ∘ fderiv ℝ w := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    change (InnerProductSpace.toDual ℝ (E n)).symm
        (fderivWithin ℝ w (closure Ω) y) =
      (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w y)
    rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hy)]
  rw [he.fderiv_eq, hT.fderiv]
  change ((InnerProductSpace.toDual ℝ (E n)).symm
    (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin n) ℝ i))) i = _
  exact dual_coord _ _
/-- The closure trace is continuous on the compact closure. -/
lemma lapC_continuousOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) : ContinuousOn (lapC Ω w) (closure Ω) := by
  have hd := (gradC_contDiffOn hΩ hw).continuousOn_fderivWithin
    (uniqueDiffOn_closure hΩ) le_rfl
  unfold lapC
  refine continuousOn_finsetSum _ fun i _ => ?_
  let π : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hi : ContinuousOn
      (fun x => fderivWithin ℝ (gradC Ω w) (closure Ω) x
        (EuclideanSpace.basisFun (Fin n) ℝ i)) (closure Ω) :=
    hd.clm_apply continuousOn_const
  exact π.continuous.comp_continuousOn hi
/-- The closure trace equals the Mathlib Laplacian at interior points. -/
lemma lapC_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : E n} (hx : x ∈ Ω) :
    lapC Ω w x = Δ w x := by
  rw [lapC, laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hx),
    gradC_derivative_coord hΩ hw hx i]
  simp [iteratedFDeriv_two_apply]
/-- The ordinary Laplacian is integrable on the domain. -/
theorem laplacian_integrableOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) : IntegrableOn (Δ w) Ω :=
  (integrableOn_of_closure_continuous hΩ (lapC_continuousOn hΩ hw)).congr_fun
    (fun _ hx => lapC_eq hΩ hw hx) hΩ.isOpen.measurableSet
/-- The regularized-sign vector field is C¹ on the closure. -/
lemma signedGrad_contDiffOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (signedGrad Ω w ε) (closure Ω) := by
  have hs : ContDiffOn ℝ 1 (fun x => regSign ε (w x)) (closure Ω) :=
    (regSign_contDiff hε).comp_contDiffOn (hw.of_le (by norm_num))
  exact hs.smul (gradC_contDiffOn hΩ hw)
/-- The Neumann condition makes the regularized-sign field tangent to the frontier. -/
lemma signedGrad_tangent (hbc : NeumannBC Ω φ w) (ε : ℝ) :
    ∀ x ∈ frontier Ω, inner ℝ (signedGrad Ω w ε x) (gradient φ x) = 0 := by
  intro x hx
  rw [signedGrad, real_inner_smul_left, gradC, InnerProductSpace.toDual_symm_apply]
  rw [show fderivWithin ℝ w (closure Ω) x (gradient φ x) = 0 from hbc x hx, mul_zero]
/-- The interior product rule, written using the continuous closure extensions. -/
lemma signedGrad_div_lapC (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {ε : ℝ} (hε : 0 < ε)
    {x : E n} (hx : x ∈ Ω) :
    (∑ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) i) =
      regSign ε (w x) * lapC Ω w x + regSlope ε (w x) * ‖gradC Ω w x‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hdw : HasFDerivAt w (fderiv ℝ w x) x :=
    ((hw.contDiffAt (closure_nhds hΩ hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hs : HasFDerivAt (fun y => regSign ε (w y))
      (regSlope ε (w x) • fderiv ℝ w x) x :=
    (regSign_hasDerivAt hε (w x)).comp_hasFDerivAt x hdw
  have hg : HasFDerivAt (gradC Ω w) (fderiv ℝ (gradC Ω w) x) x :=
    (((gradC_contDiffOn hΩ hw).contDiffAt (closure_nhds hΩ hx)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hf : fderiv ℝ (signedGrad Ω w ε) x =
      regSign ε (w x) • fderiv ℝ (gradC Ω w) x +
        (regSlope ε (w x) • fderiv ℝ w x).smulRight (gradC Ω w x) :=
    (hs.smul hg).fderiv
  have ht : ∀ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x (e i)) i =
      regSign ε (w x) * (fderiv ℝ (gradC Ω w) x (e i)) i +
        regSlope ε (w x) * (fderiv ℝ w x (e i) * gradC Ω w x i) := by
    intro i
    rw [hf]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hsum : (∑ i : Fin n, fderiv ℝ w x (e i) * gradC Ω w x i) =
      ‖gradC Ω w x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : gradC Ω w x i = fderiv ℝ w x (e i) :=
      gradC_coord hΩ hx i
    rw [← hi, Real.inner_apply]
  have hlap : (∑ i : Fin n, (fderiv ℝ (gradC Ω w) x (e i)) i) =
      lapC Ω w x := by
    unfold lapC
    rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]
  change (∑ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x (e i)) i) = _
  simp only [ht]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlap, hsum]
/-- Integrating the interior product rule gives the regularized energy identity. -/
lemma signedGrad_integral_zero (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) (hbc : NeumannBC Ω φ w)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x in Ω, regSign ε (w x) * lapC Ω w x +
      regSlope ε (w x) * ‖gradC Ω w x‖ ^ 2) = 0 := by
  have hz := integral_divergence_eq_zero hΩ
    (signedGrad_contDiffOn hΩ hw hε) (signedGrad_tangent hbc ε)
  calc
    _ = (∫ x in Ω, ∑ i : Fin n, (fderiv ℝ (signedGrad Ω w ε) x
        (EuclideanSpace.single i (1 : ℝ))) i) := by
      apply setIntegral_congr_fun hΩ.isOpen.measurableSet
      intro x hx
      simpa only [EuclideanSpace.basisFun_apply] using
        (signedGrad_div_lapC hΩ hw hε hx).symm
    _ = 0 := hz
/-- The regularized resolvent estimate, before passing to the limit. -/
 lemma regularized_resolvent_le (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) (hbc : NeumannBC Ω φ w)
    (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ * (∫ x in Ω, w x * regSign ε (w x)) ≤ (∫ x in Ω, |μ * w x - Δ w x|) := by
  let S : E n → ℝ := fun x => regSign ε (w x)
  let L : E n → ℝ := lapC Ω w
  let P : E n → ℝ := fun x => regSlope ε (w x) * ‖gradC Ω w x‖ ^ 2
  let H : E n → ℝ := fun x => μ * w x - L x
  have hcW := hw.continuousOn
  have hcS : ContinuousOn S (closure Ω) :=
    (regSign_contDiff hε).continuous.comp_continuousOn hcW
  have hcL : ContinuousOn L (closure Ω) := lapC_continuousOn hΩ hw
  have hcP : ContinuousOn P (closure Ω) :=
    ((regSlope_continuous hε).comp_continuousOn hcW).mul
      ((gradC_contDiffOn hΩ hw).continuousOn.norm.pow 2)
  have hcH : ContinuousOn H (closure Ω) :=
    (continuousOn_const.mul hcW).sub hcL
  have hiSL : IntegrableOn (fun x => S x * L x) Ω :=
    integrableOn_of_closure_continuous hΩ (hcS.mul hcL)
  have hiP : IntegrableOn P Ω := integrableOn_of_closure_continuous hΩ hcP
  have hiHS : IntegrableOn (fun x => H x * S x) Ω :=
    integrableOn_of_closure_continuous hΩ (hcH.mul hcS)
  have hiH : IntegrableOn (fun x => |H x|) Ω :=
    integrableOn_of_closure_continuous hΩ (continuous_abs.comp_continuousOn hcH)
  have hiμWS : IntegrableOn (fun x => μ * (w x * S x)) Ω :=
    integrableOn_of_closure_continuous hΩ (continuousOn_const.mul (hcW.mul hcS))
  have hz : (∫ x in Ω, S x * L x + P x) = 0 :=
    signedGrad_integral_zero hΩ hw hbc hε
  rw [integral_add hiSL hiP] at hz
  have hP0 : 0 ≤ (∫ x in Ω, P x) :=
    integral_nonneg (fun x => mul_nonneg (regSlope_nonneg ε (w x)) (sq_nonneg _))
  have hsplit : (∫ x in Ω, H x * S x) =
      μ * (∫ x in Ω, w x * S x) - (∫ x in Ω, S x * L x) := by
    calc
      _ = (∫ x in Ω, μ * (w x * S x) - S x * L x) := by
        apply setIntegral_congr_fun hΩ.isOpen.measurableSet
        intro x hx
        change (μ * w x - L x) * S x = _
        ring
      _ = _ := by rw [integral_sub hiμWS hiSL, integral_const_mul]
  have hbound : (∫ x in Ω, H x * S x) ≤ (∫ x in Ω, |H x|) := by
    apply integral_mono hiHS hiH
    intro x
    calc
      H x * S x ≤ |H x * S x| := le_abs_self _
      _ = |H x| * |S x| := abs_mul _ _
      _ ≤ |H x| * 1 :=
        mul_le_mul_of_nonneg_left (regSign_abs_le hε (w x)) (abs_nonneg _)
      _ = |H x| := mul_one _
  rw [hsplit] at hbound
  change μ * (∫ x in Ω, w x * S x) ≤ _
  calc
    _ ≤ (∫ x in Ω, |H x|) := by linarith
    _ = (∫ x in Ω, |μ * w x - Δ w x|) := by
      apply setIntegral_congr_fun hΩ.isOpen.measurableSet
      intro x hx
      change |μ * w x - lapC Ω w x| = _
      rw [lapC_eq hΩ hw hx]
/-- The L¹ contraction for the Neumann resolvent. -/
theorem neumann_l1_contraction (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) (hbc : NeumannBC Ω φ w)
    (μ : ℝ) :
    μ * (∫ x in Ω, |w x|) ≤ (∫ x in Ω, |μ * w x - Δ w x|) := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := by intro k; dsimp [ε]; positivity
  have hiw : IntegrableOn (fun x => |w x|) Ω :=
    integrableOn_of_closure_continuous hΩ
      (continuous_abs.comp_continuousOn hw.continuousOn)
  have hi : ∀ k, IntegrableOn (fun x => w x * regSign (ε k) (w x)) Ω := by
    intro k
    exact integrableOn_of_closure_continuous hΩ
      (hw.continuousOn.mul ((regSign_contDiff (hε k)).continuous.comp_continuousOn
        hw.continuousOn))
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict Ω)
    (F := fun k x => w x * regSign (ε k) (w x)) (f := fun x => |w x|)
    (fun x => |w x|)
    (fun k => (hi k).aestronglyMeasurable)
    hiw
    (fun k => ae_of_all _ fun x => regSign_product_norm_le (hε k) (w x))
    (ae_of_all _ fun x => regSign_product_tendsto (w x))
  have hlim' : Tendsto
      (fun k => μ * (∫ x in Ω, w x * regSign (ε k) (w x))) atTop
      (𝓝 (μ * (∫ x in Ω, |w x|))) :=
    tendsto_const_nhds.mul hlim
  exact le_of_tendsto' hlim'
    (fun k => regularized_resolvent_le hΩ hw hbc μ (hε k))
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim
/-- A small L¹ residual, under a uniform Lipschitz bound, forces uniform smallness. -/
theorem exists_neumann_small {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {μ A η : ℝ}
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 w (closure Ω) → NeumannBC Ω φ w →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |w x - w y| ≤ A * ‖x - y‖) →
      (∫ x in Ω, |μ * w x - Δ w x|) ≤ δ →
      ∀ x ∈ closure Ω, |w x| ≤ η := by
  let ρ : ℝ := η / (2 * (A + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hAr : A * ρ ≤ η / 2 := by
    dsimp [ρ]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2 * (A + 1) by positivity)]
    nlinarith
  obtain ⟨v, hv, hvol⟩ := exists_uniform_ball_volume hΩ.isOpen hΩ.isBounded hρ
  refine ⟨μ * (v * (η / 2)) / 2, by positivity, ?_⟩
  intro w hw hbc hLip hres x hx
  by_contra! hxlarge
  let B := Metric.ball x ρ ∩ Ω
  have hB : MeasurableSet B := (Metric.isOpen_ball.inter hΩ.isOpen).measurableSet
  have hBsub : B ⊆ Ω := inter_subset_right
  have hiw : IntegrableOn (fun y => |w y|) Ω :=
    integrableOn_of_closure_continuous hΩ
      (continuous_abs.comp_continuousOn hw.continuousOn)
  have hlow : ∀ y ∈ B, η / 2 ≤ |w y| := by
    intro y hy
    have hd : ‖x - y‖ < ρ := by
      rw [← dist_eq_norm, dist_comm]
      exact hy.1
    have hL := hLip x hx y (subset_closure (hBsub hy))
    have htri : |w x| ≤ |w x - w y| + |w y| := by
      calc
        |w x| = |(w x - w y) + w y| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    have hp := mul_le_mul_of_nonneg_left hd.le hA
    linarith
  have hic : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => η / 2) B :=
    integrableOn_const (hΩ.isBounded.subset hBsub).measure_lt_top.ne
  have hb1 : (∫ _ in B, η / 2) ≤ (∫ y in B, |w y|) :=
    setIntegral_mono_on hic (hiw.mono_set hBsub) hB hlow
  rw [setIntegral_const, smul_eq_mul] at hb1
  have hb2 : (∫ y in B, |w y|) ≤ (∫ y in Ω, |w y|) :=
    integral_mono_measure (Measure.restrict_mono_set volume hBsub)
      (ae_of_all _ fun y => abs_nonneg (w y)) hiw
  have hvB : v ≤ volume.real B := hvol x hx
  have hv' := mul_le_mul_of_nonneg_right hvB (show 0 ≤ η / 2 by positivity)
  have hmass : v * (η / 2) ≤ (∫ y in Ω, |w y|) :=
    hv'.trans (hb1.trans hb2)
  have hmass' := mul_le_mul_of_nonneg_left hmass hμ.le
  have hcon := neumann_l1_contraction hΩ hw hbc μ
  have hpos : 0 < μ * (v * (η / 2)) := by positivity
  have hbad := hmass'.trans (hcon.trans hres)
  linarith
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim.FlatCore
/-- The flat-core profile is nonnegative. -/
lemma coreProfile_nonneg {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ coreProfile ρ x₀ x := by
  unfold coreProfile
  positivity
end Chemotaxis.HigherDim.FlatCore
end

section
namespace Chemotaxis.HigherDim
open Set Filter InnerProductSpace Laplacian
open scoped ContDiff Topology BigOperators
/-- Short notation for the Euclidean space used in the private lemmas. -/
 abbrev IGE (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The localized doubled expression, with independent linear, quadratic-distance,
and localization coefficients. -/
 noncomputable def igDouble {n : ℕ} (f : IGE n → ℝ) (c : IGE n)
    (L B K : ℝ) (x y : IGE n) : ℝ :=
  f x - f y -
    (L * ‖x - y‖ - B * ‖x - y‖ ^ 2 + K * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2))
/-- The squared norm along a straight line is a scalar quadratic polynomial. -/
 lemma ig_norm_sq_line {n : ℕ} (x v : IGE n) (t : ℝ) :
    ‖x + t • v‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * inner ℝ x v * t + ‖v‖ ^ 2 * t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring
/-- Derivative of a scalar quadratic polynomial. -/
 lemma ig_quad_deriv (a b d t : ℝ) :
    HasDerivAt (fun u : ℝ => a + b * u + d * (u * u)) (b + 2 * d * t) t := by
  have hlin : HasDerivAt (fun u : ℝ => a + b * u) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hsq : HasDerivAt (fun u : ℝ => u * u) (t + t) t := by
    simpa using (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
  exact (hlin.fun_add (hsq.const_mul d)).congr_deriv (by ring)
/-- The derivative polynomial of a quadratic has constant derivative. -/
 lemma ig_quad_second (b d : ℝ) :
    HasDerivAt (fun t : ℝ => b + 2 * d * t) (2 * d) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * d)).const_add b
/-- The separation of reflected lines is locally a positive affine function of
the line parameter. This avoids taking a derivative of the Euclidean norm. -/
 lemma ig_reflected_distance {n : ℕ} {x y e v u : IGE n} {q a : ℝ}
    (hq : 0 < q) (he : ‖e‖ = 1)
    (hxy : x - y = q • e) (hvu : v - u = (2 * a) • e) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖x + t • v - (y + t • u)‖ = q + 2 * a * t := by
  have hcont : Continuous (fun t : ℝ => q + 2 * a * t) := by fun_prop
  have h0 : 0 < q + 2 * a * (0 : ℝ) := by simpa using hq
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < q + 2 * a * t :=
    hcont.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [hpos] with t ht
  have hline : x + t • v - (y + t • u) = (q + 2 * a * t) • e := by
    calc
      x + t • v - (y + t • u) = (x - y) + t • (v - u) := by module
      _ = (q + 2 * a * t) • e := by rw [hxy, hvu]; module
  rw [hline, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht]
/-- The exact quadratic representation of the doubled penalty on a pair of unit
directions, when their separation is locally affine. -/
 lemma ig_polynomial_on_lines {n : ℕ} (f : IGE n → ℝ)
    (c x y v u : IGE n) (L B K q a : ℝ)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (hsep : ∀ᶠ t : ℝ in 𝓝 0, ‖x + t • v - (y + t • u)‖ = q + 2 * a * t) :
    ∀ᶠ t : ℝ in 𝓝 0,
      igDouble f c L B K (x + t • v) (y + t • u) =
        f (x + t • v) - f (y + t • u) -
          ((L * q - B * q ^ 2 + K * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2)) +
            (2 * L * a - 4 * B * q * a +
              2 * K * (inner ℝ (x - c) v + inner ℝ (y - c) u)) * t +
            (-4 * B * a ^ 2 + 2 * K) * (t * t)) := by
  filter_upwards [hsep] with t ht
  have hxc : x + t • v - c = (x - c) + t • v := by abel
  have hyc : y + t • u - c = (y - c) + t • u := by abel
  rw [igDouble, ht, hxc, hyc, ig_norm_sq_line (x - c) v t,
    ig_norm_sq_line (y - c) u t, hv, hu]
  ring
/-- The second derivative test on a pair of lines with a polynomial penalty. -/
 lemma ig_line_second_bound {n : ℕ} {f : IGE n → ℝ}
    {x y v u : IGE n} {a b d : ℝ}
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hmax : IsLocalMax (fun t : ℝ =>
      f (x + t • v) - f (y + t • u) - (a + b * t + d * (t * t))) 0) :
    fderiv ℝ (fderiv ℝ f) x v v - fderiv ℝ (fderiv ℝ f) y u u ≤ 2 * d := by
  obtain ⟨hx1, hx2⟩ := line_derivs hfx v
  obtain ⟨hy1, hy2⟩ := line_derivs hfy u
  have hsecond := second_deriv_nonpos_of_isLocalMax hmax
    (by
      filter_upwards [hx1, hy1] with t h1 h2
      exact (h1.fun_sub h2).fun_sub (ig_quad_deriv a b d t))
    ((hx2.fun_sub hy2).fun_sub (ig_quad_second b d))
  linarith only [hsecond]
/-- At a local maximum of the localized doubled expression, reflection of an
orthonormal basis gives the exact Laplacian upper bound. -/
 lemma ig_reflected_trace {n : ℕ} {f : IGE n → ℝ}
    {c x y : IGE n} {L B K : ℝ}
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y) (hxy : x ≠ y)
    (hmax : ∀ᶠ p : IGE n × IGE n in 𝓝 (x, y),
      igDouble f c L B K p.1 p.2 ≤ igDouble f c L B K x y) :
    Δ f x - Δ f y ≤ -8 * B + 4 * (n : ℝ) * K := by
  classical
  set q := ‖x - y‖ with hq
  have hq0 : 0 < q := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set e : IGE n := q⁻¹ • (x - y) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, ← hq, inv_mul_cancel₀ hq0.ne']
  have hxye : x - y = q • e := by
    rw [he, smul_smul, mul_inv_cancel₀ hq0.ne', one_smul]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) with hb
  set T := (ℝ ∙ e).reflection with hT
  have hTapp : ∀ v : IGE n, -(T v) = v - (2 * inner ℝ e v) • e := by
    intro v
    rw [hT, Submodule.reflection_singleton_apply]
    simp only [hen, RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  have hnb : ∀ i, ‖b i‖ = 1 := fun i => b.norm_eq_one i
  have hnT : ∀ i, ‖-(T (b i))‖ = 1 := fun i => by
    rw [norm_neg, LinearIsometryEquiv.norm_map, hnb]
  have hi : ∀ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) -
      fderiv ℝ (fderiv ℝ f) y (T (b i)) (T (b i)) ≤
        (-8 * B) * (inner ℝ e (b i)) ^ 2 + 4 * K := by
    intro i
    set v := b i with hv
    set u := -(T v) with hu
    set a : ℝ := inner ℝ e v with ha
    have hvu : v - u = (2 * a) • e := by
      rw [hu, hTapp v, ← ha]
      module
    have hsep := ig_reflected_distance hq0 hen hxye hvu
    let C0 := L * q - B * q ^ 2 + K * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2)
    let C1 := 2 * L * a - 4 * B * q * a +
      2 * K * (inner ℝ (x - c) v + inner ℝ (y - c) u)
    let C2 := -4 * B * a ^ 2 + 2 * K
    have hp : ∀ᶠ t : ℝ in 𝓝 0,
        igDouble f c L B K (x + t • v) (y + t • u) =
          f (x + t • v) - f (y + t • u) - (C0 + C1 * t + C2 * (t * t)) :=
      ig_polynomial_on_lines f c x y v u L B K q a (hnb i) (hnT i) hsep
    have hlocal : IsLocalMax (fun t : ℝ =>
        f (x + t • v) - f (y + t • u) - (C0 + C1 * t + C2 * (t * t))) 0 := by
      have hcont : Continuous (fun t : ℝ => (x + t • v, y + t • u)) := by fun_prop
      have ht : Tendsto (fun t : ℝ => (x + t • v, y + t • u)) (𝓝 0) (𝓝 (x, y)) := by
        simpa using hcont.tendsto 0
      have hzero := hp.self_of_nhds
      filter_upwards [ht.eventually hmax, hp] with t ht1 ht2
      simp only [zero_smul, add_zero] at hzero ⊢
      rw [← hzero, ← ht2]
      exact ht1
    have hs := ig_line_second_bound hfx hfy hlocal
    have huu : fderiv ℝ (fderiv ℝ f) y u u =
        fderiv ℝ (fderiv ℝ f) y (T v) (T v) := by
      simp [hu]
    rw [huu] at hs
    calc
      fderiv ℝ (fderiv ℝ f) x v v -
          fderiv ℝ (fderiv ℝ f) y (T v) (T v) ≤ 2 * C2 := hs
      _ = (-8 * B) * a ^ 2 + 4 * K := by dsimp [C2]; ring
  have hΔx : Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp [iteratedFDeriv_two_apply]
  have hΔy : Δ f y = ∑ i, fderiv ℝ (fderiv ℝ f) y (T (b i)) (T (b i)) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map T)]
    simp [iteratedFDeriv_two_apply]
  have hpars : ∑ i, (inner ℝ e (b i)) ^ 2 = 1 := by
    have h1 := b.sum_sq_norm_inner_left e
    simp only [Real.norm_eq_abs, sq_abs, hen, one_pow] at h1
    exact h1
  rw [hΔx, hΔy, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpars, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin, nsmul_eq_mul]
  ring
/-- Strictly less than the boundary localization cost forces the first point
into the open comparison ball. -/
 lemma ig_inside_of_localization {n : ℕ} {x y c : IGE n} {r K s : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hKr : K * r ^ 2 = 2 * s)
    (hloc : K * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) < 2 * s) :
    x ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra! hge
  have hsq : r ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ hr.le hge 2
  have hcost := mul_le_mul_of_nonneg_left hsq hK
  rw [hKr] at hcost
  have hycost : 0 ≤ K * ‖y - c‖ ^ 2 := mul_nonneg hK (sq_nonneg _)
  rw [mul_add] at hloc
  linarith only [hcost, hycost, hloc]
/-- If the quadratic coefficients dominate the boundary values and their reflected
trace is strictly below the lower Laplacian bound, no positive doubled maximum
exists on the product of closed balls. -/
 lemma ig_double_nonpos {n : ℕ} {f : IGE n → ℝ} {c : IGE n}
    {r s Q L B K : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hLB : 2 * r * B ≤ L) (hKr : K * r ^ 2 = 2 * s)
    (htrace : -8 * B + 4 * (n : ℝ) * K < -2 * Q)
    (hf : ∀ x ∈ Metric.closedBall c r, ContDiffAt ℝ 2 f x)
    (hfs : ∀ x ∈ Metric.closedBall c r, |f x| ≤ s)
    (hfΔ : ∀ x ∈ Metric.closedBall c r, |Δ f x| ≤ Q) :
    ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      igDouble f c L B K x y ≤ 0 := by
  classical
  intro x hx y hy
  by_contra! hbad
  let S : Set (IGE n) := Metric.closedBall c r
  let Ψ : IGE n × IGE n → ℝ := fun p => igDouble f c L B K p.1 p.2
  have hfc : ContinuousOn f S :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (fun p : IGE n × IGE n => f p.1) (S ×ˢ S) :=
    hfc.comp' continuousOn_fst (fun p hp => hp.1)
  have hc2 : ContinuousOn (fun p : IGE n × IGE n => f p.2) (S ×ˢ S) :=
    hfc.comp' continuousOn_snd (fun p hp => hp.2)
  have hpc : Continuous (fun p : IGE n × IGE n =>
      L * ‖p.1 - p.2‖ - B * ‖p.1 - p.2‖ ^ 2 +
        K * (‖p.1 - c‖ ^ 2 + ‖p.2 - c‖ ^ 2)) := by fun_prop
  have hΨc : ContinuousOn Ψ (S ×ˢ S) := by
    exact (hc1.sub hc2).sub hpc.continuousOn
  have hS : IsCompact S := isCompact_closedBall c r
  have hcS : c ∈ S := Metric.mem_closedBall_self hr.le
  obtain ⟨p, hp, hmax⟩ :=
    (hS.prod hS).exists_isMaxOn ⟨(c, c), ⟨hcS, hcS⟩⟩ hΨc
  have hmax' : ∀ z ∈ S ×ˢ S, Ψ z ≤ Ψ p := isMaxOn_iff.mp hmax
  rcases p with ⟨u, v⟩
  have hu : u ∈ Metric.closedBall c r := hp.1
  have hv : v ∈ Metric.closedBall c r := hp.2
  have hpos : 0 < igDouble f c L B K u v :=
    hbad.trans_le (hmax' (x, y) ⟨hx, hy⟩)
  have huv : u ≠ v := by
    intro heq
    subst v
    have hk : 0 ≤ K * (‖u - c‖ ^ 2 + ‖u - c‖ ^ 2) := by positivity
    have hdiag : igDouble f c L B K u u ≤ 0 := by
      simpa [igDouble] using neg_nonpos.mpr hk
    exact (not_lt_of_ge hdiag) hpos
  have hdist : ‖u - v‖ ≤ 2 * r := by
    have ht := dist_triangle u c v
    rw [dist_comm c v] at ht
    have hd : dist u v ≤ 2 * r := by
      linarith only [ht, Metric.mem_closedBall.mp hu, Metric.mem_closedBall.mp hv]
    simpa only [dist_eq_norm] using hd
  have hpen : 0 ≤ L * ‖u - v‖ - B * ‖u - v‖ ^ 2 := by
    have hBd := mul_le_mul_of_nonneg_right hdist hB
    have hb : 0 ≤ L - B * ‖u - v‖ := by linarith only [hBd, hLB]
    calc
      0 ≤ (L - B * ‖u - v‖) * ‖u - v‖ := mul_nonneg hb (norm_nonneg _)
      _ = L * ‖u - v‖ - B * ‖u - v‖ ^ 2 := by ring
  have hdiff : f u - f v ≤ 2 * s := by
    linarith only [(abs_le.mp (hfs u hu)).2, (abs_le.mp (hfs v hv)).1]
  have hloc : K * (‖u - c‖ ^ 2 + ‖v - c‖ ^ 2) < 2 * s := by
    unfold igDouble at hpos
    linarith only [hpos, hpen, hdiff]
  have hui : u ∈ Metric.ball c r := ig_inside_of_localization hr hK hKr hloc
  have hvi : v ∈ Metric.ball c r := by
    apply ig_inside_of_localization (y := u) hr hK hKr
    linarith only [hloc]
  have hnear1 : ∀ᶠ z : IGE n × IGE n in 𝓝 (u, v), z.1 ∈ Metric.ball c r := by
    have hc : Continuous (fun z : IGE n × IGE n => z.1) := by fun_prop
    exact hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hui)
  have hnear2 : ∀ᶠ z : IGE n × IGE n in 𝓝 (u, v), z.2 ∈ Metric.ball c r := by
    have hc : Continuous (fun z : IGE n × IGE n => z.2) := by fun_prop
    exact hc.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hvi)
  have hlocal : ∀ᶠ z : IGE n × IGE n in 𝓝 (u, v),
      igDouble f c L B K z.1 z.2 ≤ igDouble f c L B K u v := by
    filter_upwards [hnear1, hnear2] with z hz1 hz2
    exact hmax' z ⟨Metric.ball_subset_closedBall hz1, Metric.ball_subset_closedBall hz2⟩
  have hupper := ig_reflected_trace (hf u hu) (hf v hv) huv hlocal
  have hdu := (abs_le.mp (hfΔ u hu)).1
  have hdv := (abs_le.mp (hfΔ v hv)).2
  linarith only [hupper, htrace, hdu, hdv]
/-- The interior estimate at the centre of a closed comparison ball with
separate bounds on the function and its Laplacian. -/
 lemma ig_bound_at_center {n : ℕ} {f : IGE n → ℝ} {c : IGE n}
    {r s Q : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (hf : ∀ x ∈ Metric.closedBall c r, ContDiffAt ℝ 2 f x)
    (hfs : ∀ x ∈ Metric.closedBall c r, |f x| ≤ s)
    (hfΔ : ∀ x ∈ Metric.closedBall c r, |Δ f x| ≤ Q) :
    ‖fderiv ℝ f c‖ ≤ 4 * (n : ℝ) * s / r + Q * r := by
  let L0 : ℝ := 4 * (n : ℝ) * s / r + Q * r
  change ‖fderiv ℝ f c‖ ≤ L0
  have hL0 : 0 ≤ L0 := by dsimp [L0]; positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let L := L0 + ε / 2
  let B := L / (4 * r)
  let K := 2 * s / r ^ 2
  have hL : 0 < L := by dsimp [L]; linarith only [hL0, hε]
  have hB : 0 ≤ B := div_nonneg hL.le (by positivity)
  have hK : 0 ≤ K := div_nonneg (by positivity) (sq_nonneg r)
  have hLB : 2 * r * B ≤ L := by
    have heq : 2 * r * B = L / 2 := by
      dsimp [B]
      field_simp [hr.ne']
      ring
    linarith only [heq, hL]
  have hKr : K * r ^ 2 = 2 * s := by
    dsimp [K]
    field_simp [hr.ne']
  have htrace : -8 * B + 4 * (n : ℝ) * K < -2 * Q := by
    have heq : (-8 * B + 4 * (n : ℝ) * K + 2 * Q) * r ^ 2 = -ε * r := by
      dsimp [B, K, L, L0]
      field_simp [hr.ne']
      ring
    by_contra! hn
    have hnon : 0 ≤ (-8 * B + 4 * (n : ℝ) * K + 2 * Q) * r ^ 2 :=
      mul_nonneg (by linarith only [hn]) (sq_nonneg r)
    rw [heq] at hnon
    have hpos := mul_pos hε hr
    linarith only [hnon, hpos]
  have hcmp := ig_double_nonpos hr hB hK hLB hKr htrace hf hfs hfΔ
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hnear : ∀ᶠ x : IGE n in 𝓝 c, K * ‖x - c‖ < ε / 2 := by
    have hcont : Continuous (fun x : IGE n => K * ‖x - c‖) := by fun_prop
    have hzero : K * ‖c - c‖ < ε / 2 := by
      simpa using (by linarith only [hε] : (0 : ℝ) < ε / 2)
    exact hcont.continuousAt.eventually_lt continuousAt_const hzero
  refine norm_fderiv_le_of_lip' ℝ (by linarith only [hL0, hε]) ?_
  filter_upwards [Metric.closedBall_mem_nhds c hr, hnear] with x hx hsmall
  have hxc : f x - f c ≤ L * ‖x - c‖ - B * ‖x - c‖ ^ 2 + K * ‖x - c‖ ^ 2 := by
    simpa [igDouble] using hcmp x hx c hc
  have hcx : f c - f x ≤ L * ‖x - c‖ - B * ‖x - c‖ ^ 2 + K * ‖x - c‖ ^ 2 := by
    simpa [igDouble, norm_sub_rev c x] using hcmp c hc x hx
  have hBs : 0 ≤ B * ‖x - c‖ ^ 2 := mul_nonneg hB (sq_nonneg _)
  have hKs : K * ‖x - c‖ ^ 2 ≤ (ε / 2) * ‖x - c‖ := by
    calc
      K * ‖x - c‖ ^ 2 = (K * ‖x - c‖) * ‖x - c‖ := by ring
      _ ≤ (ε / 2) * ‖x - c‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)
  have hrel : L * ‖x - c‖ + (ε / 2) * ‖x - c‖ = (L0 + ε) * ‖x - c‖ := by
    dsimp [L]
    ring
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hxc, hcx, hBs, hKs, hrel]
/-- Bounding the zeroth-order forcing and the function bounds the Laplacian
without differentiating the forcing. -/
 lemma ig_abs_laplacian {n : ℕ} {w : IGE n → ℝ} {x : IGE n}
    {μ s h : ℝ} (hμ : 0 < μ) (hws : |w x| ≤ s)
    (hwh : |μ * w x - Δ w x| ≤ h) :
    |Δ w x| ≤ μ * s + h := by
  have h1 : |μ * w x| ≤ μ * s := by
    rw [abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hws hμ.le
  have ha := abs_le.mp h1
  have hb := abs_le.mp hwh
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith only [ha.1, ha.2, hb.1, hb.2]
/-- Explicit interior gradient bound in an open Euclidean ball, requiring only
pointwise C² regularity and bounds on the function and its zeroth-order forcing. -/
theorem interior_gradient_bound {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {R μ s h : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) (hs : 0 ≤ s) (hh : 0 ≤ h)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ∀ x ∈ Metric.ball x₀ R, ContDiffAt ℝ 2 w x)
    (hws : ∀ x ∈ Metric.ball x₀ R, |w x| ≤ s)
    (hwh : ∀ x ∈ Metric.ball x₀ R, |μ * w x - Δ w x| ≤ h) :
    ∀ c ∈ Metric.ball x₀ (R / 2), ‖fderiv ℝ w c‖ ≤
      8 * n / R * s + R / 2 * (μ * s + h) := by
  intro c hc
  let r := R / 2
  let Q := μ * s + h
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hsub : Metric.closedBall c r ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball' (by
      have hdist := Metric.mem_ball.mp hc
      dsimp [r]
      linarith only [hdist])
  have hΔ : ∀ x ∈ Metric.closedBall c r, |Δ w x| ≤ Q :=
    fun x hx => ig_abs_laplacian hμ (hws x (hsub hx)) (hwh x (hsub hx))
  have hb := ig_bound_at_center hr hs hQ
    (fun x hx => hw x (hsub hx)) (fun x hx => hws x (hsub hx)) hΔ
  have heq : 4 * (n : ℝ) * s / r + Q * r =
      8 * (n : ℝ) / R * s + R / 2 * (μ * s + h) := by
    dsimp [r, Q]
    field_simp [hR.ne']
    ring
  rw [heq] at hb
  exact hb
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff
namespace Chemotaxis.HigherDim
/-- The divergence is unchanged by equality on a neighbourhood inside the domain. -/
lemma divergence_eq_of_eqOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hFG : EqOn F G Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    divergence F x = divergence G x := by
  have he : F =ᶠ[𝓝 x] G := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    exact hFG hy
  unfold divergence
  rw [he.fderiv_eq]
/-- The closure divergence of a C¹ field is continuous up to the boundary. -/
lemma divC_continuousOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 1 F (closure Ω)) : ContinuousOn (divC Ω F) (closure Ω) := by
  have hd := hF.continuousOn_fderivWithin
    (uniqueDiffOn_closure hΩ) le_rfl
  unfold divC
  refine continuousOn_finsetSum _ fun i _ => ?_
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hi : ContinuousOn
      (fun x => fderivWithin ℝ F (closure Ω) x (EuclideanSpace.single i 1))
      (closure Ω) :=
    hd.clm_apply continuousOn_const
  exact π.continuous.comp_continuousOn hi
/-- Closure and ordinary divergences agree in the interior. -/
lemma divC_eq_divergence {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    divC Ω F x = divergence F x := by
  unfold divC divergence
  rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]
/-- The ordinary divergence of a field smooth on the closure is integrable. -/
lemma divergence_integrableOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 1 F (closure Ω)) : IntegrableOn (divergence F) Ω :=
  (integrableOn_of_closure_continuous hΩ (divC_continuousOn hΩ hF)).congr_fun
    (fun _ hx => divC_eq_divergence hΩ hx) hΩ.isOpen.measurableSet
/-- A Neumann closure gradient has zero integral divergence. -/
lemma neumann_integral_laplacian_eq_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) (hbc : NeumannBC Ω φ w) :
    (∫ x in Ω, Δ w x) = 0 := by
  have ht : ∀ x ∈ frontier Ω, inner ℝ (gradC Ω w x) (gradient φ x) = 0 := by
    intro x hx
    rw [gradC, InnerProductSpace.toDual_symm_apply]
    exact hbc x hx
  have hz : (∫ x in Ω, divergence (gradC Ω w) x) = 0 :=
    integral_divergence_eq_zero hΩ (gradC_contDiffOn hΩ hw) ht
  have he : EqOn (divergence (gradC Ω w)) (Δ w) Ω := by
    intro x hx
    rw [← lapC_eq hΩ hw hx]
    simp only [divergence, lapC, fderivWithin_of_mem_nhds (closure_nhds hΩ hx),
      EuclideanSpace.basisFun_apply]
  exact (setIntegral_congr_fun hΩ.isOpen.measurableSet he).symm.trans hz
/-- Positive density and nonnegative signal make the closure flux C¹. -/
lemma fluxC_contDiffOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 1 u (closure Ω)) (hv : ContDiffOn ℝ 2 v (closure Ω))
    (hup : ∀ x ∈ closure Ω, 0 < u x) (hvp : ∀ x ∈ closure Ω, 0 ≤ v x) :
    ContDiffOn ℝ 1 (fluxC Ω P u v) (closure Ω) := by
  have hpow : ContDiffOn ℝ 1 (fun x => u x ^ P.m) (closure Ω) :=
    hu.rpow_const_of_ne (fun x hx => (hup x hx).ne')
  have hbase : ContDiffOn ℝ 1 (fun x => 1 + v x) (closure Ω) :=
    contDiffOn_const.add (hv.of_le (by norm_num))
  have hweight : ContDiffOn ℝ 1 (fun x => (1 + v x) ^ (-P.β)) (closure Ω) :=
    hbase.rpow_const_of_ne (fun x hx => ne_of_gt (by linarith [hvp x hx]))
  exact hpow.smul (hweight.smul (gradC_contDiffOn hΩ hv))
/-- The closure flux equals the original flux at interior points. -/
lemma fluxC_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    fluxC Ω P u v x = u x ^ P.m • signalField P v x := by
  unfold fluxC signalField
  rw [gradC_eq_gradient hΩ hx]
/-- The Neumann condition on the signal makes the closure flux tangential. -/
lemma fluxC_tangent {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ u v : EuclideanSpace ℝ (Fin n) → ℝ} (P : Parameters)
    (hbc : NeumannBC Ω φ v) :
    ∀ x ∈ frontier Ω, inner ℝ (fluxC Ω P u v x) (gradient φ x) = 0 := by
  intro x hx
  rw [fluxC, real_inner_smul_left, real_inner_smul_left, gradC,
    InnerProductSpace.toDual_symm_apply]
  rw [show fderivWithin ℝ v (closure Ω) x (gradient φ x) = 0 from hbc x hx]
  simp only [mul_zero]
/-- The original chemotactic divergence is integrable when its closure flux is C¹. -/
lemma flux_divergence_integrableOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiffOn ℝ 1 (fluxC Ω P u v) (closure Ω)) :
    IntegrableOn (divergence (fun y => u y ^ P.m • signalField P v y)) Ω :=
  (divergence_integrableOn hΩ hF).congr_fun
    (fun _ hx => divergence_eq_of_eqOn hΩ (fun _ hy => fluxC_eq hΩ hy) hx)
    hΩ.isOpen.measurableSet
/-- The original chemotactic flux has zero integral divergence. -/
lemma flux_integral_divergence_eq_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiffOn ℝ 1 (fluxC Ω P u v) (closure Ω))
    (hbc : NeumannBC Ω φ v) :
    (∫ x in Ω, divergence (fun y => u y ^ P.m • signalField P v y) x) = 0 := by
  have hz : (∫ x in Ω, divergence (fluxC Ω P u v) x) = 0 :=
    integral_divergence_eq_zero hΩ hF (fluxC_tangent P hbc)
  have he : (∫ x in Ω, divergence (fluxC Ω P u v) x) =
      (∫ x in Ω, divergence (fun y => u y ^ P.m • signalField P v y) x) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet
      (fun x hx => divergence_eq_of_eqOn hΩ (fun _ hy => fluxC_eq hΩ hy) hx)
  exact he.symm.trans hz
/-- The logistic reaction is continuous wherever the density is continuous. -/
lemma reaction_continuousOn {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (P : Parameters) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (fun x => u x * (P.a - P.b * u x ^ P.α)) s := by
  have hp : ContinuousOn (fun x => u x ^ P.α) s :=
    hu.rpow_const (fun _ _ => Or.inr P.α_pos.le)
  exact hu.mul (continuousOn_const.sub (continuousOn_const.mul hp))
/-- The logistic reaction is bounded below using an upper bound for the density. -/
lemma logistic_lower_bound (P : Parameters) {z M : ℝ}
    (hz : 0 ≤ z) (hzM : z ≤ M) :
    -(P.b * M ^ (1 + P.α)) ≤ z * (P.a - P.b * z ^ P.α) := by
  have hp : z ^ (1 + P.α) ≤ M ^ (1 + P.α) :=
    Real.rpow_le_rpow hz hzM (by linarith [P.α_pos])
  have he : z ^ (1 + P.α) = z * z ^ P.α :=
    Real.rpow_one_add' hz (by linarith [P.α_pos])
  have hb := mul_le_mul_of_nonneg_left hp P.b_nonneg
  have ha := mul_nonneg hz P.a_nonneg
  rw [he] at hb
  nlinarith
/-- The divergence product rule with an explicitly supplied scalar derivative. -/
lemma divergence_smul_of_hasFDerivAt {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {a' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (ha : HasFDerivAt a a' x)
    (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => a y • F y) x = a x * divergence F x + a' (F x) := by
  have hd : fderiv ℝ (fun y => a y • F y) x =
      a x • fderiv ℝ F x + a'.smulRight (F x) :=
    (ha.smul hF.hasFDerivAt).fderiv
  have hs : (∑ i : Fin n, a' (EuclideanSpace.single i (1 : ℝ)) * F x i) =
      a' (F x) := by
    calc
      _ = inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm a')
          (F x) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.inner_apply, dual_coord, EuclideanSpace.basisFun_apply]
      _ = _ := InnerProductSpace.toDual_symm_apply
  have hi : ∀ i : Fin n,
      (fderiv ℝ (fun y => a y • F y) x (EuclideanSpace.single i (1 : ℝ))) i =
        a x * (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) i +
          a' (EuclideanSpace.single i (1 : ℝ)) * F x i := by
    intro i
    simp [hd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  unfold divergence
  simp only [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
/-- The ordinary gradient is differentiable at interior points. -/
lemma gradient_differentiableAt_on {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : DifferentiableAt ℝ (gradient w) x := by
  have hg := ((gradC_contDiffOn hΩ hw).contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)
  apply hg.congr_of_eventuallyEq
  filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
  exact (gradC_eq_gradient hΩ hy).symm
/-- The divergence of the ordinary gradient equals the Laplacian in the interior. -/
lemma divergence_gradient_eq_laplacian {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : divergence (gradient w) x = Δ w x := by
  calc
    _ = divergence (gradC Ω w) x :=
      divergence_eq_of_eqOn hΩ (fun y hy => (gradC_eq_gradient hΩ hy).symm) hx
    _ = lapC Ω w x := by
      simp only [divergence, lapC, fderivWithin_of_mem_nhds (closure_nhds hΩ hx),
        EuclideanSpace.basisFun_apply]
    _ = _ := lapC_eq hΩ hw hx
/-- The signal field is differentiable wherever its scalar base is nonzero. -/
lemma signalField_differentiableAt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    (hv : ContDiffOn ℝ 2 v (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hbase : 1 + v x ≠ 0) :
    DifferentiableAt ℝ (signalField P v) x := by
  have hdv := ((hv.contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  have ha : HasFDerivAt (fun y => (1 + v y) ^ (-P.β))
      ((-P.β * (1 + v x) ^ (-P.β - 1)) • fderiv ℝ v x) x :=
    (hdv.const_add 1).rpow_const (Or.inl hbase)
  exact (ha.smul (gradient_differentiableAt_on hΩ hv hx).hasFDerivAt).differentiableAt
/-- The signal-field product rule before substituting the elliptic equation. -/
lemma signalField_divergence_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    (hv : ContDiffOn ℝ 2 v (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hbase : 1 + v x ≠ 0) :
    divergence (signalField P v) x =
      (1 + v x) ^ (-P.β) * Δ v x -
        P.β * (1 + v x) ^ (-P.β - 1) * ‖gradient v x‖ ^ 2 := by
  have hdv := ((hv.contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  have ha : HasFDerivAt (fun y => (1 + v y) ^ (-P.β))
      ((-P.β * (1 + v x) ^ (-P.β - 1)) • fderiv ℝ v x) x :=
    (hdv.const_add 1).rpow_const (Or.inl hbase)
  change divergence (fun y => (1 + v y) ^ (-P.β) • gradient v y) x = _
  rw [divergence_smul_of_hasFDerivAt ha (gradient_differentiableAt_on hΩ hv hx),
    divergence_gradient_eq_laplacian hΩ hv hx]
  change (1 + v x) ^ (-P.β) * Δ v x +
    (-P.β * (1 + v x) ^ (-P.β - 1)) * fderiv ℝ v x (gradient v x) = _
  rw [← inner_gradient_eq_fderiv, real_inner_self_eq_norm_sq]
  ring
/-- The pointwise parabolic equation with the chemotactic divergence expanded. -/
theorem IsSolution.equation_expanded {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {P : Parameters} {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : IsSolution Ω φ P T u₀ u v)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hv : ∀ x ∈ Ω, 0 ≤ v t x) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) :
    deriv (fun s => u s x) t = Δ (u t) x
      - P.χ * (P.m * u t x ^ (P.m - 1) *
          inner ℝ (signalField P (v t) x) (gradient (u t) x)
        + signalDivergence P (u t) (v t) x * u t x ^ P.m)
      + u t x * (P.a - P.b * u t x ^ P.α) := by
  have hux : 0 < u t x :=
    h.pos t ⟨ht.1.le, ht.2⟩ x (subset_closure hx)
  have hbase : 1 + v t x ≠ 0 := ne_of_gt (by linarith [hv x hx])
  have hdu := ((h.contDiffOn t ht).contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)
  have hpow : HasFDerivAt (fun y => u t y ^ P.m)
      ((P.m * u t x ^ (P.m - 1)) • fderiv ℝ (u t) x) x :=
    hdu.hasFDerivAt.rpow_const (Or.inl hux.ne')
  have hdiv := divergence_smul_of_hasFDerivAt hpow
    (signalField_differentiableAt (P := P) hΩ (h.signal t ht).contDiffOn hx hbase)
  have hs : divergence (signalField P (v t)) x =
      signalDivergence P (u t) (v t) x := by
    rw [signalField_divergence_eq (P := P) hΩ (h.signal t ht).contDiffOn hx hbase]
    have he := (h.signal t ht).equation x hx
    have hl : Δ (v t) x = P.μ * v t x - P.ν * u t x ^ P.γ := by
      linarith
    rw [signalDivergence, hl]
  have hg : fderiv ℝ (u t) x (signalField P (v t) x) =
      inner ℝ (signalField P (v t) x) (gradient (u t) x) := by
    rw [← inner_gradient_eq_fderiv, real_inner_comm]
  rw [h.equation t ht x hx, hdiv, hs]
  change Δ (u t) x - P.χ *
    (u t x ^ P.m * signalDivergence P (u t) (v t) x +
      (P.m * u t x ^ (P.m - 1)) * fderiv ℝ (u t) x (signalField P (v t) x)) +
    u t x * (P.a - P.b * u t x ^ P.α) = _
  rw [hg]
  ring
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff
namespace Chemotaxis.HigherDim
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : Parameters} {T : ℝ}
  {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
/-- Each spatial slice of a solution is continuous on the closure of the domain. -/
lemma IsSolution.slice_continuousOn (h : IsSolution Ω φ P T u₀ u v)
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContinuousOn (u t) (closure Ω) :=
  h.continuousOn.comp (Continuous.prodMk_right t).continuousOn
    (fun _ hx => ⟨ht, hx⟩)
/-- Each interior-time slice of the time derivative is continuous on the closure. -/
lemma IsSolution.timeDeriv_continuousOn (h : IsSolution Ω φ P T u₀ u v)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContinuousOn (fun x => deriv (fun s => u s x) t) (closure Ω) :=
  h.continuousOn_deriv.comp (Continuous.prodMk_right t).continuousOn
    (fun _ hx => ⟨ht, hx⟩)
/-- The mass derivative is the integral of the pointwise time derivative. -/
lemma IsSolution.mass_hasDerivAt_raw
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (h : IsSolution Ω φ P T u₀ u v) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => (∫ x in Ω, u s x))
      (∫ x in Ω, deriv (fun s => u s x) t) t := by
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hsub : Icc (t / 2) ((t + T) / 2) ⊆ Ioo 0 T := by
    intro s hs
    constructor
    · linarith [ht.1, hs.1]
    · linarith [ht.2, hs.2]
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod hΩ.isBounded.isCompact_closure).exists_bound_of_continuousOn
      (h.continuousOn_deriv.mono (prod_mono hsub le_rfl))
  exact
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict Ω) (F := fun s x => u s x)
      (F' := fun s x => deriv (fun r => u r x) s)
      (x₀ := t) (s := Ioo (t / 2) ((t + T) / 2)) (bound := fun _ => C)
      (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact (integrableOn_of_closure_continuous hΩ
          (h.slice_continuousOn ⟨hs.1.le, hs.2⟩)).aestronglyMeasurable)
      (integrableOn_of_closure_continuous hΩ
        (h.slice_continuousOn ⟨ht.1.le, ht.2⟩))
      (integrableOn_of_closure_continuous hΩ
        (h.timeDeriv_continuousOn ht)).aestronglyMeasurable
      (ae_restrict_of_forall_mem hmeas fun x hx s hs =>
        hC (s, x) ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩)
      (integrableOn_const hΩ.isBounded.measure_lt_top.ne)
      (ae_restrict_of_forall_mem hmeas fun x hx s hs =>
        (h.differentiableAt s (hsub (Ioo_subset_Icc_self hs))
          x (subset_closure hx)).hasDerivAt)).2
/-- A uniform spatial upper bound gives continuity of the mass, including at time zero. -/
lemma IsSolution.mass_continuousOn_of_bound
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (h : IsSolution Ω φ P T u₀ u v) {M : ℝ}
    (hM : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M) :
    ContinuousOn (fun t => (∫ x in Ω, u t x)) (Ico 0 T) := by
  refine continuousOn_of_dominated (μ := volume.restrict Ω)
    (F := fun t x => u t x) (bound := fun _ => M) ?_ ?_ ?_ ?_
  · intro t ht
    exact (integrableOn_of_closure_continuous hΩ
      (h.slice_continuousOn ht)).aestronglyMeasurable
  · intro t ht
    refine ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_pos (h.pos t ht x (subset_closure hx))]
    exact hM t ht x (subset_closure hx)
  · exact integrableOn_const hΩ.isBounded.measure_lt_top.ne
  · refine ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun x hx => ?_
    exact h.continuousOn.comp (Continuous.prodMk_left x).continuousOn
      (fun _ ht => ⟨ht, subset_closure hx⟩)
/-- A lower derivative bound yields a bound from the initial value. -/
lemma lower_bound_of_hasDerivAt {f g : ℝ → ℝ} {T C t : ℝ}
    (hf : ContinuousOn f (Ico 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s)
    (hl : ∀ s ∈ Ioo 0 T, -C ≤ g s) (ht : t ∈ Ico 0 T) :
    f 0 - C * t ≤ f t := by
  have hI : Icc 0 t ⊆ Ico 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hJ : interior (Icc 0 t) ⊆ Ioo 0 T := by
    rw [interior_Icc]
    intro s hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hbound :=
    (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv
      (C := -C) (hf.mono hI)
      (fun s hs => (hd s (hJ hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hd s (hJ hs)).deriv]
        exact hl s (hJ hs))
      0 ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩ ht.1
  simp only [sub_zero, neg_mul] at hbound
  linarith
/-- The derivative of the mass is the integral of the logistic reaction. -/
lemma IsSolution.mass_hasDerivAt (hΩ : IsSmoothBoundedDomain Ω φ)
    (h : IsSolution Ω φ P T u₀ u v) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hv : ∀ x ∈ closure Ω, 0 ≤ v t x) :
    HasDerivAt (fun s => (∫ x in Ω, u s x))
      (∫ x in Ω, u t x * (P.a - P.b * u t x ^ P.α)) t := by
  have hu := h.contDiffOn t ht
  have hF := fluxC_contDiffOn (P := P) hΩ (hu.of_le (by norm_num))
    (h.signal t ht).contDiffOn (h.pos t ⟨ht.1.le, ht.2⟩) hv
  have hIu := laplacian_integrableOn hΩ hu
  have hIF := flux_divergence_integrableOn hΩ hF
  have hIR := integrableOn_of_closure_continuous hΩ
    (reaction_continuousOn P hu.continuousOn)
  refine (IsSolution.mass_hasDerivAt_raw hΩ h ht).congr_deriv ?_
  calc
    (∫ x in Ω, deriv (fun s => u s x) t) =
        (∫ x in Ω, Δ (u t) x -
          P.χ * divergence (fun y => u t y ^ P.m • signalField P (v t) y) x +
          u t x * (P.a - P.b * u t x ^ P.α)) :=
      setIntegral_congr_fun hΩ.isOpen.measurableSet
        (fun x hx => h.equation t ht x hx)
    _ = (∫ x in Ω, u t x * (P.a - P.b * u t x ^ P.α)) := by
      have hsub : IntegrableOn (fun x => Δ (u t) x -
          P.χ * divergence (fun y => u t y ^ P.m • signalField P (v t) y) x) Ω :=
        hIu.sub (hIF.const_mul P.χ)
      rw [integral_add hsub hIR,
        integral_sub hIu (hIF.const_mul P.χ), integral_const_mul,
        neumann_integral_laplacian_eq_zero hΩ hu (h.neumann t ht),
        flux_integral_divergence_eq_zero hΩ hF (h.signal t ht).neumann]
      ring
/-- A spatial upper bound gives a lower bound for the total reaction. -/
lemma IsSolution.reaction_integral_ge (hΩ : IsSmoothBoundedDomain Ω φ)
    (h : IsSolution Ω φ P T u₀ u v) {M t : ℝ} (ht : t ∈ Ico 0 T)
    (hM : ∀ x ∈ closure Ω, u t x ≤ M) :
    -(P.b * M ^ (1 + P.α) * volume.real Ω) ≤
      (∫ x in Ω, u t x * (P.a - P.b * u t x ^ P.α)) := by
  have hIR := integrableOn_of_closure_continuous hΩ
    (reaction_continuousOn P (h.slice_continuousOn ht))
  have hbound := setIntegral_ge_of_const_le_real hΩ.isOpen.measurableSet
    hΩ.isBounded.measure_lt_top.ne
    (fun x hx => logistic_lower_bound P
      (h.pos t ht x (subset_closure hx)).le (hM x (subset_closure hx))) hIR
  simpa only [neg_mul] using hbound
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff
namespace Chemotaxis.HigherDim
/-- A uniform density upper bound controls the total mass lost to logistic damping. -/
theorem IsSolution.mass_ge {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {P : Parameters} {T M : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (h : IsSolution Ω φ P T u₀ u v)
    (hv : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, 0 ≤ v t x)
    (hM : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M) :
    ∀ t ∈ Ico 0 T, (∫ x in Ω, u₀ x) -
      P.b * M ^ (1 + P.α) * volume.real Ω * t ≤ (∫ x in Ω, u t x) := by
  intro t ht
  have hzero : (∫ x in Ω, u 0 x) = (∫ x in Ω, u₀ x) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet
      (fun x hx => h.initial x (subset_closure hx))
  have hbound := lower_bound_of_hasDerivAt
    (C := P.b * M ^ (1 + P.α) * volume.real Ω)
    (IsSolution.mass_continuousOn_of_bound hΩ h hM)
    (fun s hs => IsSolution.mass_hasDerivAt hΩ h hs (hv s hs))
    (fun s hs => IsSolution.reaction_integral_ge hΩ h ⟨hs.1.le, hs.2⟩
      (hM s ⟨hs.1.le, hs.2⟩)) ht
  rw [hzero] at hbound
  exact hbound
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- The trace of a Hessian is bounded above by the dimension times its operator norm bound. -/
lemma laplacian_le_hessian_bound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {H : ℝ} (hH : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H) :
    Δ f x ≤ (n : ℝ) * H := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hΔ : Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp [iteratedFDeriv_two_apply]
  have hi : ∀ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) ≤ H := by
    intro i
    have hb := (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ (b i) (b i)
    rw [b.norm_eq_one i, mul_one, mul_one, Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans hH)
  rw [hΔ]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_euclideanSpace_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i)
/-- A minimum of the outward barrier minus a Neumann function is an interior point. -/
lemma penalized_min_mem_domain {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω)
    (hmin : ∀ z ∈ closure Ω, δ * φ x - w x ≤ δ * φ z - w z) :
    x ∈ Ω := by
  by_contra hin
  have hU : HasFDerivWithinAt w (fderivWithin ℝ w (closure Ω) x) (closure Ω) x :=
    ((hw x hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hφ : HasFDerivAt φ (fderiv ℝ φ x) x :=
    ((hΩ.smooth.differentiable (by simp)) x).hasFDerivAt
  have hG : HasFDerivWithinAt (fun z => δ * φ z - w z)
      (δ • fderiv ℝ φ x - fderivWithin ℝ w (closure Ω) x) (closure Ω) x :=
    (hφ.hasFDerivWithinAt.const_mul δ).fun_sub hU
  have hb := boundary_deriv_nonpos hΩ hx hin hG hmin
  have hfr : x ∈ frontier Ω := by
    rw [hΩ.isOpen.frontier_eq]
    exact ⟨hx, hin⟩
  have hpos : 0 < δ * ‖gradient φ x‖ ^ 2 :=
    mul_pos hδ (pow_pos (norm_pos_iff.2
      (hΩ.gradient_ne_zero x (phi_eq_zero hΩ hx hin))) 2)
  have hnonpos : δ * ‖gradient φ x‖ ^ 2 ≤ 0 := by
    simpa only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        fderiv_gradient_self,
      hbc x hfr, sub_zero] using hb
  linarith
/-- The barrier maximum gives a one-sided resolvent bound with an arbitrarily small error. -/
lemma neumann_upper_mul_eps {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {μ F H P : ℝ} (hμ : 0 < μ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    (hF : ∀ z ∈ Ω, μ * w z - Δ w z ≤ F)
    (hH : ∀ z ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H)
    (hP : ∀ z ∈ closure Ω, |φ z| ≤ P)
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) :
    μ * w x ≤ F + δ * ((n : ℝ) * H + μ * P) := by
  have hcompact : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hcont : ContinuousOn (fun z => δ * φ z - w z) (closure Ω) :=
    (((contDiff_infty.1 hΩ.smooth 2).contDiffOn.const_smul δ).sub hw).continuousOn
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨x, hx⟩ hcont
  have hpΩ : p ∈ Ω := penalized_min_mem_domain hΩ hw hbc hδ hp
    (fun z hz => hmin hz)
  have hnhds : closure Ω ∈ 𝓝 p :=
    mem_of_superset (hΩ.isOpen.mem_nhds hpΩ) subset_closure
  have hwp : ContDiffAt ℝ 2 w p := (hw p hp).contDiffAt hnhds
  have hφp : ContDiffAt ℝ 2 φ p := contDiffAt_two_of_smooth hΩ.smooth p
  have hδφp : ContDiffAt ℝ 2 (δ • φ) p := hφp.const_smul δ
  have hlocal : IsLocalMin (fun z => δ * φ z - w z) p := by
    filter_upwards [hnhds] with z hz using hmin hz
  have hLap : 0 ≤ Δ ((δ • φ) - w) p :=
    laplacian_nonneg_of_isLocalMin (hδφp.sub hwp) hlocal
  rw [hδφp.laplacian_sub hwp, laplacian_smul δ hφp] at hLap
  change 0 ≤ δ * Δ φ p - Δ w p at hLap
  have hφLap : Δ φ p ≤ (n : ℝ) * H := laplacian_le_hessian_bound (hH p hp)
  have hδLap := mul_le_mul_of_nonneg_left hφLap hδ.le
  have hpF : μ * w p ≤ F + δ * ((n : ℝ) * H) := by
    linarith [hF p hpΩ]
  have hvalue : w x ≤ w p + δ * P := by
    have hminx : δ * φ p - w p ≤ δ * φ x - w x := hmin hx
    have hpφ := (abs_le.1 (hP p hp)).1
    have hxφ := phi_nonpos hΩ hx
    have hmul₁ := mul_le_mul_of_nonneg_left hpφ hδ.le
    have hmul₂ : δ * φ x ≤ 0 := by
      simpa only [mul_zero] using
        (mul_le_mul_of_nonneg_left hxφ hδ.le)
    nlinarith
  have hvalue' := mul_le_mul_of_nonneg_left hvalue hμ.le
  nlinarith
/-- The one-sided Neumann resolvent bound, requiring no sign hypothesis on the forcing bound. -/
lemma neumann_upper_mul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {μ F : ℝ} (hμ : 0 < μ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    (hF : ∀ z ∈ Ω, μ * w z - Δ w z ≤ F) :
    ∀ x ∈ closure Ω, μ * w x ≤ F := by
  obtain ⟨κ, G, H, P, hκ, hG, hH0, hP0, hκbd, hGbd, hH, hP, hquad⟩ :=
    exists_geometry_constants hΩ
  intro x hx
  let K : ℝ := (n : ℝ) * H + μ * P
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  by_contra hnot
  have hgap : 0 < μ * w x - F := by linarith
  have hden : 0 < K + 1 := by linarith
  let δ : ℝ := (μ * w x - F) / (K + 1)
  have hδ : 0 < δ := div_pos hgap hden
  have heq : δ * (K + 1) = μ * w x - F := by
    dsimp [δ]
    exact div_mul_cancel₀ _ hden.ne'
  have hbound := neumann_upper_mul_eps hΩ hμ hw hbc hF hH hP hδ hx
  change μ * w x ≤ F + δ * K at hbound
  nlinarith
/-- The sharp supremum bound for the positive Neumann resolvent on the closed domain. -/
theorem neumann_abs_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {μ F : ℝ} (hμ : 0 < μ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    (hF : ∀ x ∈ Ω, |μ * w x - Δ w x| ≤ F) :
    ∀ x ∈ closure Ω, |w x| ≤ F / μ := by
  have hbcneg : NeumannBC Ω φ (fun z => -w z) := by
    intro z hz
    have hzcl : z ∈ closure Ω := frontier_subset_closure hz
    rw [fderivWithin_fun_neg (uniqueDiffOn_closure hΩ z hzcl)]
    change -(fderivWithin ℝ w (closure Ω) z (gradient φ z)) = 0
    rw [hbc z hz, neg_zero]
  have hFneg : ∀ z ∈ Ω, μ * (-w z) - Δ (fun y => -w y) z ≤ F := by
    intro z hz
    have hΔ : Δ (fun y => -w y) z = -(Δ w z) :=
      congrFun (laplacian_neg (f := w)) z
    rw [hΔ]
    have hb := (abs_le.1 (hF z hz)).1
    nlinarith
  intro x hx
  have hplus := neumann_upper_mul hΩ hμ hw hbc
    (fun z hz => (abs_le.1 (hF z hz)).2) x hx
  have hminus := neumann_upper_mul hΩ hμ hw.neg hbcneg hFneg x hx
  apply (le_div_iff₀ hμ).2
  rcases le_total 0 (w x) with hw0 | hw0
  · simpa only [abs_of_nonneg hw0, mul_comm] using hplus
  · simpa only [abs_of_nonpos hw0, mul_comm] using hminus
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- Bounds for the quadratic modulus and its first derivative on the relevant interval. -/
lemma lipModulus_bounds {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hrD : r ≤ D) :
    (3 / 4 : ℝ) * r ≤ lipModulus D r ∧ lipModulus D r ≤ r ∧
      0 ≤ 1 - r / (2 * D) ∧ 1 - r / (2 * D) ≤ 1 := by
  have hq0 : 0 ≤ r ^ 2 / (4 * D) := div_nonneg (sq_nonneg r) (by positivity)
  have hq : r ^ 2 / (4 * D) ≤ r / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * D)).2
    nlinarith [mul_nonneg hr (sub_nonneg.2 hrD)]
  have ht0 : 0 ≤ r / (2 * D) := div_nonneg hr (by positivity)
  have ht : r / (2 * D) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * D)).2
    nlinarith
  dsimp [lipModulus]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Geometry constants also control differences of the first derivative and the diameter.
The derivative estimate is taken on an enclosing ball, without assuming convexity of the domain. -/
theorem exists_lip_geometry_constants {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ κ G H P D : ℝ, 0 < κ ∧ 0 ≤ G ∧ 0 ≤ H ∧ 0 ≤ P ∧ 1 ≤ D ∧
      (∀ x ∈ closure Ω, x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ G) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) ∧
      (∀ x ∈ closure Ω, |φ x| ≤ P) ∧
      (∀ x ∈ closure Ω, x ∉ Ω → ∀ y ∈ closure Ω,
        -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y)) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ H * ‖x - y‖) ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := by
  obtain ⟨κ, G, H, P, hκ, hG, hH, hP, hκb, hGb, hHb, hPb, hquad⟩ :=
    exists_geometry_constants hΩ
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨ρ, hρ⟩ :=
    hcl.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hD1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (contDiff_infty.1 hΩ.smooth 2).fderiv_right (by norm_num)
  obtain ⟨J, hJ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).exists_bound_of_continuousOn
      (hD1.continuous_fderiv (by norm_num)).continuousOn
  have hJb : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ |J| :=
    fun z hz => (hJ z hz).trans (le_abs_self J)
  have hnorm : ∀ x ∈ closure Ω, ‖x‖ ≤ |ρ| := by
    intro x hx
    have h := hρ hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_abs_self ρ)
  refine ⟨κ, G, H + |J|, P, 2 * (|ρ| + 1), hκ, hG,
    add_nonneg hH (abs_nonneg J), hP, by nlinarith [abs_nonneg ρ],
    hκb, hGb, ?_, hPb, ?_, ?_, ?_⟩
  · intro x hx
    exact (hHb x hx).trans (le_add_of_nonneg_right (abs_nonneg J))
  · intro x hx hx' y hy
    have hle : H * ‖x - y‖ ^ 2 ≤ (H + |J|) * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg J)) (sq_nonneg _)
    exact (neg_le_neg hle).trans (hquad x hx hx' y hy)
  · intro x hx y hy
    have h := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
        (f := fderiv ℝ φ) (f' := fderiv ℝ (fderiv ℝ φ)) (C := |J|)
        (fun z _ => ((hD1.differentiable (by norm_num)) z).hasFDerivAt.hasFDerivWithinAt)
        hJb (hρ hy) (hρ hx)
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hH) (norm_nonneg _))
  · intro x hx y hy
    have h := norm_sub_le x y
    have hx' := hnorm x hx
    have hy' := hnorm y hy
    nlinarith
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- The exponential factor is uniformly positive and at most one on the closed domain. -/
lemma lip_weight_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {lam P : ℝ} (hlam : 0 ≤ lam)
    (hP : ∀ x ∈ closure Ω, |φ x| ≤ P)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    Real.exp (-2 * lam * P) ≤ Real.exp (lam * (φ x + φ y)) ∧
      Real.exp (lam * (φ x + φ y)) ≤ 1 := by
  constructor
  · apply Real.exp_le_exp.2
    have hx' := (abs_le.1 (hP x hx)).1
    have hy' := (abs_le.1 (hP y hy)).1
    have h := mul_le_mul_of_nonneg_left (show -2 * P ≤ φ x + φ y by linarith) hlam
    nlinarith
  · have hsum : φ x + φ y ≤ 0 := add_nonpos (phi_nonpos hΩ hx) (phi_nonpos hΩ hy)
    have h := Real.exp_le_exp.2 (mul_nonpos_of_nonneg_of_nonpos hlam hsum)
    simpa only [Real.exp_zero] using h
/-- A fixed positive separation threshold makes the second-order bracket negative. -/
lemma lip_small_bracket {D K r : ℝ} (hD : 0 < D) (hK : 0 ≤ K)
    (hr : r < 1 / (D * (K + 1))) :
    -2 / D + K * r ≤ -1 / D := by
  let δ : ℝ := 1 / (D * (K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (D * (K + 1)) = 1 := by
    dsimp [δ]
    exact div_mul_cancel₀ _ (by positivity)
  have hδK : K * δ ≤ 1 / D := by
    apply (le_div_iff₀ hD).2
    nlinarith [mul_nonneg hδ.le hD.le]
  have hrδ : r ≤ δ := le_of_lt hr
  have hKr := (mul_le_mul_of_nonneg_left hrδ hK).trans hδK
  have htwo : -2 / D = -(1 / D) - 1 / D := by ring
  have hone : -1 / D = -(1 / D) := by ring
  rw [htwo, hone]
  linarith
/-- On the diameter interval the quadratic penalty is bounded by its linear counterpart. -/
lemma lipPen_le_linear {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {A lam D : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hA : 0 ≤ A) (hD : 0 < D) (hrD : ‖x - y‖ ≤ D)
    (hE : Real.exp (lam * (φ x + φ y)) ≤ 1) :
    lipPen φ A lam D x y ≤ A * ‖x - y‖ := by
  have hω := (lipModulus_bounds hD (norm_nonneg _) hrD).2.1
  have h := mul_le_mul hω hE (Real.exp_pos _).le (norm_nonneg (x - y))
  have h' := mul_le_mul_of_nonneg_left h hA
  simpa only [lipPen, mul_one] using h'
/-- A constant depending only on the domain and the positive resolvent parameter
controls all differences of Neumann functions by their residual bound. -/
theorem exists_neumann_lipschitz_values {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (F : ℝ),
      ContDiffOn ℝ 2 w (closure Ω) → NeumannBC Ω φ w →
      (∀ x ∈ Ω, |μ * w x - Δ w x| ≤ F) →
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |w x - w y| ≤ C * F * ‖x - y‖ := by
  classical
  rcases Ω.eq_empty_or_nonempty with hEmpty | hne
  · refine ⟨0, le_rfl, ?_⟩
    intro w F hw hbc hF
    simp [hEmpty]
  obtain ⟨κ, G, H, P, D, hκ, hG, hH, hP, hD1,
    hκb, hGb, hHb, hPb, hquad, hgrad, hdiam⟩ := exists_lip_geometry_constants hΩ
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  let lam : ℝ := (2 * H + 1) / κ
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlamκ : lam * κ = 2 * H + 1 := by
    dsimp [lam]
    exact div_mul_cancel₀ _ hκ.ne'
  have hlarge : 2 * H < lam * κ := by rw [hlamκ]; linarith
  let K : ℝ := (4 + 2 * (n : ℝ)) * lam * H + 4 * (n : ℝ) * lam ^ 2 * G ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ : ℝ := 1 / (D * (K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let E₀ : ℝ := Real.exp (-2 * lam * P)
  have hE₀ : 0 < E₀ := Real.exp_pos _
  let C : ℝ := (4 / (μ * δ) + 4 * D + 1) / E₀
  have hC : 0 < C := by dsimp [C]; positivity
  have hCE : C * E₀ = 4 / (μ * δ) + 4 * D + 1 := by
    dsimp [C]
    exact div_mul_cancel₀ _ hE₀.ne'
  have hCfar : 4 / (μ * δ) ≤ C * E₀ := by rw [hCE]; linarith
  have hCforce : 4 * D ≤ C * E₀ := by
    rw [hCE]
    have hnonneg : 0 ≤ 4 / (μ * δ) := by positivity
    linarith
  have hsmall : ∀ r : ℝ, r < δ →
      -2 / D + (((4 + 2 * (n : ℝ)) * lam * H +
        4 * (n : ℝ) * lam ^ 2 * G ^ 2) * r) ≤ -1 / D := by
    intro r hr
    exact lip_small_bracket hD hK hr
  refine ⟨C, hC.le, ?_⟩
  intro w F hw hbc hF
  obtain ⟨z, hz⟩ := hne
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF z hz)
  have hsup := neumann_abs_le hΩ hμ hw hbc hF
  by_cases hFzero : F = 0
  · have hwzero : ∀ x ∈ closure Ω, w x = 0 := by
      intro x hx
      have habs : |w x| ≤ 0 := by simpa only [hFzero, zero_div] using hsup x hx
      exact abs_eq_zero.1 (le_antisymm habs (abs_nonneg _))
    intro x hx y hy
    rw [hwzero x hx, hwzero y hy]
    simp [hFzero]
  have hFpos : 0 < F := by
    rcases lt_or_eq_of_le hF0 with h | h
    · exact h
    · exact (hFzero h.symm).elim
  have hfar : 2 * F / μ ≤ (C * F) * E₀ * (δ / 2) := by
    have h := mul_le_mul_of_nonneg_right hCfar
      (show 0 ≤ F * δ / 2 by positivity)
    have heq : (4 / (μ * δ)) * (F * δ / 2) = 2 * F / μ := by
      field_simp [hμ.ne', hδ.ne']
      ring
    rw [heq] at h
    exact h.trans_eq (by ring)
  have hforce : 4 * F ≤ (C * F) * E₀ / D := by
    apply (le_div_iff₀ hD).2
    have h := mul_le_mul_of_nonneg_right hCforce hFpos.le
    nlinarith only [h]
  have hdir := lip_doubled_nonpos hΩ hμ hF0 hw hbc hF hsup
    (A := C * F) (δ := δ) (E₀ := E₀)
    (mul_pos hC hFpos) hlam.le hH hD hδ hlarge
    hκb hGb hHb hquad hgrad hdiam
    (fun x hx y hy => (lip_weight_bounds hΩ hlam.le hPb hx hy).1)
    hfar hforce hsmall
  intro x hx y hy
  have hxy : w x - w y ≤ C * F * ‖x - y‖ :=
    (hdir x hx y hy).trans (lipPen_le_linear (mul_nonneg hC.le hF0) hD
      (hdiam x hx y hy) (lip_weight_bounds hΩ hlam.le hPb hx hy).2)
  have hyx : w y - w x ≤ C * F * ‖y - x‖ :=
    (hdir y hy x hx).trans (lipPen_le_linear (mul_nonneg hC.le hF0) hD
      (hdiam y hy x hx) (lip_weight_bounds hΩ hlam.le hPb hy hx).2)
  rw [norm_sub_rev y x] at hyx
  exact abs_le.2 ⟨by linarith, hxy⟩
/-- A Lipschitz estimate on the closure bounds the ordinary derivative at every
interior point. -/
lemma norm_fderiv_le_of_lipschitz_on_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |w x - w y| ≤ K * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ‖fderiv ℝ w x‖ ≤ K := by
  apply norm_fderiv_le_of_lip' ℝ hK
  filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
  simpa only [Real.norm_eq_abs] using
    hlip y (subset_closure hy) x (subset_closure hx)
/-- The derivative bound obtained from a Lipschitz estimate in the interior
extends to the boundary by continuity of the derivative within the closure. -/
lemma norm_fderivWithin_le_of_lipschitz_on_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |w x - w y| ≤ K * ‖x - y‖) :
    ∀ x ∈ closure Ω, ‖fderivWithin ℝ w (closure Ω) x‖ ≤ K := by
  have hinterior : ∀ x ∈ Ω,
      ‖fderivWithin ℝ w (closure Ω) x‖ ≤ K := by
    intro x hx
    have hnhds : closure Ω ∈ 𝓝 x :=
      mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
    rw [fderivWithin_of_mem_nhds hnhds]
    exact norm_fderiv_le_of_lipschitz_on_closure hΩ hK hlip hx
  have hcontinuous : ContinuousOn
      (fun x => ‖fderivWithin ℝ w (closure Ω) x‖) (closure Ω) :=
    (hw.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ)
      (by norm_num)).norm
  intro x hx
  exact le_on_closure hinterior hcontinuous continuousOn_const hx
/-- The positive Neumann resolvent has uniform Lipschitz and derivative bounds
on the closure, with a constant independent of the function and its residual bound. -/
theorem exists_neumann_lipschitz {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (F : ℝ),
      ContDiffOn ℝ 2 w (closure Ω) → NeumannBC Ω φ w →
      (∀ x ∈ Ω, |μ * w x - Δ w x| ≤ F) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |w x - w y| ≤ C * F * ‖x - y‖) ∧
      ∀ x ∈ closure Ω, ‖fderivWithin ℝ w (closure Ω) x‖ ≤ C * F := by
  obtain ⟨C, hC, hL⟩ := exists_neumann_lipschitz_values hΩ hμ
  refine ⟨C, hC, ?_⟩
  intro w F hw hbc hF
  have hlip := hL w F hw hbc hF
  refine ⟨hlip, ?_⟩
  rcases Ω.eq_empty_or_nonempty with hEmpty | hne
  · simp [hEmpty]
  obtain ⟨z, hz⟩ := hne
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF z hz)
  exact norm_fderivWithin_le_of_lipschitz_on_closure hΩ hw
    (mul_nonneg hC hF0) hlip
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped Topology
namespace Chemotaxis.HigherDim
/-- The Euclidean space of dimension n. -/
 abbrev SignalEstimateE (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The closure of an open set is a neighborhood of each interior point. -/
 lemma se_closure_nhds {n : ℕ} {Ω : Set (SignalEstimateE n)}
    (ho : IsOpen Ω) {x : SignalEstimateE n} (hx : x ∈ Ω) :
    closure Ω ∈ 𝓝 x :=
  mem_of_superset (ho.mem_nhds hx) subset_closure
/-- A function twice smooth on the closure is twice smooth at interior points. -/
 lemma se_interior_cd {n : ℕ} {Ω : Set (SignalEstimateE n)}
    (ho : IsOpen Ω) {f : SignalEstimateE n → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure Ω)) {x : SignalEstimateE n} (hx : x ∈ Ω) :
    ContDiffAt ℝ 2 f x :=
  hf.contDiffAt (se_closure_nhds ho hx)
/-- The difference of two twice smooth Neumann functions has Neumann data. -/
 lemma se_neumann_sub {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : SignalEstimateE n → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure Ω)) (hg : ContDiffOn ℝ 2 g (closure Ω))
    (hfb : NeumannBC Ω φ f) (hgb : NeumannBC Ω φ g) :
    NeumannBC Ω φ (fun y => f y - g y) := by
  intro x hx
  have hxc : x ∈ closure Ω := frontier_subset_closure hx
  change fderivWithin ℝ (fun y => f y - g y) (closure Ω) x (gradient φ x) = 0
  rw [fderivWithin_fun_sub (uniqueDiffOn_closure hΩ _ hxc)
    (hf.differentiableOn (by norm_num) x hxc)
    (hg.differentiableOn (by norm_num) x hxc)]
  change fderivWithin ℝ f (closure Ω) x (gradient φ x) -
    fderivWithin ℝ g (closure Ω) x (gradient φ x) = 0
  rw [hfb x hx, hgb x hx, sub_self]
/-- Subtracting a constant preserves Neumann data, even without a uniqueness hypothesis. -/
 lemma se_neumann_shift {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} {f : SignalEstimateE n → ℝ}
    (hf : NeumannBC Ω φ f) (a : ℝ) :
    NeumannBC Ω φ (fun x => f x - a) := by
  intro x hx
  change fderivWithin ℝ (fun y => f y - a) (closure Ω) x (gradient φ x) = 0
  rw [fderivWithin_sub_const]
  exact hf x hx
/-- The Laplacian of a shifted potential equals that of the original potential. -/
 lemma se_lap_shift {n : ℕ} {f : SignalEstimateE n → ℝ}
    {x : SignalEstimateE n} (hf : ContDiffAt ℝ 2 f x) (a : ℝ) :
    Δ (fun y => f y - a) x = Δ f x := by
  have hc : ContDiffAt ℝ 2 (fun _ : SignalEstimateE n => a) x := by fun_prop
  change Δ (f - (fun _ : SignalEstimateE n => a)) x = Δ f x
  rw [hf.laplacian_sub hc, InnerProductSpace.laplacian_const]
  simp
/-- The gradient and the Fréchet derivative have the same norm. -/
 lemma se_gradient_norm {n : ℕ} (f : SignalEstimateE n → ℝ)
    (x : SignalEstimateE n) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (SignalEstimateE n)).symm.norm_map _
/-- The gradient of a difference is the difference of the gradients. -/
 lemma se_gradient_sub {n : ℕ} {f g : SignalEstimateE n → ℝ}
    {x : SignalEstimateE n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  unfold gradient
  rw [fderiv_fun_sub hf hg]
  exact (InnerProductSpace.toDual ℝ (SignalEstimateE n)).symm.map_sub _ _
/-- Rewrite the signal equation with its positive elliptic operator on the left. -/
 lemma se_signal_eq {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} {P : Parameters} {u v : SignalEstimateE n → ℝ}
    (hv : IsSignal Ω φ P u v) {x : SignalEstimateE n} (hx : x ∈ Ω) :
    P.μ * v x - Δ v x = P.ν * u x ^ P.γ := by
  linarith only [hv.equation x hx]
/-- Nonnegative bounded density produces a nonnegative bounded source. -/
 lemma se_source_range (P : Parameters) {z M : ℝ}
    (hz : 0 ≤ z) (hzM : z ≤ M) :
    0 ≤ P.ν * z ^ P.γ ∧ P.ν * z ^ P.γ ≤ P.ν * M ^ P.γ :=
  ⟨mul_nonneg P.ν_pos.le (Real.rpow_nonneg hz _),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hzM P.γ_pos.le) P.ν_pos.le⟩
/-- Two numbers in the same nonnegative interval differ by at most its length. -/
 lemma se_abs_sub_bound {a b F : ℝ}
    (ha : 0 ≤ a ∧ a ≤ F) (hb : 0 ≤ b ∧ b ≤ F) : |a - b| ≤ F := by
  rcases ha with ⟨ha₀, ha₁⟩
  rcases hb with ⟨hb₀, hb₁⟩
  rw [abs_le]
  constructor
  · linarith only [ha₀, hb₁]
  · linarith only [ha₁, hb₀]
/-- Subtracting half the maximal constant solution yields the signal range. -/
 lemma se_signal_range {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    {P : Parameters} {M : ℝ} {u v : SignalEstimateE n → ℝ}
    (hv : IsSignal Ω φ P u v) (hu : ∀ x ∈ closure Ω, 0 ≤ u x ∧ u x ≤ M) :
    ∀ x ∈ closure Ω, 0 ≤ v x ∧ P.μ * v x ≤ P.ν * M ^ P.γ := by
  let F := P.ν * M ^ P.γ
  let a := F / 2 / P.μ
  let w : SignalEstimateE n → ℝ := fun y => v y - a
  have ha : a * P.μ = F / 2 := div_mul_cancel₀ _ P.μ_pos.ne'
  have hconst : ContDiffOn ℝ 2 (fun _ : SignalEstimateE n => a) (closure Ω) := by
    fun_prop
  have hw : ContDiffOn ℝ 2 w (closure Ω) := hv.contDiffOn.sub hconst
  have hbc : NeumannBC Ω φ w := se_neumann_shift hv.neumann a
  have hforce : ∀ x ∈ Ω, |P.μ * w x - Δ w x| ≤ F / 2 := by
    intro x hx
    have hsrc := se_source_range P (hu x (subset_closure hx)).1
      (hu x (subset_closure hx)).2
    have hlap : Δ w x = Δ v x :=
      se_lap_shift (se_interior_cd hΩ.isOpen hv.contDiffOn hx) a
    have he : P.μ * w x - Δ w x = P.ν * u x ^ P.γ - F / 2 := by
      calc
        P.μ * w x - Δ w x = (P.μ * v x - Δ v x) - a * P.μ := by
          rw [hlap]
          change P.μ * (v x - a) - Δ v x = _
          ring
        _ = _ := by rw [se_signal_eq hv hx, ha]
    rw [he, abs_le]
    change 0 ≤ P.ν * u x ^ P.γ ∧ P.ν * u x ^ P.γ ≤ F at hsrc
    constructor
    · linarith only [hsrc.1]
    · linarith only [hsrc.2]
  intro x hx
  have hh : |w x| ≤ a := neumann_abs_le hΩ P.μ_pos hw hbc hforce x hx
  change |v x - a| ≤ a at hh
  obtain ⟨hlo, hhi⟩ := abs_le.mp hh
  constructor
  · linarith only [hlo]
  · have hmul := mul_le_mul_of_nonneg_right hhi P.μ_pos.le
    change P.μ * v x ≤ F
    nlinarith only [hmul, ha]
/-- A nonpositive power of a number at least one belongs to the unit interval. -/
 lemma se_weight_range {t p : ℝ} (ht : 1 ≤ t) (hp : p ≤ 0) :
    0 ≤ t ^ p ∧ t ^ p ≤ 1 :=
  ⟨Real.rpow_nonneg (zero_le_one.trans ht) _, Real.rpow_le_one_of_one_le_of_nonpos ht hp⟩
/-- Scalar estimates for the sensitivity field and its divergence. -/
 lemma se_field_bounds {n : ℕ} (P : Parameters)
    {u v : SignalEstimateE n → ℝ} {x : SignalEstimateE n} {B F : ℝ}
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hv : 0 ≤ v x)
    (hd : ‖gradient v x‖ ≤ B) (hsrc : |P.μ * v x - P.ν * u x ^ P.γ| ≤ F) :
    ‖signalField P v x‖ ≤ B + F + P.β * B ^ 2 ∧
      |signalDivergence P u v x| ≤ B + F + P.β * B ^ 2 := by
  let a := (1 + v x) ^ (-P.β)
  let b := (1 + v x) ^ (-P.β - 1)
  let d := ‖gradient v x‖
  have hd₀ : 0 ≤ d := norm_nonneg _
  have hd₁ : d ≤ B := hd
  have hbase : 1 ≤ 1 + v x := by linarith
  have ha : 0 ≤ a ∧ a ≤ 1 := se_weight_range hbase (neg_nonpos.mpr P.β_nonneg)
  have hb : 0 ≤ b ∧ b ≤ 1 := se_weight_range hbase (by linarith [P.β_nonneg])
  have hβB : 0 ≤ P.β * B ^ 2 := mul_nonneg P.β_nonneg (sq_nonneg B)
  constructor
  · unfold signalField
    change ‖a • gradient v x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    calc
      a * ‖gradient v x‖ ≤ 1 * d := mul_le_mul_of_nonneg_right ha.2 hd₀
      _ = d := one_mul _
      _ ≤ B := hd₁
      _ ≤ B + F + P.β * B ^ 2 := by linarith only [hF, hβB]
  · have hfirst : |a * (P.μ * v x - P.ν * u x ^ P.γ)| ≤ F := by
      rw [abs_mul, abs_of_nonneg ha.1]
      calc
        a * |P.μ * v x - P.ν * u x ^ P.γ| ≤ a * F :=
          mul_le_mul_of_nonneg_left hsrc ha.1
        _ ≤ 1 * F := mul_le_mul_of_nonneg_right ha.2 hF
        _ = F := one_mul _
    have hdsq : d ^ 2 ≤ B ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul hd₁ hd₁ hd₀ hB
    have hsecond₀ : 0 ≤ P.β * b * d ^ 2 :=
      mul_nonneg (mul_nonneg P.β_nonneg hb.1) (sq_nonneg d)
    have hsecond₁ : P.β * b * d ^ 2 ≤ P.β * B ^ 2 := by
      calc
        P.β * b * d ^ 2 ≤ (P.β * 1) * d ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb.2 P.β_nonneg) (sq_nonneg d)
        _ = P.β * d ^ 2 := by rw [mul_one]
        _ ≤ P.β * B ^ 2 := mul_le_mul_of_nonneg_left hdsq P.β_nonneg
    obtain ⟨hfirst₀, hfirst₁⟩ := abs_le.mp hfirst
    unfold signalDivergence
    change |a * (P.μ * v x - P.ν * u x ^ P.γ) - P.β * b * d ^ 2| ≤ _
    rw [abs_le]
    constructor
    · linarith only [hfirst₀, hsecond₁, hB]
    · linarith only [hfirst₁, hsecond₀, hB, hβB]
/-- The signal is nonnegative and its sensitivity field and divergence are uniformly bounded. -/
theorem exists_signal_bound {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, IsSignal Ω φ P u v →
      (∀ x ∈ closure Ω, 0 ≤ u x ∧ u x ≤ M) →
      (∀ x ∈ closure Ω, 0 ≤ v x) ∧
      ∀ x ∈ Ω, ‖signalField P v x‖ ≤ K ∧ |signalDivergence P u v x| ≤ K := by
  obtain ⟨C, hC, hLip⟩ := exists_neumann_lipschitz hΩ P.μ_pos
  let F := P.ν * M ^ P.γ
  let B := C * F
  have hF : 0 ≤ F := mul_nonneg P.ν_pos.le (Real.rpow_nonneg hM _)
  have hB : 0 ≤ B := mul_nonneg hC hF
  refine ⟨B + F + P.β * B ^ 2, ?_, ?_⟩
  · exact add_nonneg (add_nonneg hB hF) (mul_nonneg P.β_nonneg (sq_nonneg B))
  intro u v hv hu
  have hvr := se_signal_range hΩ hv hu
  have hforce : ∀ x ∈ Ω, |P.μ * v x - Δ v x| ≤ F := by
    intro x hx
    rw [se_signal_eq hv hx]
    have hp := se_source_range P (hu x (subset_closure hx)).1
      (hu x (subset_closure hx)).2
    rw [abs_of_nonneg hp.1]
    exact hp.2
  have hgrad := (hLip v F hv.contDiffOn hv.neumann hforce).2
  refine ⟨fun x hx => (hvr x hx).1, ?_⟩
  intro x hx
  have hxc : x ∈ closure Ω := subset_closure hx
  have hd : ‖gradient v x‖ ≤ B := by
    rw [se_gradient_norm, ← fderivWithin_of_mem_nhds (se_closure_nhds hΩ.isOpen hx)]
    exact hgrad x hxc
  have hμv : 0 ≤ P.μ * v x ∧ P.μ * v x ≤ F :=
    ⟨mul_nonneg P.μ_pos.le (hvr x hxc).1, (hvr x hxc).2⟩
  have hsrc := se_abs_sub_bound hμv (se_source_range P (hu x hxc).1 (hu x hxc).2)
  exact se_field_bounds P hB hF (hvr x hxc).1 hd hsrc
/-- The difference of signals satisfies the equation with the difference of their sources. -/
 lemma se_difference_eq {n : ℕ} {Ω : Set (SignalEstimateE n)}
    {φ : SignalEstimateE n → ℝ} (ho : IsOpen Ω) {P : Parameters}
    {u v g V : SignalEstimateE n → ℝ} (hv : IsSignal Ω φ P u v)
    (hV : IsSignal Ω φ P g V) {x : SignalEstimateE n} (hx : x ∈ Ω) :
    P.μ * (v x - V x) - Δ (fun y => v y - V y) x =
      P.ν * (u x ^ P.γ - g x ^ P.γ) := by
  have hvx := se_interior_cd ho hv.contDiffOn hx
  have hVx := se_interior_cd ho hV.contDiffOn hx
  change P.μ * (v x - V x) - Δ (v - V) x = _
  rw [hvx.laplacian_sub hVx]
  calc
    P.μ * (v x - V x) - (Δ v x - Δ V x) =
        (P.μ * v x - Δ v x) - (P.μ * V x - Δ V x) := by ring
    _ = _ := by
      rw [se_signal_eq hv hx, se_signal_eq hV hx]
      ring
/-- An error budget for the interior gradient estimate. -/
 lemma se_choose_s (n : ℕ) {r μ η : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ s ≤ η ∧ 8 * (n : ℝ) / r * s + r / 2 * (μ * s) ≤ η / 2 := by
  let D := 8 * (n : ℝ) / r + r / 2 * μ
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hden : 0 < 2 * (1 + D) := by linarith only [hD]
  let s := η / (2 * (1 + D))
  have hs : 0 < s := div_pos hη hden
  have he : s * (2 * (1 + D)) = η := div_mul_cancel₀ _ hden.ne'
  refine ⟨s, hs, ?_, ?_⟩
  · nlinarith only [he, mul_nonneg hD hs.le, hs.le]
  · calc
      8 * (n : ℝ) / r * s + r / 2 * (μ * s) = D * s := by
        dsimp [D]
        ring
      _ ≤ η / 2 := by nlinarith only [he, hs.le]
/-- The local source budget has a positive density threshold. -/
 lemma se_choose_local_delta (P : Parameters) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ r / 2 * (P.ν * d ^ P.γ) = η / 2 := by
  let q := η / (r * P.ν)
  have hq : 0 < q := div_pos hη (mul_pos hr P.ν_pos)
  let d := q ^ (P.γ⁻¹)
  have hd : 0 < d := Real.rpow_pos_of_pos hq _
  have hp : d ^ P.γ = q := Real.rpow_inv_rpow hq.le P.γ_pos.ne'
  have hqeq : q * (r * P.ν) = η :=
    div_mul_cancel₀ _ (mul_ne_zero hr.ne' P.ν_pos.ne')
  refine ⟨d, hd, ?_⟩
  rw [hp]
  calc
    r / 2 * (P.ν * q) = q * (r * P.ν) / 2 := by ring
    _ = η / 2 := by rw [hqeq]
/-- Small integral density error and small local density give signal and gradient closeness. -/
theorem exists_signal_close {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) {M r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hball : Metric.closedBall x₀ r ⊆ Ω)
    {g V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsSignal Ω φ P g V)
    (hg : ContinuousOn g (closure Ω)) (hgM : ∀ x ∈ closure Ω, 0 ≤ g x ∧ g x ≤ M)
    (hg0 : ∀ x ∈ Metric.closedBall x₀ r, g x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : EuclideanSpace ℝ (Fin n) → ℝ, IsSignal Ω φ P u v →
      ContinuousOn u (closure Ω) → (∀ x ∈ closure Ω, 0 ≤ u x ∧ u x ≤ M) →
      (∫ x in Ω, |u x - g x|) ≤ δ → (∀ x ∈ Metric.ball x₀ r, u x ≤ δ) →
      (∀ x ∈ closure Ω, |v x - V x| ≤ η) ∧
      ∀ x ∈ Metric.ball x₀ (r / 2), ‖gradient v x - gradient V x‖ ≤ η := by
  have hx₀ : x₀ ∈ closure Ω :=
    subset_closure (hball (Metric.mem_closedBall_self hr.le))
  have hM : 0 ≤ M := (hgM x₀ hx₀).1.trans (hgM x₀ hx₀).2
  have hballΩ : Metric.ball x₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hball
  let F := P.ν * M ^ P.γ
  have hF : 0 ≤ F := mul_nonneg P.ν_pos.le (Real.rpow_nonneg hM _)
  obtain ⟨C, hC, hLip⟩ := exists_neumann_lipschitz hΩ P.μ_pos
  obtain ⟨s, hs, hsη, hsbound⟩ := se_choose_s n hr P.μ_pos hη
  obtain ⟨ε, hε, hsmall⟩ := exists_neumann_small hΩ
    (μ := P.μ) (A := C * F) (η := s) P.μ_pos (mul_nonneg hC hF) hs
  obtain ⟨d₁, hd₁, hpower⟩ := exists_integral_rpow_sub_small
    (γ := P.γ) (M := M) (η := ε / P.ν)
    hΩ.isOpen hΩ.isBounded P.γ_pos (div_pos hε P.ν_pos)
  obtain ⟨d₂, hd₂, hlocalbudget⟩ := se_choose_local_delta P hr hη
  let δ := min d₁ d₂
  refine ⟨δ, lt_min hd₁ hd₂, ?_⟩
  intro u v hv hu huM hL1 hlocal
  let w : SignalEstimateE n → ℝ := fun x => v x - V x
  have hw : ContDiffOn ℝ 2 w (closure Ω) := hv.contDiffOn.sub hV.contDiffOn
  have hbc : NeumannBC Ω φ w :=
    se_neumann_sub hΩ hv.contDiffOn hV.contDiffOn hv.neumann hV.neumann
  have heq (x : SignalEstimateE n) (hx : x ∈ Ω) :
      P.μ * w x - Δ w x = P.ν * (u x ^ P.γ - g x ^ P.γ) :=
    se_difference_eq hΩ.isOpen hv hV hx
  have hforce : ∀ x ∈ Ω, |P.μ * w x - Δ w x| ≤ F := by
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    have h₁ := se_source_range P (huM x hxc).1 (huM x hxc).2
    have h₂ := se_source_range P (hgM x hxc).1 (hgM x hxc).2
    rw [heq x hx, mul_sub]
    exact se_abs_sub_bound h₁ h₂
  have hwlip := (hLip w F hw hbc hforce).1
  have hpowint : (∫ x in Ω, |u x ^ P.γ - g x ^ P.γ|) ≤ ε / P.ν :=
    hpower u g hu hg huM hgM (hL1.trans (min_le_left d₁ d₂))
  have hintegral : (∫ x in Ω, |P.μ * w x - Δ w x|) ≤ ε := by
    calc
      (∫ x in Ω, |P.μ * w x - Δ w x|) =
          (∫ x in Ω, P.ν * |u x ^ P.γ - g x ^ P.γ|) := by
        apply setIntegral_congr_fun hΩ.isOpen.measurableSet
        intro x hx
        change |P.μ * w x - Δ w x| = P.ν * |u x ^ P.γ - g x ^ P.γ|
        rw [heq x hx, abs_mul, abs_of_pos P.ν_pos]
      _ = P.ν * (∫ x in Ω, |u x ^ P.γ - g x ^ P.γ|) := integral_const_mul _ _
      _ ≤ P.ν * (ε / P.ν) := mul_le_mul_of_nonneg_left hpowint P.ν_pos.le
      _ = ε := by
        rw [mul_comm, div_mul_cancel₀ _ P.ν_pos.ne']
  have hws : ∀ x ∈ closure Ω, |w x| ≤ s := hsmall w hw hbc hwlip hintegral
  have hlocalforce : ∀ x ∈ Metric.ball x₀ r,
      |P.μ * w x - Δ w x| ≤ P.ν * d₂ ^ P.γ := by
    intro x hx
    have hxu : 0 ≤ u x := (huM x (subset_closure (hballΩ hx))).1
    have hxu₂ : u x ≤ d₂ := (hlocal x hx).trans (min_le_right d₁ d₂)
    rw [heq x (hballΩ hx), hg0 x (Metric.ball_subset_closedBall hx),
      Real.zero_rpow P.γ_pos.ne', sub_zero,
      abs_of_nonneg (mul_nonneg P.ν_pos.le (Real.rpow_nonneg hxu _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hxu hxu₂ P.γ_pos.le) P.ν_pos.le
  have hlocalcd : ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ 2 w x :=
    fun x hx => se_interior_cd hΩ.isOpen hw (hballΩ hx)
  have hlocals : ∀ x ∈ Metric.ball x₀ r, |w x| ≤ s :=
    fun x hx => hws x (subset_closure (hballΩ hx))
  have hh : 0 ≤ P.ν * d₂ ^ P.γ :=
    mul_nonneg P.ν_pos.le (Real.rpow_nonneg hd₂.le _)
  have hgrad := interior_gradient_bound (x₀ := x₀) (R := r) (μ := P.μ)
    (s := s) (h := P.ν * d₂ ^ P.γ) hr P.μ_pos hs.le hh hlocalcd hlocals hlocalforce
  have hfinal : 8 * (n : ℝ) / r * s + r / 2 * (P.μ * s + P.ν * d₂ ^ P.γ) ≤ η := by
    calc
      _ = (8 * (n : ℝ) / r * s + r / 2 * (P.μ * s)) +
          r / 2 * (P.ν * d₂ ^ P.γ) := by ring
      _ ≤ η := by
        rw [hlocalbudget]
        linarith only [hsbound]
  refine ⟨fun x hx => (hws x hx).trans hsη, ?_⟩
  intro x hx
  have hxΩ : x ∈ Ω :=
    hballΩ (Metric.ball_subset_ball (show r / 2 ≤ r by linarith) hx)
  have hvx := (se_interior_cd hΩ.isOpen hv.contDiffOn hxΩ).differentiableAt
    (by norm_num)
  have hVx := (se_interior_cd hΩ.isOpen hV.contDiffOn hxΩ).differentiableAt
    (by norm_num)
  rw [← se_gradient_sub hvx hVx, se_gradient_norm]
  exact (hgrad x hx).trans hfinal
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
open scoped Topology
namespace Chemotaxis.HigherDim
/-- Constancy outside an interior compact set gives local constancy at the frontier. -/
 lemma nsp_eventually_constant {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : ℝ}
    (hf : ∀ x, x ∉ K → f x = z) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) :
    f =ᶠ[𝓝 x] fun _ => z := by
  have hxΩ : x ∉ Ω := by
    rw [hΩ.frontier_eq] at hx
    exact hx.2
  have hxK : x ∈ Kᶜ := fun h => hxΩ (hKΩ h)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
  exact hf y hy
/-- Constancy off an interior compact set makes both derivatives vanish at the frontier. -/
 lemma nsp_boundary_zero {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : ℝ}
    (hf : ∀ x, x ∉ K → f x = z) :
    ∀ x ∈ frontier Ω, fderiv ℝ f x = 0 ∧
      fderivWithin ℝ f (closure Ω) x = 0 := by
  intro x hx
  have he := nsp_eventually_constant hΩ hK hKΩ hf hx
  constructor
  · simpa using (he.fderiv_eq (𝕜 := ℝ))
  · simpa using (he.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := closure Ω))
/-- The Laplacian of a twice continuously differentiable function is continuous. -/
 lemma nsp_continuous_laplacian {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (Δ g) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ ?_
  intro i _
  exact (hg.continuous_iteratedFDeriv' (m := 2)).eval_const _
/-- A bounded domain admits uniform bounds for the initial profile and its Laplacian. -/
 lemma nsp_data_bounds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) :
    ∃ M B : ℝ, 3 ≤ M ∧ 0 ≤ B ∧
      (∀ x ∈ closure Ω, g x + 3 ≤ M) ∧ (∀ x ∈ Ω, Δ g x ≤ B) := by
  obtain ⟨M₀, hM₀⟩ :=
    hΩ.isCompact_closure.bddAbove_image hg.continuous.continuousOn
  obtain ⟨B₀, hB₀⟩ :=
    hΩ.isCompact_closure.bddAbove_image
      (nsp_continuous_laplacian hg).continuousOn
  refine ⟨max 0 M₀ + 3, max 0 B₀, ?_, le_max_left _ _, ?_, ?_⟩
  · have h := le_max_left (0 : ℝ) M₀
    linarith only [h]
  · intro x hx
    have h₁ := hM₀ (mem_image_of_mem g hx)
    have h₂ := le_max_right (0 : ℝ) M₀
    linarith only [h₁, h₂]
  · intro x hx
    exact (hB₀ (mem_image_of_mem (Δ g) (subset_closure hx))).trans
      (le_max_right _ _)
/-- A positive scale makes three prescribed linear expressions uniformly small. -/
 theorem nsp_small (A B C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ s < d ∧ A * s < d ∧ B * s < d ∧ C * s < d := by
  let H : ℝ := |A| + |B| + |C| + 1
  obtain ⟨s, hs, hbound⟩ := exists_pos_mul_lt hd H
  have h1 : 1 ≤ H := by
    dsimp [H]
    linarith only [abs_nonneg A, abs_nonneg B, abs_nonneg C]
  have hA : A ≤ H := by
    dsimp [H]
    linarith only [le_abs_self A, abs_nonneg B, abs_nonneg C]
  have hB : B ≤ H := by
    dsimp [H]
    linarith only [abs_nonneg A, le_abs_self B, abs_nonneg C]
  have hC : C ≤ H := by
    dsimp [H]
    linarith only [abs_nonneg A, abs_nonneg B, le_abs_self C]
  refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right h1 hs.le
    nlinarith only [h, hbound]
  · exact (mul_le_mul_of_nonneg_right hA hs.le).trans_lt hbound
  · exact (mul_le_mul_of_nonneg_right hB hs.le).trans_lt hbound
  · exact (mul_le_mul_of_nonneg_right hC hs.le).trans_lt hbound
/-- Choose the coefficient of the spatial barrier below two positive thresholds. -/
 theorem nsp_theta (A B : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ θ : ℝ, 0 < θ ∧ θ * A ≤ a ∧ θ * B ≤ b := by
  obtain ⟨θ, hθ, _, hA, hB, _⟩ :=
    nsp_small A B 0 (d := min a b) (by positivity)
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [mul_comm]
    exact (lt_min_iff.mp hA).1.le
  · rw [mul_comm]
    exact (lt_min_iff.mp hB).2.le
/-- Choose the stopping time before selecting the positive initial lift. -/
 theorem nsp_time (a L C : ℝ) {T₁ b₀ δ η : ℝ}
    (hT₁ : 0 < T₁) (hb₀ : 0 < b₀) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < T₁ ∧ a * τ ≤ 1 ∧ L * τ < b₀ / 2 ∧
      C * τ ≤ δ / 2 ∧ L * τ ≤ δ / 2 ∧ L * τ ≤ η / 2 := by
  obtain ⟨τ, hτ, ht, ha, hL, hC⟩ :=
    nsp_small a L C
      (d := min T₁ (min 1 (min (b₀ / 2) (min (δ / 2) (η / 2)))))
      (by positivity)
  simp only [lt_min_iff] at ht ha hL hC
  exact ⟨τ, hτ, ht.1, ha.2.1.le, hL.2.2.1, hC.2.2.2.1.le,
    hL.2.2.2.1.le, hL.2.2.2.2.le⟩
/-- Choose the initial lift after the stopping time and its barrier threshold. -/
 theorem nsp_lift (C : ℝ) {w b₀ δ η : ℝ}
    (hw : 0 < w) (hb₀ : 0 < b₀) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < w ∧ ε < b₀ / 2 ∧
      C * ε ≤ δ / 2 ∧ ε ≤ δ / 2 ∧ ε ≤ η / 2 := by
  obtain ⟨ε, hε, he, hC, _, _⟩ :=
    nsp_small C 0 0
      (d := min 1 (min w (min (b₀ / 2) (min (δ / 2) (η / 2)))))
      (by positivity)
  simp only [lt_min_iff] at he hC
  exact ⟨ε, hε, he.1.le, he.2.1, he.2.2.1, hC.2.2.2.1.le,
    he.2.2.2.1.le, he.2.2.2.2.le⟩
/-- Choose the stopping time and lift with all bounds used by the flat-core argument. -/
 theorem nsp_constants (a L C q : ℝ) {T₁ b₀ δ η σ : ℝ}
    (hT₁ : 0 < T₁) (hb₀ : 0 < b₀) (hδ : 0 < δ) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ τ ε : ℝ, 0 < τ ∧ τ < T₁ ∧ a * τ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      ε < (σ * τ) ^ q ∧ C * (ε + τ) ≤ δ ∧ ε + L * τ ≤ δ ∧
      ε + L * τ ≤ η ∧ ε + L * τ < b₀ := by
  obtain ⟨τ, hτ, hτT, haτ, hLb, hCτ, hLδ, hLη⟩ :=
    nsp_time a L C hT₁ hb₀ hδ hη
  obtain ⟨ε, hε, hε1, hεw, hεb, hCε, hεδ, hεη⟩ :=
    nsp_lift C (Real.rpow_pos_of_pos (mul_pos hσ hτ) q) hb₀ hδ hη
  refine ⟨τ, ε, hτ, hτT, haτ, hε, hε1, hεw, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hCε, hCτ]
  · linarith only [hεδ, hLδ]
  · linarith only [hεη, hLη]
  · linarith only [hεb, hLb]
/-- A continuous function on a product has continuous slices. -/
 theorem nsp_slice_continuous {n : ℕ}
    {S : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (S ×ˢ Ω)) {t : ℝ} (ht : t ∈ S) :
    ContinuousOn (u t) Ω := by
  exact hu.comp (continuousOn_const.prodMk continuousOn_id)
    (fun x hx => ⟨ht, hx⟩)
/-- A linear upper bound and a lower mass bound control the integral of the difference. -/
 theorem nsp_mass_estimate {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hcΩ : IsCompact (closure Ω))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {ε L t H : ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (ht : 0 ≤ t) (hH : 0 ≤ H)
    (hupper : ∀ x ∈ Ω, f x ≤ g x + ε + L * t)
    (hmass : (∫ x in Ω, g x + ε) - H * volume.real Ω * t ≤ (∫ x in Ω, f x)) :
    (∫ x in Ω, |f x - g x|) ≤
      ((2 + 2 * L + H) * volume.real Ω) * (ε + t) := by
  have hfi : IntegrableOn f Ω :=
    (hf.integrableOn_compact hcΩ).mono_set subset_closure
  have hgi : IntegrableOn g Ω :=
    (hg.integrableOn_compact hcΩ).mono_set subset_closure
  have hci (c : ℝ) : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => c) Ω := by
    have hc : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin n) => c) (closure Ω) :=
      continuousOn_const
    exact (hc.integrableOn_compact hcΩ).mono_set subset_closure
  have hw : IntegrableOn (fun x => f x - g x) Ω := hfi.sub' hgi
  have hvol : 0 ≤ volume.real Ω := measureReal_nonneg
  have hεL : 0 ≤ ε + L * t := by positivity
  have hshift : (∫ x in Ω, g x + ε) =
      (∫ x in Ω, g x) + ε * volume.real Ω := by
    rw [integral_add hgi (hci ε), setIntegral_const, smul_eq_mul]
    ring
  rw [hshift] at hmass
  have hbound : (∫ x in Ω, |f x - g x|) ≤
      2 * (ε + L * t) * volume.real Ω -
        ((∫ x in Ω, f x) - (∫ x in Ω, g x)) := by
    calc
      (∫ x in Ω, |f x - g x|) ≤
          (∫ x in Ω, 2 * (ε + L * t) - (f x - g x)) := by
        apply setIntegral_mono_on hw.abs ((hci _).sub' hw) hΩ
        intro x hx
        have hx' := hupper x hx
        exact abs_le.mpr ⟨by linarith only [hεL], by linarith only [hx']⟩
      _ = _ := by
        rw [integral_sub (hci _) hw, integral_sub hfi hgi,
          setIntegral_const, smul_eq_mul]
        ring
  have hcoeff : 2 * (ε + L * t) + H * t ≤
      (2 + 2 * L + H) * (ε + t) := by
    nlinarith only [ht, mul_nonneg hL hε, mul_nonneg hH hε]
  calc
    (∫ x in Ω, |f x - g x|) ≤
        (2 * (ε + L * t) + H * t) * volume.real Ω := by
      nlinarith only [hbound, hmass, mul_nonneg hε hvol]
    _ ≤ ((2 + 2 * L + H) * (ε + t)) * volume.real Ω :=
      mul_le_mul_of_nonneg_right hcoeff hvol
    _ = ((2 + 2 * L + H) * volume.real Ω) * (ε + t) := by ring
/-- The supplied comparison theorem bounds a solution and makes its signal nonnegative. -/
 theorem nsp_linear {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) {g : EuclideanSpace ℝ (Fin n) → ℝ} {A B K L M ε T : ℝ}
    (hg : ContDiff ℝ 2 g) (hg0 : ∀ x, 0 ≤ g x)
    (hgA : ∀ x, ‖fderiv ℝ g x‖ ≤ A * g x ^ (1 - P.m))
    (hgB : ∀ x ∈ Ω, Δ g x ≤ B) (hgM : ∀ x ∈ closure Ω, g x + 3 ≤ M)
    (hgn : ∀ x ∈ frontier Ω, fderiv ℝ g x = 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hL0 : 0 ≤ L)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M < L)
    (hLT : L * T ≤ 1)
    (hbound : ∀ f w : EuclideanSpace ℝ (Fin n) → ℝ, IsSignal Ω φ P f w →
      (∀ x ∈ closure Ω, 0 ≤ f x ∧ f x ≤ M) →
      (∀ x ∈ closure Ω, 0 ≤ w x) ∧
      ∀ x ∈ Ω, ‖signalField P w x‖ ≤ K ∧ |signalDivergence P f w x| ≤ K)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : IsSolution Ω φ P T (fun x => g x + ε) u v) :
    (∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ g x + ε + L * t) ∧
    (∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, 0 ≤ v t x) := by
  have hlinear : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω,
      u t x ≤ g x + ε + L * t := by
    refine le_initial_add_linear (α := P.α)
      (G := fun t => signalField P (v t))
      (D := fun t => signalDivergence P (u t) (v t))
      hΩ P.χ_pos.le P.m_pos P.m_lt_one P.a_nonneg P.b_nonneg
      hA hB hK hε hε1 hL hLT hg hg0 hgA hgB hgM hgn
      hs.continuousOn hs.initial hs.pos hs.contDiffOn ?_ hs.neumann ?_ ?_
    · intro t ht x hx
      exact hs.differentiableAt t ht x (subset_closure hx)
    · intro t ht hu x hx
      exact (hbound (u t) (v t) (hs.signal t ht)
        (fun y hy => ⟨(hs.pos t ⟨ht.1.le, ht.2⟩ y hy).le, hu y hy⟩)).2 x hx
    · intro t ht hu x hx
      apply IsSolution.equation_expanded hΩ hs ht ?_ hx
      intro y hy
      exact (hbound (u t) (v t) (hs.signal t ht)
        (fun z hz => ⟨(hs.pos t ⟨ht.1.le, ht.2⟩ z hz).le, hu z hz⟩)).1
        y (subset_closure hy)
  have hMsol : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M := by
    intro t ht x hx
    have hLt := mul_le_mul_of_nonneg_left ht.2.le hL0
    have hxM := hgM x hx
    have hxu := hlinear t ht x hx
    linarith only [hLt, hLT, hε1, hxM, hxu]
  refine ⟨hlinear, hMsol, ?_⟩
  intro t ht
  exact (hbound (u t) (v t) (hs.signal t ht)
    (fun x hx => ⟨(hs.pos t ⟨ht.1.le, ht.2⟩ x hx).le,
      hMsol t ⟨ht.1.le, ht.2⟩ x hx⟩)).1
end Chemotaxis.HigherDim
end

open MeasureTheory Set Filter Topology Laplacian
open scoped Topology
open Chemotaxis
open Chemotaxis.HigherDim

theorem solution {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ε τ M : ℝ),
      ContDiff ℝ 2 u₀ ∧ 0 < ε ∧ (∀ x, ε ≤ u₀ x) ∧ NeumannBC Ω φ u₀ ∧ 0 < τ ∧
      ∀ (T : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), IsSolution Ω φ P T u₀ u v →
        T ≤ τ ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M := by
  classical
  obtain ⟨x₀, hx₀⟩ := hΩ.isConnected.nonempty
  obtain ⟨V, g, r, c, A, K₀, v₁, g₁, hr, hc, hA, _, hK₀, hKΩ, hballK,
    hV, hg, hg0, _, hconst, hgA, hgball, hVeq, hV₀, hV₁, hout⟩ :=
    exists_vanishing_data hn P.μ_pos P.ν_pos P.γ_pos P.m_pos P.m_lt_one hΩ.isOpen hx₀
  have hball : Metric.closedBall x₀ r ⊆ Ω := hballK.trans hKΩ
  have hVbd := nsp_boundary_zero hΩ.isOpen hK₀ hKΩ
    (fun x hx => (hconst x hx).1)
  have hgbd := nsp_boundary_zero hΩ.isOpen hK₀ hKΩ
    (fun x hx => (hconst x hx).2)
  have hsig : IsSignal Ω φ P g V := by
    refine ⟨hV.contDiffOn, ?_, ?_⟩
    · intro x hx
      rw [(hVbd x hx).2]
      simp
    · intro x hx
      linarith only [hVeq x]
  obtain ⟨M, B, hM3, hB, hgM, hgB⟩ := nsp_data_bounds hΩ.isBounded hg
  have hM0 : 0 ≤ M := by linarith only [hM3]
  have hgM' : ∀ x ∈ closure Ω, 0 ≤ g x ∧ g x ≤ M := by
    intro x hx
    exact ⟨hg0 x, by linarith only [hgM x hx]⟩
  obtain ⟨K, hK, hbound⟩ := exists_signal_bound hΩ P hM0
  let L : ℝ := |B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M| + 1
  have hL1 : 1 ≤ L := by
    dsimp [L]
    linarith only [abs_nonneg (B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M)]
  have hL : 0 < L := by linarith only [hL1]
  have hLbig : B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M < L := by
    dsimp [L]
    linarith only [le_abs_self (B + P.χ * K * (P.m * A + M ^ P.m) + P.a * M)]
  let T₁ : ℝ := 1 / L
  have hT₁ : 0 < T₁ := by dsimp [T₁]; positivity
  let H : ℝ := P.b * M ^ (1 + P.α)
  have hH : 0 ≤ H := mul_nonneg P.b_nonneg (Real.rpow_nonneg hM0 _)
  let C₁ : ℝ := (2 + 2 * L + H) * volume.real Ω
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    exact mul_nonneg (by linarith only [hL, hH]) measureReal_nonneg
  obtain ⟨ρ, R, d, c', η, hρ, hρR, hR, hd, hc', hη, hgeo⟩ :=
    exists_core_geometry P hV (r := r / 2) (by linarith only [hr]) hc hV₀ hV₁
      (fun x hx => hout x (Metric.closedBall_subset_closedBall (by linarith only [hr]) hx))
  have hRr : R ≤ r := by linarith only [hr, hR]
  have hBR : Metric.closedBall x₀ R ⊆ Ω :=
    (Metric.closedBall_subset_closedBall hRr).trans hball
  have hBoR : Metric.ball x₀ R ⊆ Ω := Metric.ball_subset_closedBall.trans hBR
  obtain ⟨δ, hδpos, hδ⟩ :=
    exists_signal_close hΩ P hr hη hball hsig hg.continuous.continuousOn hgM' hgball
  let σ : ℝ := P.χ * (1 - P.m) * d / 4
  have hm : 0 < 1 - P.m := sub_pos.mpr P.m_lt_one
  have hσ : 0 < σ := by
    dsimp [σ]
    exact div_pos (mul_pos (mul_pos P.χ_pos hm) hd) (by norm_num)
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ :=
    nsp_theta
      (6 * R * (R ^ 2 - ρ ^ 2) ^ 2)
      (6 * (n : ℝ) * (R ^ 2 - ρ ^ 2) ^ 2 +
        24 * R ^ 2 * (R ^ 2 - ρ ^ 2) +
        P.a * (1 - P.m) * (R ^ 2 - ρ ^ 2) ^ 3)
      (show 0 < P.χ * (1 - P.m) * c' / 2 by
        exact div_pos (mul_pos (mul_pos P.χ_pos hm) hc') (by norm_num)) hσ
  let q : ℝ := 1 / (1 - P.m)
  have hq : 0 < q := by dsimp [q]; positivity
  have hgap : 0 < R ^ 2 - ρ ^ 2 := by
    have hprod : 0 < (R - ρ) * (R + ρ) :=
      mul_pos (sub_pos.mpr hρR) (by linarith only [hρ, hρR])
    nlinarith only [hprod]
  let b₀ : ℝ := (θ * (R ^ 2 - ρ ^ 2) ^ 3) ^ q
  have hb₀ : 0 < b₀ := Real.rpow_pos_of_pos (by positivity) q
  obtain ⟨τ, ε, hτ, hτT₁, haτ, hε, hε1, hεw, hmassSmall,
    hδsmall, hηsmall, hsideSmall⟩ :=
    nsp_constants (P.a * (1 - P.m)) L C₁ q hT₁ hb₀ hδpos hη hσ
  have hu₀n : NeumannBC Ω φ (fun x => g x + ε) := by
    have hb := nsp_boundary_zero hΩ.isOpen hK₀ hKΩ
      (f := fun x => g x + ε) (z := g₁ + ε)
      (fun x hx => congrArg (fun z : ℝ => z + ε) (hconst x hx).2)
    intro x hx
    rw [(hb x hx).2]
    simp
  refine ⟨(fun x => g x + ε), ε, τ, M, hg.add contDiff_const, hε,
    (fun x => by linarith only [hg0 x]), hu₀n, hτ, ?_⟩
  intro T u v hsol
  let S : ℝ := min T T₁
  have hs : IsSolution Ω φ P S (fun x => g x + ε) u v :=
    hsol.mono (min_le_left T T₁)
  have hLS : L * S ≤ 1 := by
    calc
      L * S ≤ L * T₁ := mul_le_mul_of_nonneg_left (min_le_right T T₁) hL.le
      _ = 1 := by dsimp [T₁]; field_simp [hL.ne']
  obtain ⟨hlin, huM, hv⟩ :=
    nsp_linear hΩ P hg hg0 hgA hgB hgM (fun x hx => (hgbd x hx).1)
      hA hB hK hL.le hε hε1 hLbig hLS hbound hs
  have hl1 (t : ℝ) (ht : t ∈ Ico 0 S) :
      (∫ x in Ω, |u t x - g x|) ≤ C₁ * (ε + t) := by
    exact nsp_mass_estimate hΩ.isOpen.measurableSet hΩ.isBounded.isCompact_closure
      (nsp_slice_continuous hs.continuousOn ht) hg.continuous.continuousOn
      hε.le hL.le ht.1 hH
      (fun x hx => hlin t ht x (subset_closure hx))
      (IsSolution.mass_ge hΩ hs hv huM t ht)
  have hTτ : T ≤ τ := by
    by_contra hnot
    have hτT : τ < T := lt_of_not_ge hnot
    have hτS : τ < S := lt_min hτT hτT₁
    have hlocal (t : ℝ) (ht : t ∈ Icc 0 τ)
        (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall x₀ r) :
        u t x ≤ ε + L * τ := by
      have hu := hlin t ⟨ht.1, lt_of_le_of_lt ht.2 hτS⟩ x (subset_closure (hball hx))
      rw [hgball x hx, zero_add] at hu
      have hLt := mul_le_mul_of_nonneg_left ht.2 hL.le
      linarith only [hu, hLt]
    have hclose (t : ℝ) (ht : t ∈ Ioo 0 τ) :
        (∀ x ∈ closure Ω, |v t x - V x| ≤ η) ∧
        ∀ x ∈ Metric.ball x₀ (r / 2), ‖gradient (v t) x - gradient V x‖ ≤ η := by
      have htS : t ∈ Ioo 0 S := ⟨ht.1, lt_trans ht.2 hτS⟩
      have htS0 : t ∈ Ico 0 S := ⟨htS.1.le, htS.2⟩
      apply hδ (u t) (v t) (hs.signal t htS)
        (nsp_slice_continuous hs.continuousOn htS0)
        (fun x hx => ⟨(hs.pos t htS0 x hx).le, huM t htS0 x hx⟩)
      · calc
          (∫ x in Ω, |u t x - g x|) ≤ C₁ * (ε + t) := hl1 t htS0
          _ ≤ C₁ * (ε + τ) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht.2]) hC₁
          _ ≤ δ := hmassSmall
      · intro x hx
        exact (hlocal t ⟨ht.1.le, ht.2.le⟩ x
          (Metric.ball_subset_closedBall hx)).trans hδsmall
    have hcore (t : ℝ) (ht : t ∈ Ioo 0 τ)
        (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ R) :
        d ≤ signalDivergence P (u t) (v t) x ∧
        (ρ ≤ ‖x - x₀‖ →
          c' * ‖x - x₀‖ ≤ inner ℝ (signalField P (v t) x) (x - x₀)) := by
      have htS : t ∈ Ioo 0 S := ⟨ht.1, lt_trans ht.2 hτS⟩
      have hxC : x ∈ closure Ω := subset_closure (hBoR hx)
      have hcl := hclose t ht
      exact hgeo x hx (v t x) (u t x) (gradient (v t) x)
        (hv t htS x hxC) (hcl.1 x hxC)
        (hcl.2 x (Metric.ball_subset_ball hR.le hx))
        (hs.pos t ⟨htS.1.le, htS.2⟩ x hxC).le
        ((hlocal t ⟨ht.1.le, ht.2.le⟩ x
          (Metric.closedBall_subset_closedBall hRr
            (Metric.ball_subset_closedBall hx))).trans hηsmall)
    refine FlatCore.false_of_flat_core (n := n) (x₀ := x₀) (σ := σ) (u := u)
      (α := P.α)
      (G := fun t => signalField P (v t))
      (D := fun t => signalDivergence P (u t) (v t))
      hρ hρR P.χ_pos P.m_pos P.m_lt_one P.a_nonneg P.b_nonneg
      hd hθ hτ rfl hθ₁ hθ₂ haτ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply hs.continuousOn.mono
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨⟨ht.1, lt_of_le_of_lt ht.2 hτS⟩, subset_closure (hBR hx)⟩
    · intro t ht x hx
      exact hs.pos t ⟨ht.1, lt_of_le_of_lt ht.2 hτS⟩ x (subset_closure (hBR hx))
    · intro t ht x hx
      exact (hs.contDiffOn t ⟨ht.1, lt_trans ht.2 hτS⟩).contDiffAt
        (mem_of_superset (hΩ.isOpen.mem_nhds (hBoR hx)) subset_closure)
    · intro t ht x hx
      exact hs.differentiableAt t ⟨ht.1, lt_trans ht.2 hτS⟩ x
        (subset_closure (hBoR hx))
    · intro t ht x hx
      have htS : t ∈ Ioo 0 S := ⟨ht.1, lt_trans ht.2 hτS⟩
      exact IsSolution.equation_expanded hΩ hs htS
        (fun y hy => hv t htS y (subset_closure hy)) (hBoR hx)
    · intro t ht x hx
      exact (hcore t ht x hx).1
    · intro t ht x hx
      exact (hcore t ht x hx).2
    · intro x hx
      rw [hs.initial x (subset_closure (hBR hx)),
        hgball x (Metric.closedBall_subset_closedBall hRr hx), zero_add]
      have hbase : σ * τ ≤ θ * FlatCore.coreProfile ρ x₀ x + σ * τ := by
        have hp := mul_nonneg hθ.le (FlatCore.coreProfile_nonneg ρ x₀ x)
        linarith only [hp]
      exact hεw.trans_le (Real.rpow_le_rpow (mul_pos hσ hτ).le hbase hq.le)
    · intro t ht x hx
      exact (hlocal t ht x
        (Metric.closedBall_subset_closedBall hRr
          (Metric.sphere_subset_closedBall hx))).trans_lt hsideSmall
  refine ⟨hTτ, ?_⟩
  intro t ht x hx
  have htS : t ∈ Ico 0 S :=
    ⟨ht.1, lt_min ht.2 (lt_trans ht.2 (lt_of_le_of_lt hTτ hτT₁))⟩
  exact huM t htS x hx
