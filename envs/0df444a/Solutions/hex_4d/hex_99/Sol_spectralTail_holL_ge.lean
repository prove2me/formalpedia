-- Prove2me | solution 1 for spectralTail_holL_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:15:21.685539+00:00
-- url     : https://prove2.me/submissions/9cd4e370-eebf-4629-b87e-0224de67860e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_9e.hex_84.Thm_spectralTail_smul
public import Theorems.hex_b0.hex_09.Thm_spectralTail_conj
public import Theorems.hex_d1.hex_3f.Thm_ofReal_le_spectralTail
public import Theorems.hex_d9.hex_ff.Thm_holL_eq
public import Theorems.hex_5e.hex_a0.Thm_holM_mem_unitary
public import Theorems.hex_aa.hex_53.Thm_holA_pos
public import Theorems.hex_43.hex_39.Thm_norm_holA_sub_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
set_option maxHeartbeats 1000000
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    (hk : 0 < k) (m : ℕ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ η > 0, ∀ s ∈ Ico (0 : ℝ) 1, |s - r₀| < η → ∀ k' : ℝ, |k' - k| < η →
      ENNReal.ofReal c ≤ spectralTail m (holL G k' s) := by
  let b : HilbertBasis ℕ ℂ L2N := default
  let V : Submodule ℂ L2N := Submodule.span ℂ (Set.range (fun i : Fin (m + 1) => b i))
  haveI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hli : LinearIndependent ℂ (fun i : Fin (m + 1) => b i) :=
    b.orthonormal.linearIndependent.comp _ Fin.val_injective
  have hV : m < Module.finrank ℂ V := by
    rw [finrank_span_eq_card hli]; simp
  have hr₀' : r₀ ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr₀
  -- the minimum of the quadratic form of `A_{r₀}` on the unit sphere of `V`
  have hsph : IsCompact (sphere (0 : V) 1) := isCompact_sphere 0 1
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (lt_of_le_of_lt (Nat.zero_le m) hV)
  have hne : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : ContinuousOn (fun z : V => RCLike.re ⟪(z : L2N), holA G k r₀ z⟫_ℂ)
      (sphere (0 : V) 1) := by
    apply Continuous.continuousOn
    have : Continuous fun z : V => (z : L2N) := continuous_subtype_val
    exact RCLike.continuous_re.comp (this.inner ((holA G k r₀).continuous.comp this))
  obtain ⟨z₀, hz₀, hmin⟩ := hsph.exists_isMinOn hne hcont
  set μ := RCLike.re ⟪(z₀ : L2N), holA G k r₀ z₀⟫_ℂ with hμ
  have hz₀ne : (z₀ : L2N) ≠ 0 := by
    intro h
    have : ‖z₀‖ = 1 := by simpa using hz₀
    rw [Submodule.coe_norm, h, norm_zero] at this
    exact zero_ne_one this
  have hμpos : 0 < μ := holA_pos k hG hinj hk.ne' hr₀ hz₀ne
  obtain ⟨η, hη, hA⟩ := norm_holA_sub_le k hG hr₀' (half_pos hμpos)
  refine ⟨(k / 2) ^ 2 / 2 * (μ / 2), by positivity, min η (k / 2), lt_min hη (by positivity),
    fun s hs hsη k' hk' => ?_⟩
  have hsη₁ : |s - r₀| < η := lt_of_lt_of_le hsη (min_le_left _ _)
  have hkη : |k' - k| < η := lt_of_lt_of_le hk' (min_le_left _ _)
  have hk2 : k / 2 ≤ k' := by
    have := lt_of_lt_of_le hk' (min_le_right _ _)
    rw [abs_lt] at this; linarith [this.1]
  have hbound : ∀ z ∈ V, ‖z‖ = 1 → μ / 2 ≤ RCLike.re ⟪z, holA G k' s z⟫_ℂ := by
    intro z hzV hz1
    have h1 : μ ≤ RCLike.re ⟪z, holA G k r₀ z⟫_ℂ :=
      hmin (show (⟨z, hzV⟩ : V) ∈ sphere (0 : V) 1 by simpa using hz1)
    have h2 : |RCLike.re ⟪z, (holA G k' s - holA G k r₀) z⟫_ℂ| ≤ μ / 2 := by
      calc |RCLike.re ⟪z, (holA G k' s - holA G k r₀) z⟫_ℂ|
          ≤ ‖⟪z, (holA G k' s - holA G k r₀) z⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖z‖ * ‖(holA G k' s - holA G k r₀) z‖ := norm_inner_le_norm _ _
        _ ≤ ‖z‖ * (‖holA G k' s - holA G k r₀‖ * ‖z‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ μ / 2 := by rw [hz1, one_mul, mul_one]; exact hA s hs hsη₁ k' hkη
    have h3 : RCLike.re ⟪z, holA G k' s z⟫_ℂ = RCLike.re ⟪z, holA G k r₀ z⟫_ℂ +
        RCLike.re ⟪z, (holA G k' s - holA G k r₀) z⟫_ℂ := by
      simp
    rw [h3]
    linarith [neg_abs_le (RCLike.re ⟪z, (holA G k' s - holA G k r₀) z⟫_ℂ)]
  have htail : ENNReal.ofReal (μ / 2) ≤ spectralTail m (holA G k' s) :=
    ofReal_le_spectralTail (A := holA G k' s) (δ := μ / 2) hV hbound
  have hc0 : (0 : ℝ) ≤ k' ^ 2 / 2 := by positivity
  have hc1 : (0 : ℝ) ≤ (k / 2) ^ 2 / 2 := by positivity
  rw [holL_eq, spectralTail_smul m (k' ^ 2 / 2) hc0, spectralTail_conj (holM_mem_unitary k' hG hs),
    ENNReal.ofReal_mul hc1]
  have hkk : (k / 2) ^ 2 / 2 ≤ k' ^ 2 / 2 := by
    have : 0 ≤ k / 2 := by positivity
    have : (k / 2) ^ 2 ≤ k' ^ 2 := pow_le_pow_left₀ this hk2 2
    linarith
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hkk) _).trans (mul_le_mul_right htail _)
