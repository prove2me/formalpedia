-- Prove2me | solution 1 for You2015.Expo.vbar_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:36:35.950368+00:00
-- url     : https://prove2.me/submissions/3729ebc6-19fb-4c61-8e0f-26c12810782e

import Mathlib
import Theorems.hex_4b.hex_b4.Thm_You2015_Expo_vbar_hat_bound
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions
import Definitions.hex_d4.hex_83.Def_You2015_Expo_Constants
import Definitions.hex_a6.hex_77.Def_You2015_Expo_Vbar

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal


namespace You2015.Expo.VB

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem vb_measurable_x {n : ℕ} {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsStronglyProgressive 𝓕 x) : Measurable (fun z : ℝ≥0 × Ω => x z.1 z.2) := by
  have hk : ∀ k : ℕ, Measurable (fun z : ℝ≥0 × Ω => x (min z.1 k) z.2) := by
    intro k
    have h1 := (hx (k : ℝ≥0)).measurable
    have h2 : Measurable[Subtype.instMeasurableSpace.prod mΩ]
        (fun p : Set.Iic (k : ℝ≥0) × Ω => x p.1 p.2) :=
      h1.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le _))) le_rfl
    have h3 : Measurable (fun z : ℝ≥0 × Ω =>
        ((⟨min z.1 k, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic (k : ℝ≥0)), z.2)) :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    exact h2.comp h3
  refine measurable_of_tendsto_metrizable hk ?_
  rw [tendsto_pi_nhds]
  intro z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈z.1⌉₊] with k hk
  have : z.1 ≤ (k : ℝ≥0) := (Nat.le_ceil z.1).trans (by exact_mod_cast hk)
  simp [min_eq_left this]

theorem vb_measurable_delta (τ : ℝ≥0) : Measurable (You2015.Shared.delta τ) := by
  unfold You2015.Shared.delta
  exact ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0))).comp
    (measurable_id.div_const τ).nat_floor).mul_const τ

theorem vb_enorm_sq {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem vb_pt {n m N : ℕ}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {K₁ K₂ K₃ : ℝ} (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃) (τ : ℝ≥0)
    (y yd : EuclideanSpace ℝ (Fin n)) (i : Fin N) (t : ℝ≥0) :
    (τ : ℝ≥0∞) * ‖f y i t + u yd i t‖ₑ ^ 2 + ∑ k, ‖g y i t k‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ‖y‖ₑ ^ 2
        + ENNReal.ofReal (4 * τ * K₃ ^ 2) * ‖y - yd‖ₑ ^ 2 := by
  have hK1 : 0 ≤ K₁ := h21.1.le
  have hK3 : 0 ≤ K₃ := h22.1.le
  have hτ : (0 : ℝ) ≤ τ := τ.2
  have hf := (h21.2.2.2 y i t).1
  have hg := (h21.2.2.2 y i t).2
  have hu : ‖u yd i t‖ ≤ K₃ * ‖yd‖ := by
    have := h22.2.1 yd 0 i t
    rwa [h22.2.2, sub_zero, sub_zero] at this
  have hfu : ‖f y i t + u yd i t‖ ≤ K₁ * ‖y‖ + K₃ * ‖yd‖ :=
    (norm_add_le _ _).trans (add_le_add hf hu)
  have hyd : ‖yd‖ ≤ ‖y‖ + ‖y - yd‖ := by
    calc ‖yd‖ = ‖y - (y - yd)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hreal : (τ : ℝ) * ‖f y i t + u yd i t‖ ^ 2 + ∑ k, ‖g y i t k‖ ^ 2 ≤
      (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ‖y‖ ^ 2 + 4 * τ * K₃ ^ 2 * ‖y - yd‖ ^ 2 := by
    have h1 : ‖f y i t + u yd i t‖ ^ 2 ≤ 2 * K₁ ^ 2 * ‖y‖ ^ 2 + 2 * K₃ ^ 2 * ‖yd‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hfu 2
      nlinarith [sq_nonneg (K₁ * ‖y‖ - K₃ * ‖yd‖)]
    have h2 : ‖yd‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖y - yd‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hyd 2
      nlinarith [sq_nonneg (‖y‖ - ‖y - yd‖)]
    have h3 : K₃ ^ 2 * ‖yd‖ ^ 2 ≤ K₃ ^ 2 * (2 * ‖y‖ ^ 2 + 2 * ‖y - yd‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h1 hτ
    nlinarith
  rw [vb_enorm_sq, vb_enorm_sq, vb_enorm_sq, ← ENNReal.ofReal_coe_nnreal]
  simp_rw [vb_enorm_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← ENNReal.ofReal_mul hτ,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end You2015.Expo.VB

open You2015.Expo

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hU : C21 U Ut Ux Uxx) (lam₁ lam₂ : ℝ) (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    (τ : ℝ≥0) (h35 : Condition35 K₁ K₂ K₃ lam₁ lam₂ τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ z : ℝ≥0, 2 * τ ≤ z →
      ∫⁻ ω, Vbar S f u g τ (theta K₃ lam₁) x z ω ∂P ≤
        ENNReal.ofReal (H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ)
          * ∫⁻ y in Set.Icc ((z : ℝ) - 2 * τ) z, ∫⁻ ω, ‖x y.toNNReal ω‖ₑ ^ 2 ∂P := by
  intro z hz
  have hm := VB.vb_measurable_x hx.1
  have hδm := VB.vb_measurable_delta τ
  set k : ℝ := 2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2 with hk
  set c : ℝ := 4 * τ * K₃ ^ 2 with hc
  set G : ℝ → Ω → ℝ≥0∞ := fun v ω => ENNReal.ofReal k * ‖x v.toNNReal ω‖ₑ ^ 2
      + ENNReal.ofReal c * ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 with hG
  have hxm : Measurable (fun q : ℝ × Ω => x q.1.toNNReal q.2) :=
    hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hxdm : Measurable (fun q : ℝ × Ω => x (You2015.Shared.delta τ q.1.toNNReal) q.2) :=
    hm.comp (((hδm.comp measurable_real_toNNReal).comp measurable_fst).prodMk measurable_snd)
  have hGm : Measurable (fun q : ℝ × Ω => G q.1 q.2) :=
    (measurable_const.mul (hxm.enorm.pow_const 2)).add
      (measurable_const.mul ((hxm.sub hxdm).enorm.pow_const 2))
  have hle : ∀ ω, Vbar S f u g τ (theta K₃ lam₁) x z ω ≤
      ENNReal.ofReal (theta K₃ lam₁) * ∫⁻ s in Set.Icc ((z : ℝ) - τ) z,
        ∫⁻ v in Set.Icc s (z : ℝ), G v ω := by
    intro ω
    unfold Vbar
    gcongr with s v
    exact VB.vb_pt h21 h22 τ _ _ _ _
  -- measurability of F(ω, s) = ∫⁻ v in Icc s z, G v ω
  set A : Set ((Ω × ℝ) × ℝ) := {q | q.1.2 ≤ q.2 ∧ q.2 ≤ (z : ℝ)} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hFm : Measurable (fun p : Ω × ℝ => ∫⁻ v in Set.Icc p.2 (z : ℝ), G v p.1) := by
    have h1 : Measurable (fun q : (Ω × ℝ) × ℝ => A.indicator (fun q => G q.2 q.1.1) q) :=
      (hGm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).indicator hAm
    have h2 := h1.lintegral_prod_right' (ν := volume)
    convert h2 using 1
    funext p
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
  have hGint : ∀ v, ∫⁻ ω, G v ω ∂P = ENNReal.ofReal k * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
      + ENNReal.ofReal c *
        ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P := by
    intro v
    have m1 : Measurable (fun ω => ENNReal.ofReal k * ‖x v.toNNReal ω‖ₑ ^ 2) :=
      measurable_const.mul ((hm.comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2)
    have m2 : Measurable (fun ω => ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2) :=
      ((hm.comp (measurable_const.prodMk measurable_id)).sub
        (hm.comp (measurable_const.prodMk measurable_id))).enorm.pow_const 2
    rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul _ m2]
  have hswap1 : ∀ s : ℝ, ∫⁻ ω, (∫⁻ v in Set.Icc s (z : ℝ), G v ω) ∂P
      = ∫⁻ v in Set.Icc s (z : ℝ), ∫⁻ ω, G v ω ∂P := by
    intro s
    exact lintegral_lintegral_swap (hGm.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
  calc ∫⁻ ω, Vbar S f u g τ (theta K₃ lam₁) x z ω ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (theta K₃ lam₁) * (∫⁻ s in Set.Icc ((z : ℝ) - τ) z,
          ∫⁻ v in Set.Icc s (z : ℝ), G v ω) ∂P := lintegral_mono hle
    _ = ENNReal.ofReal (theta K₃ lam₁) * ∫⁻ s in Set.Icc ((z : ℝ) - τ) z,
          ∫⁻ ω, (∫⁻ v in Set.Icc s (z : ℝ), G v ω) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_lintegral_swap hFm.aemeasurable
    _ = ENNReal.ofReal (theta K₃ lam₁) * ∫⁻ s in Set.Icc ((z : ℝ) - τ) z,
          ∫⁻ v in Set.Icc s (z : ℝ),
            (ENNReal.ofReal k * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
              + ENNReal.ofReal c *
                ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P) := by
        simp_rw [hswap1, hGint]
    _ ≤ _ := vbar_hat_bound Γ hΓ f u g K₁ K₂ K₃ h21 h22 lam₁ h31.1 τ h35.1 h35.2.2 x₀ r₀ P S x hx z hz
