-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.diffusion_limit_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:13:52.680006+00:00
-- url     : https://prove2.me/submissions/5e8401e1-68c0-40d6-aee4-dd67c2078aad

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.AffD

open PowerOfDUniversality.Diffusion

/-- The `ℓ¹` distance in `[0, ∞]`. -/
noncomputable def D (x y : ℕ → ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal |x i - y i|

lemma D_eq_l1dist (x y : ℕ → ℝ) : PowerOfDUniversality.Fluid.l1dist x y = D x y := rfl
lemma D_eq_l1Dist (x y : ℕ → ℝ) : l1Dist x y = D x y := rfl

lemma D_triangle (x y z : ℕ → ℝ) : D x z ≤ D x y + D y z := by
  unfold D
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    have := abs_sub_le (x i) (y i) (z i); linarith)

lemma D_comm (x y : ℕ → ℝ) : D x y = D y x := by
  unfold D; congr 1; funext i; rw [abs_sub_comm]

lemma D_affine (c : ℝ) (x y r : ℕ → ℝ) :
    D (fun i => c * x i + r i) y ≤
      ENNReal.ofReal |c| * D x y + ENNReal.ofReal |c - 1| * D y 0 + D r 0 := by
  unfold D
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Pi.zero_apply, sub_zero]
  have e : c * x i + r i - y i = c * (x i - y i) + (c - 1) * y i + r i := by ring
  rw [e]
  have h1 := abs_add_le (c * (x i - y i) + (c - 1) * y i) (r i)
  have h2 := abs_add_le (c * (x i - y i)) ((c - 1) * y i)
  rw [abs_mul, abs_mul] at h2
  linarith

lemma D_scale (c : ℝ) (x y r : ℕ → ℝ) :
    D (fun i => c * x i + r i) (fun i => c * y i + r i) = ENNReal.ofReal |c| * D x y := by
  unfold D
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext i
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
  congr 2; ring

lemma D_fin (x : ℕ → ℝ) (hx : Summable x) : D x 0 ≠ ⊤ := by
  unfold D
  simp only [Pi.zero_apply, sub_zero]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg _) hx.abs]
  exact ENNReal.ofReal_ne_top

/-- An `ℓ¹`-càdlàg path is bounded on compact time intervals. -/
lemma cadlag_bdd (x : ℝ → ℕ → ℝ) (hx : IsCadlagL1 x) (t : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ s ∈ Set.Icc 0 t, D (x s) 0 ≤ B := by
  have hK : IsCompact (Set.Icc (0 : ℝ) t) := isCompact_Icc
  refine hK.induction_on (p := fun S => ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ s ∈ S, D (x s) 0 ≤ B)
    ⟨0, ENNReal.zero_ne_top, by simp⟩
    (fun S T hST ⟨B, hB, hB'⟩ => ⟨B, hB, fun s hs => hB' s (hST hs)⟩)
    (fun S T ⟨B, hB, hB'⟩ ⟨C, hC, hC'⟩ => ⟨max B C, max_ne_top hB hC, fun s hs => by
      rcases hs with hs | hs
      · exact (hB' s hs).trans (le_max_left _ _)
      · exact (hC' s hs).trans (le_max_right _ _)⟩) ?_
  intro x0 hx0
  have hr : ∀ᶠ y in 𝓝[≥] x0, D (x y) (x x0) < 1 :=
    (hx.2.1 x0 hx0.1).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨u, hu, hru⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hr
  obtain ⟨v, l, hv, hl, hlv⟩ : ∃ v : ℝ, ∃ l : ℕ → ℝ, v < x0 ∧ Summable l ∧
      ∀ y ∈ Set.Ioo v x0, 0 ≤ y → D (x y) l < 1 := by
    rcases eq_or_lt_of_le hx0.1 with h0 | h0
    · exact ⟨x0 - 1, 0, by linarith, summable_zero, fun y hy hy0 => absurd hy.2 (by linarith)⟩
    · obtain ⟨l, hls, hl⟩ := hx.2.2 x0 h0
      have h3 : ∀ᶠ y in 𝓝[<] x0, D (x y) l < 1 := hl.eventually (gt_mem_nhds zero_lt_one)
      obtain ⟨v, hv, hlv⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp h3
      exact ⟨v, l, hv, hls, fun y hy _ => hlv hy⟩
  refine ⟨Set.Icc 0 t ∩ Set.Ioo v u, inter_mem_nhdsWithin _ (Ioo_mem_nhds hv hu), ?_⟩
  refine ⟨max (1 + D (x x0) 0) (1 + D l 0),
    max_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, D_fin _ (hx.1 x0 hx0.1)⟩)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, D_fin _ hl⟩), fun y hy => ?_⟩
  rcases lt_or_ge y x0 with hyx | hyx
  · have := hlv y ⟨hy.2.1, hyx⟩ hy.1.1
    exact ((D_triangle _ l _).trans (add_le_add_left this.le _)).trans (le_max_right _ _)
  · have := hru ⟨hyx, hy.2.2⟩
    exact ((D_triangle _ (x x0) _).trans (add_le_add_left this.le _)).trans (le_max_left _ _)

lemma supDist_le (x y : ℝ → ℕ → ℝ) (t : ℝ) (B : ℝ≥0∞)
    (h : ∀ s ∈ Set.Icc 0 t, D (x s) (y s) ≤ B) :
    PowerOfDUniversality.Fluid.supDistL1 x y t ≤ B := by
  unfold PowerOfDUniversality.Fluid.supDistL1
  exact iSup₂_le fun s hs => h s hs

lemma le_supDist (x y : ℝ → ℕ → ℝ) (t s : ℝ) (hs : s ∈ Set.Icc 0 t) :
    D (x s) (y s) ≤ PowerOfDUniversality.Fluid.supDistL1 x y t := by
  unfold PowerOfDUniversality.Fluid.supDistL1
  exact le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 t) => PowerOfDUniversality.Fluid.l1dist (x s) (y s))
    s hs

lemma cadlag_affine (c : ℝ) (r : ℕ → ℝ) (hr : Summable r) (x : ℝ → ℕ → ℝ) (hx : IsCadlagL1 x) :
    IsCadlagL1 (fun t i => c * x t i + r i) := by
  refine ⟨fun t ht => ((hx.1 t ht).mul_left c).add hr, fun t ht => ?_, fun t ht => ?_⟩
  · have h := (hx.2.1 t ht)
    have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := |c|)))
    rw [mul_zero] at this
    refine this.congr fun s => ?_
    rw [D_eq_l1Dist, D_eq_l1Dist, D_scale]
  · obtain ⟨l, hls, hl⟩ := hx.2.2 t ht
    refine ⟨fun i => c * l i + r i, (hls.mul_left c).add hr, ?_⟩
    have := ENNReal.Tendsto.const_mul hl (Or.inr (ENNReal.ofReal_ne_top (r := |c|)))
    rw [mul_zero] at this
    refine this.congr fun s => ?_
    rw [D_eq_l1Dist, D_eq_l1Dist, D_scale]


theorem affine_limit (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ)) {Ω : ℕ → Type}
    [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j)) (X Y : ∀ j, Ω j → ℝ → ℕ → ℝ)
    (c : ℕ → ℝ) (r : ℕ → ℕ → ℝ) (hX : HasDiffusionLimit24 β k ν P X)
    (hc : Tendsto c atTop (𝓝 1)) (hrs : ∀ j, Summable (r j))
    (hr : Tendsto (fun j => PowerOfDUniversality.Fluid.l1dist (r j) 0) atTop (𝓝 0))
    (hY : ∀ᶠ j in atTop, ∀ ω t i, Y j ω t i = c j * X j ω t i + r j i) :
    HasDiffusionLimit24 β k ν P Y := by
  obtain ⟨Ω', mΩ', P', W, ξ, Qlim, U, hlim, Ω'', mΩ'', P'', Yc, Ylim, hP'', hid, hidlim, hcad,
    hconv⟩ := hX
  refine ⟨Ω', mΩ', P', W, ξ, Qlim, U, hlim, Ω'', mΩ'', P'',
    fun j ω t i => c j * Yc j ω t i + r j i, Ylim, hP'', ?_, hidlim,
    fun j ω => cadlag_affine _ _ (hrs j) _ (hcad j ω), ?_⟩
  · filter_upwards [hid, hY] with j hj hYj
    have hΦ : Measurable (fun (p : ℝ≥0 → ℕ → ℝ) (t : ℝ≥0) (i : ℕ) => c j * p t i + r j i) :=
      measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun i => by
        have : Measurable (fun p : ℝ≥0 → ℕ → ℝ => p t i) :=
          (measurable_pi_apply i).comp (measurable_pi_apply t)
        exact (this.const_mul (c j)).add_const (r j i)
    have := hj.comp hΦ
    convert this using 1
    all_goals first
      | rfl
      | (funext ω t; funext i; simp only [Function.comp_apply, hYj])
  · filter_upwards [hconv] with ω hω t ht
    -- a finite bound for the limit path on `[0, t]`
    obtain ⟨j0, hj0⟩ := ((hω t ht).eventually (gt_mem_nhds zero_lt_one)).exists
    obtain ⟨B0, hB0, hB0'⟩ := cadlag_bdd (Yc j0 ω) (hcad j0 ω) t
    have hB : ∀ s ∈ Set.Icc 0 t, D (Ylim ω s) 0 ≤ 1 + B0 := by
      intro s hs
      refine (D_triangle _ (Yc j0 ω s) _).trans (add_le_add ?_ (hB0' s hs))
      rw [D_comm]
      exact (le_supDist _ _ t s hs).trans hj0.le
    have hBf : (1 : ℝ≥0∞) + B0 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hB0⟩
    have hbound : ∀ j, PowerOfDUniversality.Fluid.supDistL1 (fun t i => c j * Yc j ω t i + r j i)
        (Ylim ω) t ≤ ENNReal.ofReal |c j| * PowerOfDUniversality.Fluid.supDistL1 (Yc j ω)
          (Ylim ω) t + ENNReal.ofReal |c j - 1| * (1 + B0) +
          PowerOfDUniversality.Fluid.l1dist (r j) 0 := by
      intro j
      refine supDist_le _ _ t _ fun s hs => ?_
      refine (D_affine (c j) (Yc j ω s) (Ylim ω s) (r j)).trans ?_
      gcongr
      · exact le_supDist _ _ t s hs
      · exact hB s hs
      · exact le_rfl
    have h1 : Tendsto (fun j => ENNReal.ofReal |c j|) atTop (𝓝 1) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp (hc.abs)
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun j => ENNReal.ofReal |c j - 1|) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp ((hc.sub_const 1).abs)
      simpa [Function.comp_def] using this
    have hlim0 : Tendsto (fun j => ENNReal.ofReal |c j| * PowerOfDUniversality.Fluid.supDistL1
        (Yc j ω) (Ylim ω) t + ENNReal.ofReal |c j - 1| * (1 + B0) +
        PowerOfDUniversality.Fluid.l1dist (r j) 0) atTop (𝓝 0) := by
      have a1 := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) (hω t ht)
        (Or.inr ENNReal.one_ne_top)
      have a2 := ENNReal.Tendsto.mul_const h2 (Or.inr hBf)
      have := (a1.add a2).add hr
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ => bot_le) hbound

end PowerOfDUniversality.Diffusion.AffD

open PowerOfDUniversality.Diffusion in
theorem solution (β : ℝ) (k : ℕ) (ν : Measure (Fin k → ℝ)) {Ω : ℕ → Type}
    [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j)) (X Y : ∀ j, Ω j → ℝ → ℕ → ℝ)
    (c : ℕ → ℝ) (r : ℕ → ℕ → ℝ) (hX : HasDiffusionLimit24 β k ν P X)
    (hc : Tendsto c atTop (𝓝 1)) (hrs : ∀ j, Summable (r j))
    (hr : Tendsto (fun j => PowerOfDUniversality.Fluid.l1dist (r j) 0) atTop (𝓝 0))
    (hY : ∀ᶠ j in atTop, ∀ ω t i, Y j ω t i = c j * X j ω t i + r j i) :
    HasDiffusionLimit24 β k ν P Y :=
  PowerOfDUniversality.Diffusion.AffD.affine_limit β k ν P X Y c r hX hc hrs hr hY
