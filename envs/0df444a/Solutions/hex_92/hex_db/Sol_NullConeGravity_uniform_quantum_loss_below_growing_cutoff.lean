-- Prove2me | solution 1 for NullConeGravity.uniform_quantum_loss_below_growing_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T00:23:23.15315+00:00
-- url     : https://prove2.me/submissions/993d8e26-58fa-45d7-8906-1a84c5803785

import Theorems.hex_51.hex_91.Thm_NullConeGravity_cutoff_clock_form_bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter NullConeGravity
open scoped Topology
noncomputable section

variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ] {ε : ℝ}

omit [IsFiniteMeasure μ] in
private theorem form_nonneg (D : FixedAreaClockSector μ ε H) (c : ℝ) (x : D.formDomain) :
    0 ≤ cutoffClockForm D c x := integral_nonneg fun _ => sq_nonneg _

private theorem form_zero (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    {c : ℝ} (hc : 0 ≤ c) : cutoffClockForm D c 0 = 0 := by
  apply le_antisymm _ (form_nonneg ..)
  simpa using ((cutoff_clock_form_bounds D he c hc).2.2.2.2 0).2.2.2

/-- The square-completion identity makes every form-domain vector an upper test for the loss. -/
private theorem loss_bounds (D : FixedAreaClockSector μ ε H) (he : ε ∈ Icc 0 1)
    (ω : H) (r : D.formDomain) (c L : ℝ) (hc : 0 ≤ c) (hL : 0 < L)
    (res : ∀ x : D.formDomain, ‖(x:H)-ω‖^2 + cutoffClockForm D c x/L =
      (1-(inner ℂ ω (r:H)).re) + ‖(x:H)-(r:H)‖^2 + cutoffClockForm D c (x-r)/L)
    (x : D.formDomain) :
    0 ≤ 1-(inner ℂ ω (r:H)).re ∧
    1-(inner ℂ ω (r:H)).re ≤ ‖(x:H)-ω‖^2 +
      ((1-ε)*D.area*‖D.inverseDensityRoot x‖^2)*(Real.exp c/L) := by
  constructor
  · have self := res r
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      form_zero D he hc, zero_div] at self
    rw [← self]
    exact add_nonneg (sq_nonneg _) (div_nonneg (form_nonneg ..) hL.le)
  · have trial := res x
    have bound := ((cutoff_clock_form_bounds D he c hc).2.2.2.2 x).2.2.2
    calc
      1-(inner ℂ ω (r:H)).re ≤ ‖(x:H)-ω‖^2 + cutoffClockForm D c x/L := by
        linarith [sq_nonneg ‖(x:H)-(r:H)‖, div_nonneg (form_nonneg D c (x-r)) hL.le]
      _ ≤ ‖(x:H)-ω‖^2 + ((1-ε)*D.area*Real.exp c*‖D.inverseDensityRoot x‖^2)/L :=
        add_le_add_right (div_le_div_of_nonneg_right bound hL.le) _
      _ = _ := by ring

theorem solution {Y H U : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ] {ε : ℝ}
    (D : FixedAreaClockSector μ ε H) (hε : ε ∈ Icc 0 1) (Ω : U → H)
    (r : U → ℕ → ℕ → D.formDomain)
    (cutoff_resolvent : ∀ (a : U) (j k : ℕ) (y : D.formDomain),
      ‖(y : H) - Ω a‖ ^ 2 + cutoffClockForm D (k : ℝ) y / ((j : ℝ) + 1) =
        (1 - (inner ℂ (Ω a) (r a j k : H)).re) + ‖(y : H) - (r a j k : H)‖ ^ 2 +
          cutoffClockForm D (k : ℝ) (y - r a j k) / ((j : ℝ) + 1)) :
    (∀ (a : U) (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, Real.exp (k : ℝ) / ((j : ℝ) + 1) ≤ η j →
        |1 - (inner ℂ (Ω a) (r a j k : H)).re| < δ) ∧
    (∀ (a : U) (b : ℝ), 0 < b → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ Real.log (((j : ℝ) + 1) / b) / 2 →
        |1 - (inner ℂ (Ω a) (r a j k : H)).re| < δ) := by
  let L (j : ℕ) : ℝ := (j:ℝ)+1
  have hL (j : ℕ) : 0 < L j := by dsimp [L]; positivity
  have general (a : U) (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, Real.exp (k:ℝ)/L j ≤ η j →
        |1-(inner ℂ (Ω a) (r a j k : H)).re| < δ := by
    have dense := (cutoff_clock_form_bounds D hε 0 le_rfl).2.2.2.1
    obtain ⟨x, ⟨u, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (dense (Ω a))
      (Real.sqrt (δ/2)) (Real.sqrt_pos.2 (half_pos hδ))
    let y : D.formDomain := (CFC.sqrt D.totalDensity).toLinearMap.rangeRestrict u
    have near : ‖(y:H)-Ω a‖^2 < δ/2 := by
      rw [dist_comm, dist_eq_norm] at hx
      have h := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hx
      rwa [Real.sq_sqrt (half_pos hδ).le] at h
    let C := (1-ε)*D.area*‖D.inverseDensityRoot y‖^2
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) D.area_pos.le) (sq_nonneg _)
    have hlim : Tendsto (fun j => C*η j) atTop (𝓝 0) := by simpa using hη.const_mul C
    filter_upwards [hlim.eventually_lt_const (half_pos hδ)] with j hj
    intro k hk
    obtain ⟨hn,hbound⟩ := loss_bounds D hε (Ω a) (r a j k) k (L j)
      (Nat.cast_nonneg _) (hL j) (cutoff_resolvent a j k) y
    rw [abs_of_nonneg hn]
    apply hbound.trans_lt
    change ‖(y:H)-Ω a‖^2 + C*(Real.exp (k:ℝ)/L j) < δ
    linarith [mul_le_mul_of_nonneg_left hk hC]
  refine ⟨general, ?_⟩
  intro a b hb δ hδ
  let η (j : ℕ) := (Real.sqrt b)⁻¹ / Real.sqrt (L j)
  have hLarge : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hη : Tendsto η atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hLarge).const_div_atTop _
  filter_upwards [general a η hη δ hδ] with j hj
  intro k hk
  apply hj k
  have hjL := hL j
  have hroot := Real.sqrt_pos.2 hjL
  have hbroot := Real.sqrt_pos.2 hb
  have he : Real.exp (k:ℝ) ≤ Real.sqrt (L j) / Real.sqrt b := by
    calc
      _ ≤ Real.exp (Real.log (L j/b)/2) := Real.exp_le_exp.mpr hk
      _ = Real.sqrt (L j) / Real.sqrt b := by
        rw [Real.exp_half, Real.exp_log (div_pos hjL hb), Real.sqrt_div hjL.le]
  calc
    Real.exp (k:ℝ)/L j ≤ (Real.sqrt (L j)/Real.sqrt b)/L j :=
      div_le_div_of_nonneg_right he hjL.le
    _ = η j := by
      dsimp only [η]
      field_simp [hjL.ne', hroot.ne', hbroot.ne']
      nlinarith [Real.sq_sqrt hjL.le]

end
