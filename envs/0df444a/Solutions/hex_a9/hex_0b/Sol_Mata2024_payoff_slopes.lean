-- Prove2me | solution 1 for Mata2024.payoff_slopes
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:42:13.678271+00:00
-- url     : https://prove2.me/submissions/c389a9c4-224f-4965-b01d-87e3212b0f3e

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section

/-- On `[0, ∞)`, the right slope of a concave function with slopes in `[0, K]` is the supremum
of its forward difference quotients. -/
theorem mata2024_rightSlope_eq_sSup (w : ℝ → ℝ) (K : ℝ) (hc : ConcaveOn ℝ (Ici 0) w)
    (hb : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ w y - w x ∧ w y - w x ≤ K * (y - x)) (y : ℝ) (hy : 0 ≤ y) :
    rightSlope w y = sSup ((fun h => (w (y + h) - w y) / h) '' Ioi 0) ∧
      (∀ h > 0, 0 ≤ (w (y + h) - w y) / h ∧ (w (y + h) - w y) / h ≤ K) := by
  have hQ : ∀ h > 0, 0 ≤ (w (y + h) - w y) / h ∧ (w (y + h) - w y) / h ≤ K := by
    intro h hh
    obtain ⟨h1, h2⟩ := hb y hy (y + h) (by linarith)
    refine ⟨div_nonneg h1 hh.le, (div_le_iff₀ hh).2 ?_⟩
    simpa using h2
  have hanti : AntitoneOn (fun h => (w (y + h) - w y) / h) (Ioi 0) := by
    intro a ha b hb' hab
    simp only [mem_Ioi] at ha hb'
    have := hc.neg.secant_mono (a := y) (x := y + a) (y := y + b) (by simpa using hy)
      (by simp; linarith) (by simp; linarith) (by linarith) (by linarith) (by linarith)
    simp only [Pi.neg_apply, add_sub_cancel_left] at this
    have e1 : (-w (y + a) - -w y) / a = -((w (y + a) - w y) / a) := by ring
    have e2 : (-w (y + b) - -w y) / b = -((w (y + b) - w y) / b) := by ring
    rw [e1, e2] at this
    simp only
    linarith
  have hbdd : BddAbove ((fun h => (w (y + h) - w y) / h) '' Ioi 0) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact (hQ h hh).2
  exact ⟨(hanti.tendsto_nhdsGT hbdd).limUnder_eq, hQ⟩

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  let l := fun y => β*(q+r)-r*rightSlope w y;
    AntitoneOn (rightSlope w) (Ici 0) ∧ MonotoneOn l (Ici 0) ∧
    (∀ y ≥ 0, 0 ≤ l y ∧ l y ≤ β*(q+r)) ∧
    ∃ a : ℝ, (β-1)*(q+r) < a ∧ Tendsto l atTop (𝓝 a) := by
  intro l
  obtain ⟨_, _, hc, hb, _, L, _, hL, hlim⟩ := hw
  set K := β * (q + r) / r
  have key := mata2024_rightSlope_eq_sSup w K hc hb
  have hne : ((Ioi (0:ℝ))).Nonempty := ⟨1, by norm_num⟩
  -- bounds on the right slope
  have hs : ∀ y ≥ 0, 0 ≤ rightSlope w y ∧ rightSlope w y ≤ K := by
    intro y hy
    obtain ⟨he, hQ⟩ := key y hy
    rw [he]
    have hbdd : BddAbove ((fun h => (w (y + h) - w y) / h) '' Ioi 0) :=
      ⟨K, by rintro _ ⟨h, hh, rfl⟩; exact (hQ h hh).2⟩
    refine ⟨le_trans (hQ 1 one_pos).1 (le_csSup hbdd ⟨1, by norm_num, rfl⟩), ?_⟩
    exact csSup_le (hne.image _) (by rintro _ ⟨h, hh, rfl⟩; exact (hQ h hh).2)
  have hanti : AntitoneOn (rightSlope w) (Ici 0) := by
    intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    obtain ⟨hex, hQx⟩ := key x hx
    obtain ⟨hey, hQy⟩ := key y hy
    have hbx : BddAbove ((fun h => (w (x + h) - w x) / h) '' Ioi 0) :=
      ⟨K, by rintro _ ⟨h, hh, rfl⟩; exact (hQx h hh).2⟩
    have h1 : (w y - w x) / (y - x) ≤ rightSlope w x := by
      rw [hex]
      refine le_csSup hbx ⟨y - x, by simp; linarith, ?_⟩
      simp
    have h2 : rightSlope w y ≤ (w y - w x) / (y - x) := by
      rw [hey]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨h, hh, rfl⟩
      simp only [mem_Ioi] at hh
      have := hc.slope_anti_adjacent (x := x) (y := y) (z := y + h) (by simpa using hx)
        (by simp; linarith) hlt (by linarith)
      simpa using this
    linarith
  refine ⟨hanti, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have := hanti hx hy hxy
    simp only [l]
    nlinarith
  · intro y hy
    obtain ⟨h0, hK⟩ := hs y hy
    simp only [l]
    have hrK : r * rightSlope w y ≤ β * (q + r) := by
      have : r * K = β * (q + r) := by simp only [K]; field_simp
      nlinarith
    constructor <;> nlinarith
  · refine ⟨β * (q + r) - r * L, ?_, ?_⟩
    · have : r * L < q + r := by rwa [lt_div_iff₀ hr, mul_comm] at hL
      nlinarith
    · exact (tendsto_const_nhds.sub (hlim.const_mul r))
