-- Prove2me | solution 1 for AtomicOrbitalSim.endmatter_pointwise_decay
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:01.331498+00:00
-- url     : https://prove2.me/submissions/4d051728-5d10-42fd-9c58-e554e9030f7d

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

open MeasureTheory AtomicOrbitalSim Metric Set
open scoped Topology NNReal

-- Compare the variation on the ray to the decrease of the exponential.
private lemma ray_estimate {c : E3} {β ζ : ℝ} (hβ : 0 < β) {f : E3 → ℝ}
    (hdec : HasDecay f c β ζ) {v : E3} (hv : v ≠ 0) {t : ℝ} (ht : 1 ≤ t) :
    ‖f (v + c)‖ - β * Real.exp (-ζ * ‖v‖) ≤ ‖f (t • v + c)‖ := by
  let g (s : ℝ) := f (s • v + c) - f (v + c)
  let g' (s : ℝ) := fderiv ℝ f (s • v + c) v
  let B (s : ℝ) := β * Real.exp (-ζ * ‖v‖) - β * Real.exp (-ζ * (s * ‖v‖))
  let B' (s : ℝ) := β * ζ * Real.exp (-ζ * (s * ‖v‖)) * ‖v‖
  have hne (s : ℝ) (hs : 1 ≤ s) : s • v + c ≠ c := by
    have hs' : 0 < s := zero_lt_one.trans_le hs
    simpa only [ne_eq, add_eq_right] using smul_ne_zero hs'.ne' hv
  have hg (s : ℝ) (hs : 1 ≤ s) : HasDerivAt g (g' s) s := by
    have hr : HasDerivAt (fun u : ℝ => u • v + c) v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).add_const c
    exact ((hdec _ (hne s hs)).1.hasFDerivAt.comp_hasDerivAt s hr).sub_const (f (v + c))
  have hB (s : ℝ) : HasDerivAt B (B' s) s := by
    have he := (((hasDerivAt_id' s).mul_const ‖v‖).const_mul (-ζ)).exp
    simpa only [B, B', one_mul, neg_mul, mul_neg, neg_neg, mul_assoc, mul_left_comm, mul_comm]
      using (he.const_mul β).const_sub (β * Real.exp (-ζ * ‖v‖))
  have hbound (s : ℝ) (hs : s ∈ Ico 1 t) : ‖g' s‖ ≤ B' s := by
    have hd := (hdec _ (hne s hs.1)).2
    rw [add_sub_cancel_right, norm_smul_of_nonneg (zero_le_one.trans hs.1)] at hd
    refine ((fderiv ℝ f (s • v + c)).le_opNorm v).trans ?_
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg v)
  have hc : ContinuousOn g (Icc 1 t) :=
    fun s hs => (hg s hs.1).continuousAt.continuousWithinAt
  have hinit : ‖g 1‖ ≤ B 1 := by simp [g, B]
  have hvar := image_norm_le_of_norm_deriv_right_le_deriv_boundary hc
    (fun s hs => (hg s hs.1).hasDerivWithinAt) hinit hB hbound (right_mem_Icc.mpr ht)
  have hdiff := norm_sub_norm_le (f (v + c)) (f (t • v + c))
  rw [norm_sub_rev] at hdiff
  have hdrop : 0 ≤ β * Real.exp (-ζ * (t * ‖v‖)) := by positivity
  dsimp only [g, B] at hvar
  linarith only [hdiff, hvar, hdrop]

-- A set containing every dilation of a nonempty ball contains balls of arbitrary radius.
private lemma large_dilations {S : Set E3} {v : E3} {r : ℝ} (hr : 0 < r)
    (h : ∀ w ∈ ball v r, ∀ t : ℝ, 1 ≤ t → t • w ∈ S) : volume S = ⊤ := by
  have hm : Monotone (fun n : ℕ => ball (0 : E3) (n : ℝ)) :=
    fun _ _ hmn => ball_subset_ball (Nat.cast_le.mpr hmn)
  apply top_unique
  rw [← measure_univ_of_isAddLeftInvariant (volume : Measure E3),
    ← iUnion_ball_nat (0 : E3), hm.measure_iUnion]
  refine iSup_le fun n => ?_
  let t := max 1 ((n : ℝ) / r)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hn : (n : ℝ) ≤ ‖t‖ * r := by
    rw [Real.norm_eq_abs, abs_of_pos ht', ← div_le_iff₀ hr]
    exact le_max_right _ _
  rw [← Measure.addHaar_ball_center volume (t • v)]
  apply measure_mono
  refine (ball_subset_ball hn).trans ?_
  rw [← smul_image_ball ht'.ne']
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw t ht

theorem solution (c : E3) (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ) (f : E3 → ℝ)
    (hf : MemLp f 2) (hdec : HasDecay f c β ζ) :
    ∀ x : E3, x ≠ c → |f x| ≤ β * Real.exp (-ζ * ‖x - c‖) := by
  -- The finite-ray estimate needs no separate sign condition on ζ.
  clear hζ
  intro x hx
  by_contra! hbad
  let v := x - c
  have hv : v ≠ 0 := sub_ne_zero.mpr hx
  have hvc : v + c = x := sub_add_cancel x c
  let gap (w : E3) := ‖f (w + c)‖ - β * Real.exp (-ζ * ‖w‖)
  have hpos : 0 < gap v := by
    dsimp only [gap]
    rw [hvc, Real.norm_eq_abs]
    exact sub_pos.mpr hbad
  obtain ⟨ε, hε, hsmall⟩ := exists_between hpos
  have hc : ContinuousAt (fun w : E3 => f (w + c)) v := by
    have hfc : ContinuousAt f (v + c) := hvc.symm ▸ (hdec x hx).1.continuousAt
    exact hfc.comp (f := fun w : E3 => w + c) (by fun_prop)
  have hg : ContinuousAt gap v := by
    unfold gap
    exact hc.norm.sub (by fun_prop)
  have hnear : ∀ᶠ w in 𝓝 v, w ≠ 0 ∧ ε < gap w :=
    (eventually_ne_nhds hv).and (continuousAt_const.eventually_lt hg hsmall)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let δ : ℝ≥0 := ⟨ε, hε.le⟩
  have hδ : 0 < δ := NNReal.coe_pos.mp hε
  have hfin := (hf.comp_measurePreserving (measurePreserving_add_right volume c)).meas_ge_lt_top
    (by norm_num) (by norm_num) hδ.ne'
  apply hfin.ne
  refine large_dilations (v := v) hr ?_
  intro w hw t ht
  obtain ⟨hw0, hwgap⟩ := hball hw
  apply NNReal.coe_le_coe.mp
  exact hwgap.le.trans (ray_estimate hβ hdec hw0 ht)
