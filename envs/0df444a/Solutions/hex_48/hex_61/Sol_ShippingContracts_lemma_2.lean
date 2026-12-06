-- Prove2me | solution 1 for ShippingContracts.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:21:16.247651+00:00
-- url     : https://prove2.me/submissions/ad6bc855-2441-4fd6-b5e5-7bfc73f9a661

import Mathlib
import Definitions.hex_2a.hex_6d.Def_ShippingContracts_Model

open MeasureTheory ProbabilityTheory

namespace ShippingContracts.LemTwo

/-- The newsvendor cost `G(q) = E[c_o (q − D)⁺ + a (D − q)⁺]`. -/
noncomputable def nvCost (μ : Measure ℝ) (co a q : ℝ) : ℝ :=
  ∫ x, (co * max (q - x) 0 + a * max (x - q) 0) ∂μ

lemma nv_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a q : ℝ) :
    Integrable (fun x => co * max (q - x) 0 + a * max (x - q) 0) μ := by
  have h1 : Integrable (fun x : ℝ => q - x) μ := (integrable_const q).sub hint
  have h2 : Integrable (fun x : ℝ => x - q) μ := hint.sub (integrable_const q)
  exact (h1.pos_part.const_mul co).add (h2.pos_part.const_mul a)

lemma pos_int (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (a : ℝ) :
    Integrable (fun x : ℝ => max (a - x) 0) μ ∧ Integrable (fun x : ℝ => max (x - a) 0) μ :=
  ⟨((integrable_const a).sub hint).pos_part, (hint.sub (integrable_const a)).pos_part⟩

lemma nvCost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (a b q : ℝ) :
    nvCost μ a b q = a * ∫ x, max (q - x) 0 ∂μ + b * ∫ x, max (x - q) 0 ∂μ := by
  unfold nvCost
  rw [integral_add ((pos_int μ hint q).1.const_mul a) ((pos_int μ hint q).2.const_mul b),
    integral_const_mul, integral_const_mul]

lemma pos_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c : ℝ) :
    ∫ x, max (c - x) 0 ∂μ - ∫ x, max (x - c) 0 ∂μ = c - ∫ x, x ∂μ := by
  rw [← integral_sub (pos_int μ hint c).1 (pos_int μ hint c).2]
  have : (fun x : ℝ => max (c - x) 0 - max (x - c) 0) = fun x => c - x := by
    funext x
    rcases le_total x c with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [this, integral_sub (integrable_const c) hint, integral_const]
  simp

lemma ship_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c q : ℝ) (hcq : c ≤ q) :
    ∫ x, max (min q x - c) 0 ∂μ = ∫ x, max (x - c) 0 ∂μ - ∫ x, max (x - q) 0 ∂μ := by
  rw [← integral_sub (pos_int μ hint c).2 (pos_int μ hint q).2]
  congr 1; funext x
  rcases le_total x q with h | h
  · rw [min_eq_right h, max_eq_right (a := x - q) (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (a := q - c) (by linarith),
      max_eq_left (a := x - c) (by linarith), max_eq_left (a := x - q) (by linarith)]; ring

lemma ship_ge (μ : Measure ℝ) (c q : ℝ) (hqc : q ≤ c) :
    ∫ x, max (min q x - c) 0 ∂μ = 0 := by
  have : (fun x : ℝ => max (min q x - c) 0) = fun _ => 0 := by
    funext x; exact max_eq_right (by linarith [min_le_left q x])
  rw [this, integral_zero]

/-- On `{c ≤ q}`: `H(c, q) = N₁(q) + N₂(c) + u E[D]`. -/
lemma total_le (P : Params) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (c q : ℝ) (hcq : c ≤ q) :
    totalCost P μ c q = nvCost μ P.co (P.cu - P.uE) q + nvCost μ P.u (P.uE - P.u) c
      + P.u * ∫ x, x ∂μ := by
  have h1 := pos_sub μ hint c
  unfold totalCost
  rw [ship_le μ hint c q hcq, ← nvCost, nvCost_eq μ hint, nvCost_eq μ hint, nvCost_eq μ hint]
  linear_combination (-P.u) * h1

/-- On `{q ≤ c}`: `H(c, q) = G(q) + u c`. -/
lemma total_ge (P : Params) (μ : Measure ℝ) (c q : ℝ) (hqc : q ≤ c) :
    totalCost P μ c q = nvCost μ P.co P.cu q + P.u * c := by
  unfold totalCost; rw [ship_ge μ c q hqc, ← nvCost]; ring

lemma pos_convex (t s q1 q2 : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    max (t * q1 + s * q2) 0 ≤ t * max q1 0 + s * max q2 0 := by
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left q1 0) ht,
      mul_le_mul_of_nonneg_left (le_max_left q2 0) hs]
  · positivity

/-- `G` is convex: `G(t q₁ + s q₂) ≤ t G(q₁) + s G(q₂)`. -/
lemma nv_convex (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ => x) μ) (co a : ℝ) (hco : 0 ≤ co) (ha : 0 ≤ a)
    (t s q1 q2 : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    nvCost μ co a (t * q1 + s * q2) ≤ t * nvCost μ co a q1 + s * nvCost μ co a q2 := by
  unfold nvCost
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((nv_integrable μ hint co a q1).const_mul t) ((nv_integrable μ hint co a q2).const_mul s)]
  refine integral_mono (nv_integrable μ hint co a _)
    (((nv_integrable μ hint co a q1).const_mul t).add
      ((nv_integrable μ hint co a q2).const_mul s)) (fun x => ?_)
  have h1 := pos_convex t s (q1 - x) (q2 - x) ht hs
  have h2 := pos_convex t s (x - q1) (x - q2) ht hs
  have e1 : t * (q1 - x) + s * (q2 - x) = t * q1 + s * q2 - x := by linear_combination (-x) * hts
  have e2 : t * (x - q1) + s * (x - q2) = x - (t * q1 + s * q2) := by linear_combination x * hts
  rw [e1] at h1; rw [e2] at h2
  simp only
  nlinarith [mul_le_mul_of_nonneg_left h1 hco, mul_le_mul_of_nonneg_left h2 ha]

end ShippingContracts.LemTwo

open ShippingContracts ShippingContracts.LemTwo in
theorem solution (P : Params) (hPr : P.Prices) (hSh : P.Shipping) (hSC : P.uE ≤ P.cu)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ) :
    ConvexOn ℝ {x : ℝ × ℝ | x.1 ≤ x.2} (fun x => totalCost P μ x.1 x.2) ∧
    ConvexOn ℝ {x : ℝ × ℝ | x.2 < x.1} (fun x => totalCost P μ x.1 x.2) ∧
    ∀ q : ℝ, StrictMonoOn (fun cap => totalCost P μ cap q) (Set.Ioi q) := by
  have hint := hD.integrable
  have hco : 0 ≤ P.co := by unfold Params.co; linarith [hPr.s_lt_cProc]
  have hcu : 0 ≤ P.cu := by unfold Params.cu; linarith [hPr.cProc_lt_p]
  have hu := hSh.u_pos
  have huE := hSh.u_le_uE
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have : {x : ℝ × ℝ | x.1 ≤ x.2} = {x | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) x ≤ 0} := by
      ext x; simp
    rw [this]; exact convex_halfSpace_le (LinearMap.isLinear _) 0
  · rintro ⟨c1, q1⟩ h1 ⟨c2, q2⟩ h2 t s ht hs hts
    simp only [Set.mem_ofPred_eq] at h1 h2
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have hm : t * c1 + s * c2 ≤ t * q1 + s * q2 := by nlinarith
    rw [total_le P μ hint _ _ hm, total_le P μ hint _ _ h1, total_le P μ hint _ _ h2]
    have A := nv_convex μ hint P.co (P.cu - P.uE) hco (by linarith) t s q1 q2 ht hs hts
    have B := nv_convex μ hint P.u (P.uE - P.u) hu.le (by linarith) t s c1 c2 ht hs hts
    linear_combination A + B - (P.u * ∫ x, x ∂μ) * hts
  · have : {x : ℝ × ℝ | x.2 < x.1} = {x | (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) x < 0} := by
      ext x; simp [sub_neg]
    rw [this]; exact convex_halfSpace_lt (LinearMap.isLinear _) 0
  · rintro ⟨c1, q1⟩ h1 ⟨c2, q2⟩ h2 t s ht hs hts
    simp only [Set.mem_ofPred_eq] at h1 h2
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have hm : t * q1 + s * q2 ≤ t * c1 + s * c2 := by nlinarith
    rw [total_ge P μ _ _ hm, total_ge P μ _ _ h1.le, total_ge P μ _ _ h2.le]
    have A := nv_convex μ hint P.co P.cu hco hcu t s q1 q2 ht hs hts
    nlinarith
  · intro q a ha b hb hab
    simp only [Set.mem_Ioi] at ha hb
    simp only
    rw [total_ge P μ _ _ ha.le, total_ge P μ _ _ hb.le]
    nlinarith
