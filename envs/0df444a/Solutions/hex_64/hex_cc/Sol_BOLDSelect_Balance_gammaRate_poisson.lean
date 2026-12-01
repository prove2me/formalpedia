-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:45:33.999164+00:00
-- url     : https://prove2.me/submissions/2751ade1-daff-4828-9c15-8b9b92643bb0

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- `u log(u/θ) - u + θ ≥ (√u - √θ)^2` -/
lemma poiφ_ge (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    (Real.sqrt u - Real.sqrt θ) ^ 2 ≤ u * Real.log (u / θ) - u + θ := by
  have hsu := Real.sqrt_pos.2 hu
  have hsθ := Real.sqrt_pos.2 hθ
  have hu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hθ2 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  set s := Real.sqrt θ / Real.sqrt u with hs
  have hs0 : 0 < s := div_pos hsθ hsu
  have hlog : Real.log (u / θ) = -2 * Real.log s := by
    have : u / θ = (s ^ 2)⁻¹ := by
      rw [hs, div_pow, hu2, hθ2, inv_div]
    rw [this, Real.log_inv, Real.log_pow]; push_cast; ring
  have h1 := Real.log_le_sub_one_of_pos hs0
  have hus : u * s = Real.sqrt u * Real.sqrt θ := by
    rw [hs, mul_div_assoc', div_eq_iff hsu.ne']
    nth_rewrite 1 [← hu2]; ring
  rw [hlog]
  nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]

/-- `u log(u/θ) - u + θ ≤ (u - θ)^2 / θ` -/
lemma poiφ_le (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    u * Real.log (u / θ) - u + θ ≤ (u - θ) ^ 2 / θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hθ)
  have e : (u - θ) ^ 2 / θ = u * (u / θ - 1) - u + θ := by field_simp; ring
  rw [e]; nlinarith [mul_le_mul_of_nonneg_left h hu.le]

lemma poiφ_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε ^ 2 / (9 * B)) B ≤ u * Real.log (u / θ) - u + θ := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  refine le_trans ?_ (poiφ_ge u θ hu hθ)
  have hsu := Real.sqrt_pos.2 hu
  have hsθ := Real.sqrt_pos.2 hθ
  have hsB := Real.sqrt_pos.2 hB
  have hu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hθ2 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  have hB2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  have hθB' : Real.sqrt θ ≤ Real.sqrt B := Real.sqrt_le_sqrt hθB
  by_cases h4 : u ≤ 4 * B
  · refine le_trans (min_le_left _ _) ?_
    have hu' : Real.sqrt u ≤ 2 * Real.sqrt B := by
      rw [show 2 * Real.sqrt B = Real.sqrt (4 * B) by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h4
    have hsum : (Real.sqrt u + Real.sqrt θ) ^ 2 ≤ 9 * B := by nlinarith
    have hprod : (Real.sqrt u - Real.sqrt θ) ^ 2 * (Real.sqrt u + Real.sqrt θ) ^ 2 = (u - θ) ^ 2 := by
      rw [← mul_pow]; congr 1; nlinarith
    have hε2 : ε ^ 2 ≤ (u - θ) ^ 2 := by
      rw [← sq_abs (u - θ)]; exact pow_le_pow_left₀ hε0.le hε.le 2
    rw [div_le_iff₀ (by positivity)]
    have : (Real.sqrt u - Real.sqrt θ) ^ 2 * (Real.sqrt u + Real.sqrt θ) ^ 2 ≤
        (Real.sqrt u - Real.sqrt θ) ^ 2 * (9 * B) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    linarith
  · refine le_trans (min_le_right _ _) ?_
    push Not at h4
    have hu' : 2 * Real.sqrt B ≤ Real.sqrt u := by
      rw [show 2 * Real.sqrt B = Real.sqrt (4 * B) by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h4.le
    nlinarith

lemma poiD_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε / (2 * B)) (1 / 2) ≤ |Real.log (u / θ)| := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  rcases lt_or_ge θ u with h | h
  · -- `log (u/θ) ≥ 1 - θ/u = (u - θ)/u`
    have h1 := Real.log_le_sub_one_of_pos (div_pos hθ hu)
    rw [Real.log_div hθ.ne' hu.ne'] at h1
    have hpos : 0 ≤ Real.log (u / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
    rw [abs_of_nonneg hpos, Real.log_div hu.ne' hθ.ne']
    have hab : |u - θ| = u - θ := abs_of_pos (by linarith)
    rw [hab] at hε
    have e : θ / u - 1 = -((u - θ) / u) := by field_simp; ring
    rw [e] at h1
    by_cases h2 : u ≤ 2 * B
    · refine le_trans (min_le_left _ _) ?_
      have : ε / (2 * B) ≤ (u - θ) / u := by
        rw [div_le_div_iff₀ (by positivity) hu]; nlinarith
      linarith
    · refine le_trans (min_le_right _ _) ?_
      have : 1 / 2 ≤ (u - θ) / u := by
        rw [div_le_div_iff₀ (by norm_num) hu]; linarith
      linarith
  · -- `log (θ/u) ≥ 1 - u/θ = (θ - u)/θ`
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hθ)
    have hneg : Real.log (u / θ) ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one hθ]; exact h)
    rw [abs_of_nonpos hneg]
    have hab : |u - θ| = θ - u := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [hab] at hε
    have h2 := Real.log_le_sub_one_of_pos (div_pos hθ hu)
    rw [Real.log_div hθ.ne' hu.ne'] at h2
    rw [Real.log_div hu.ne' hθ.ne']
    have h3 : 1 - u / θ ≤ Real.log θ - Real.log u := by
      have := Real.log_le_sub_one_of_pos (div_pos hu hθ)
      rw [Real.log_div hu.ne' hθ.ne'] at this; linarith
    have e : 1 - u / θ = (θ - u) / θ := by field_simp
    rw [e] at h3
    refine le_trans (min_le_left _ _) ?_
    have : ε / (2 * B) ≤ (θ - u) / θ := by
      rw [div_le_div_iff₀ (by positivity) hθ]; nlinarith
    linarith

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ =
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
include hFam

lemma pf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((u * Real.log (u / θ) - u + θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_pos hu]

lemma pf_rateI_zero (x : Fin M) (θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x 0 θ = ((θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x 0 θ hθ, if_neg (lt_irrefl 0), if_pos rfl]

lemma pf_rateI_neg (x : Fin M) (u θ : ℝ) (hu : u < 0) (hθ : 0 < θ) :
    rateI Fam x u θ = ⊤ := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_neg (not_lt.2 hu.le), if_neg hu.ne]

lemma pf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma pf_effDom (x : Fin M) : effDom Fam x = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  apply Subset.antisymm
  · intro p hp
    have hS : {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
    have hp' : rateI Fam x p.1 p.2 ≠ ⊤ := mem_of_mem_nhds hS
    by_cases hθ : 0 < p.2
    · refine ⟨?_, hθ⟩
      by_contra hu
      push Not at hu
      have hcont : Continuous (fun t : ℝ => (p.1 - t, p.2)) := by fun_prop
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 - t, p.2) ∈ {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} := by
        apply hcont.continuousAt.preimage_mem_nhds
        simpa using hS
      obtain ⟨t, ht, ht0⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
      have ht0' : 0 < t := ht0
      exact ht (pf_rateI_neg Fam hFam x (p.1 - t) p.2 (by linarith) hθ)
    · exfalso
      by_cases hne : p.1 = p.2
      · have hcont : Continuous (fun t : ℝ => (p.1, p.2 - t)) := by fun_prop
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1, p.2 - t) ∈ {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} := by
          apply hcont.continuousAt.preimage_mem_nhds
          simpa using hS
        obtain ⟨t, ht, ht0⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
        have ht0' : 0 < t := ht0
        exact ht (pf_rateI_top_θ Fam hFam x p.1 (p.2 - t) (by linarith [not_lt.1 hθ])
          (by rw [hne]; linarith))
      · exact hp' (pf_rateI_top_θ Fam hFam x p.1 p.2 (not_lt.1 hθ) hne)
  · intro p hp
    have hO : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    refine interior_mono ?_ (hO.interior_eq.symm ▸ hp)
    intro q hq
    rw [Set.mem_ofPred_eq, pf_rateI_pos Fam hFam x q.1 q.2 hq.1 hq.2]
    exact EReal.coe_ne_top _

lemma pf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = Real.log (u / θ) := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u]
      fun v => v * (Real.log v - Real.log θ) - v + θ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [pf_rateI_pos Fam hFam x v θ hv hθ, EReal.toReal_coe, Real.log_div hv.ne' hθ.ne']
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => v * (Real.log v - Real.log θ) - v + θ)
      (1 * (Real.log u - Real.log θ) + u * u⁻¹ - 1) u := by
    have h1 : HasDerivAt (fun v => Real.log v - Real.log θ) u⁻¹ u :=
      (Real.hasDerivAt_log hu.ne').sub_const _
    exact (((hasDerivAt_id u).mul h1).sub (hasDerivAt_id u)).add_const θ
  rw [hd.deriv, Real.log_div hu.ne' hθ.ne', mul_inv_cancel₀ hu.ne']
  ring

lemma pf_rateD_hasDeriv (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    HasDerivAt (fun v => rateD Fam x v θ) (1 / u) u := by
  have hloc : (fun v => rateD Fam x v θ) =ᶠ[𝓝 u] fun v => Real.log v - Real.log θ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [pf_rateD Fam hFam x v θ hv hθ, Real.log_div hv.ne' hθ.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  rw [one_div]
  exact (Real.hasDerivAt_log hu.ne').sub_const _

end family

end BOLDSelect.Balance


namespace BOLDSelect.Balance

lemma p4_pos_of_mem {p q v : ℝ} (hp : 0 < p) (hq : 0 < q) (hv : v ∈ uIcc p q) : 0 < v := by
  rcases le_total p q with h | h
  · rw [uIcc_of_le h] at hv; linarith [hv.1]
  · rw [uIcc_of_ge h] at hv; linarith [hv.1]

/-- `exp` of a weighted average of `log p, log q` lies between `p` and `q` -/
lemma p4_wgm_mem (A B p q : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (hp : 0 < p)
    (hq : 0 < q) : Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) ∈ uIcc p q := by
  set L := (A * Real.log p + B * Real.log q) / (A + B) with hL
  rcases le_total p q with h | h
  · have hl : Real.log p ≤ Real.log q := Real.log_le_log hp h
    rw [uIcc_of_le h]
    constructor
    · rw [← Real.exp_log hp]
      apply Real.exp_le_exp.2
      rw [hL, le_div_iff₀ hAB]; nlinarith
    · rw [← Real.exp_log hq]
      apply Real.exp_le_exp.2
      rw [hL, div_le_iff₀ hAB]; nlinarith
  · have hl : Real.log q ≤ Real.log p := Real.log_le_log hq h
    rw [uIcc_of_ge h]
    constructor
    · rw [← Real.exp_log hq]
      apply Real.exp_le_exp.2
      rw [hL, le_div_iff₀ hAB]; nlinarith
    · rw [← Real.exp_log hp]
      apply Real.exp_le_exp.2
      rw [hL, div_le_iff₀ hAB]; nlinarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hN : 0 < N x + N y) (u : ℝ)
    (hu : u = Real.exp (((N x : ℝ) * Real.log (θ x) + (N y : ℝ) * Real.log (θ y)) /
      ((N x : ℝ) + (N y : ℝ)))) :
    root Fam N θ x y = u ∧
      gammaRate Fam N θ x y =
        ENNReal.ofReal ((N x : ℝ) * θ x + (N y : ℝ) * θ y - ((N x : ℝ) + (N y : ℝ)) * u) := by
  set A := (N x : ℝ) with hA
  set B := (N y : ℝ) with hB
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hAB : 0 < A + B := by rw [hA, hB]; exact_mod_cast hN
  have hmem : u ∈ uIcc (θ x) (θ y) := by
    rw [hu]; exact p4_wgm_mem A B (θ x) (θ y) hA0 hB0 hAB hθx hθy
  have hu0 : 0 < u := p4_pos_of_mem hθx hθy hmem
  -- equation (10) on the segment reads `(A+B) log v = A log θx + B log θy`
  have h10 : ∀ v ∈ uIcc (θ x) (θ y),
      A * rateD Fam x v (θ x) + B * rateD Fam y v (θ y) =
        (A + B) * Real.log v - (A * Real.log (θ x) + B * Real.log (θ y)) := fun v hv => by
    have hv0 := p4_pos_of_mem hθx hθy hv
    rw [pf_rateD Fam hFam x v (θ x) hv0 hθx, pf_rateD Fam hFam y v (θ y) hv0 hθy,
      Real.log_div hv0.ne' hθx.ne', Real.log_div hv0.ne' hθy.ne']
    ring
  have hlogu : (A + B) * Real.log u = A * Real.log (θ x) + B * Real.log (θ y) := by
    rw [hu, Real.log_exp]; field_simp
  have heq : A * rateD Fam x u (θ x) + B * rateD Fam y u (θ y) = 0 := by
    rw [h10 u hmem, hlogu, sub_self]
  have hex : ∃ v ∈ uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x v (θ x) + (N y : ℝ) * rateD Fam y v (θ y) = 0 := ⟨u, hmem, heq⟩
  have hroot : root Fam N θ x y = u := by
    unfold root
    rw [dif_pos hex]
    obtain ⟨hcm, hcs⟩ := hex.choose_spec
    set c := hex.choose
    have hc0 := p4_pos_of_mem hθx hθy hcm
    have h1 := h10 c hcm
    rw [hcs] at h1
    have hlc : Real.log c = Real.log u := by
      have : (A + B) * Real.log c = (A + B) * Real.log u := by rw [hlogu]; linarith
      exact mul_left_cancel₀ hAB.ne' this
    exact Real.log_injOn_pos hc0 hu0 hlc
  refine ⟨hroot, ?_⟩
  unfold gammaRate rateE
  rw [hroot, pf_rateI_pos Fam hFam x u (θ x) hu0 hθx, pf_rateI_pos Fam hFam y u (θ y) hu0 hθy,
    EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
  have hφ : ∀ t : ℝ, 0 < t → 0 ≤ u * Real.log (u / t) - u + t := fun t ht => by
    have := Real.log_le_sub_one_of_pos (div_pos ht hu0)
    rw [Real.log_div ht.ne' hu0.ne'] at this
    rw [Real.log_div hu0.ne' ht.ne']
    have e : t / u - 1 = (t - u) / u := by field_simp
    rw [e] at this
    have := mul_le_mul_of_nonneg_left this hu0.le
    rw [mul_div_cancel₀ _ hu0.ne'] at this
    nlinarith
  rw [← ENNReal.ofReal_natCast (N x), ← ENNReal.ofReal_natCast (N y),
    ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hB0,
    ← ENNReal.ofReal_add (mul_nonneg hA0 (hφ _ hθx)) (mul_nonneg hB0 (hφ _ hθy))]
  congr 1
  rw [Real.log_div hu0.ne' hθx.ne', Real.log_div hu0.ne' hθy.ne']
  linear_combination u * hlogu
