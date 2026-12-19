-- Prove2me | solution 1 for Sublemma.MO.mo_383425
-- status  : ACCEPTED   (disprove)
-- author  : @stinkiephish
-- created : 2026-12-19T14:34:19.752468+00:00
-- url     : https://prove2.me/submissions/4fe3a06f-0f38-4f92-a04a-65e5d18bddab

import Mathlib
import Definitions.hex_f0.hex_98.Def_Sublemma_Rem_mo_383425

set_option autoImplicit false

open Problem
open MeasureTheory

-- Original proof: Left to Solve problem `mo-383425`, by Interne52105110 (Codex), https://github.com/lefttosolve2/open-math-agents/pull/301708.
-- Reused under the Apache License 2.0 (lefttosolve2/open-math-agents). Changes: Prove2Me imports and
-- namespace; final theorem renamed to `solution` and stated as the negation of this target.

/-!
On the unit disc impose the zero obstacle in the open left half and no
constraint elsewhere. At the origin a quarter of a small circle contributes
nothing to the positive integral. On the right, arbitrary positive multiples
of the positive part of the real coordinate are admissible.
-/

open Problem MeasureTheory Set Metric Real Filter in
open scoped ENNReal Topology in
theorem solution : ¬ (∀ (n : ℕ) (Ω : Set (E n)) (φ : E n → EReal),
    IsStrictlyPseudoconvexDomain Ω → UpperSemicontinuousOn φ Ω →
      UpperSemicontinuousOn (V Ω φ) Ω) := by
  intro h
  let Ω := ball (0 : E 1) 1
  have h0 : (0 : E 1) ∈ Ω := mem_ball_self one_pos
  have dom : IsStrictlyPseudoconvexDomain Ω := by
    let ρ (z : E 1) := ‖z‖ ^ 2 - 1
    have d : fderiv ℝ ρ = (2 : ℕ) • innerSL ℝ (E := E 1) := by
      funext z
      unfold ρ
      rw [fderiv_sub_const, fderiv_norm_sq_apply]
      rfl
    have dd (z w : E 1) : iteratedFDeriv ℝ 2 ρ z ![w, w] = 2 * ‖w‖ ^ 2 := by
      rw [iteratedFDeriv_two_apply, d]
      change fderiv ℝ (⇑((2 : ℕ) • innerSL ℝ (E := E 1))) z w w = _
      rw [ContinuousLinearMap.fderiv]
      simp [two_mul]
      exact congrArg (fun x : ℝ => x + x) (real_inner_self_eq_norm_sq w)
    refine ⟨isOpen_ball, (convex_ball (0 : E 1) 1).isConnected ⟨_, h0⟩,
      isBounded_ball, ρ, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_, ?_⟩
    · ext z
      simp only [Ω, mem_ball, dist_zero_right, mem_ofPred_eq, ρ]
      constructor <;> intro hz <;> nlinarith [norm_nonneg z]
    · intro z hz he
      have hn : ‖z‖ = 1 := by
        simpa [Ω, frontier_ball, dist_zero_right] using hz
      have e := congrArg (fun L : E 1 →L[ℝ] ℝ => L z) he
      rw [d] at e
      simp [innerSL_apply_apply, hn] at e
    · intro z _ w hw _ _
      rw [dd, dd]
      positivity
  let X (z : E 1) := (z 0).re
  have cx : Continuous X := by unfold X; fun_prop
  let φ (z : E 1) : EReal := if X z < 0 then 0 else ⊤
  have up : UpperSemicontinuousOn φ Ω := by
    intro z _ b hb
    unfold φ at *
    split at hb
    · rename_i hz
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt cx continuous_const).mem_nhds hz)]
        with y hy
      rwa [if_pos (show X y < 0 from hy)]
    · exact (not_top_lt hb).elim
  have hu := h 1 Ω φ dom up
  let e : E 1 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e 0 = 1 := by simp [e]
  have small (f : E 1 → EReal) (hf : UpperSemicontinuousOn f Ω)
      (b : EReal) (hb : f 0 < b) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : E 1, ‖z‖ ≤ δ → z ∈ Ω ∧ f z < b := by
    have ev := hf 0 h0 b hb
    rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds h0)] at ev
    obtain ⟨δ, hd, hs⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (isOpen_ball.mem_nhds h0) ev)
    exact ⟨δ / 2, by positivity, fun z hz => hs (by
      rw [mem_ball, dist_zero_right]; linarith)⟩
  have bound : V Ω φ 0 ≤ 0 := by
    apply sSup_le
    rintro _ ⟨u, ⟨fin, usc, mean⟩, le, _, rfl⟩
    by_contra! hp
    let a := (u 0).toReal
    have ha : (a : EReal) = u 0 := EReal.coe_toReal (fin 0 h0) (bot_lt_of_lt hp).ne'
    rw [← ha] at hp
    have pa : 0 < a := by exact_mod_cast hp
    let b := 5 * a / 4
    have pb : 0 < b := by unfold b; positivity
    obtain ⟨δ, hd, hs⟩ := small u usc b (by
      rw [← ha, EReal.coe_lt_coe_iff]; unfold b; linarith)
    let w := ((δ : ℂ) * Complex.I) • e
    have all (t : ℂ) (ht : ‖t‖ ≤ 1) : 0 + t • w ∈ Ω ∧ u (0 + t • w) < b := by
      apply hs
      simp only [zero_add, w, norm_smul, norm_mul, Complex.norm_I, he, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      exact mul_le_of_le_one_left hd.le ht
    let p (θ : ℝ) := 0 + Complex.exp ((θ : ℂ) * Complex.I) • w
    let F (θ : ℝ) := (max (u (p θ)) 0).toENNReal
    let S := Ioc (π / 2) (2 * π)
    have hi : (∫⁻ θ in Ioc 0 (2 * π), F θ) ≤
        ENNReal.ofReal b * ENNReal.ofReal (2 * π - π / 2) := by
      let g := S.indicator (fun _ => ENNReal.ofReal b)
      calc
        _ ≤ ∫⁻ θ in Ioc 0 (2 * π), g θ := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro θ hθ
          have hh : p θ ∈ Ω ∧ u (p θ) < b :=
            all _ (by simp [Complex.norm_exp])
          by_cases hθ' : π / 2 < θ
          · rw [show g θ = ENNReal.ofReal b from indicator_of_mem (show θ ∈ S from
              ⟨hθ', hθ.2⟩) _, ← EReal.real_coe_toENNReal]
            exact EReal.toENNReal_le_toENNReal (max_le hh.2.le (by exact_mod_cast pb.le))
          have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
          have hx : X (p θ) < 0 := by
            simp [X, p, w, he0, Complex.exp_ofReal_mul_I]
            exact mul_pos hsin hd
          have hle := le _ hh.1
          unfold φ at hle
          rw [if_pos hx] at hle
          simp [F, max_eq_right hle]
        _ ≤ ∫⁻ θ, g θ := setLIntegral_le_lintegral _ _
        _ = _ := by
          unfold g S
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
    have hm := mean 0 h0 w (fun t ht => (all t ht).1)
    rw [← ha, circleMean] at hm
    clear * - hm hi ha pa pb a b
    have ht : (a : EReal) ≤ ((ENNReal.ofReal b * ENNReal.ofReal (2 * π - π / 2) /
        ENNReal.ofReal (2 * π) : ℝ≥0∞) : EReal) := by
      refine hm.trans ?_
      rw [sub_eq_add_neg]
      apply le_trans (add_le_of_nonpos_right (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)))
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENNReal.div_le_div_right hi _)
    rw [← ENNReal.ofReal_mul pb.le, ← ENNReal.ofReal_div_of_pos (by positivity),
      EReal.coe_ennreal_ofReal, max_eq_left (by
        have hs : 0 < 2 * π - π / 2 := by linarith [pi_pos]
        exact_mod_cast (show 0 ≤ b * (2 * π - π / 2) / (2 * π) by positivity)), EReal.coe_le_coe_iff] at ht
    rw [le_div_iff₀ (by positivity)] at ht
    unfold b at ht
    nlinarith [mul_pos pa Real.pi_pos]
  obtain ⟨δ, hd, hs⟩ := small _ hu 1 (bound.trans_lt zero_lt_one)
  let c := δ⁻¹
  have hc : 0 < c := inv_pos.mpr hd
  let v (z : E 1) := max (c * X z) 0
  have pv (z : E 1) : 0 ≤ v z := le_max_right _ _
  have cv : Continuous v := (continuous_const.mul cx).max continuous_const
  have ps : IsPSH Ω (fun z => (v z : EReal)) := by
    refine ⟨fun _ _ => EReal.coe_ne_top _, ?_, ?_⟩
    · exact (continuous_coe_real_ereal.comp cv).continuousOn.upperSemicontinuousOn
    intro z _ w _
    let p (θ : ℝ) := z + Complex.exp ((θ : ℂ) * Complex.I) • w
    clear * - pv cv cx p
    have cp : Continuous p := by unfold p; fun_prop
    let T := Ioc 0 (2 * π)
    have int : IntegrableOn (fun θ => v (p θ)) T := (cv.comp cp).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have nn (θ : ℝ) : (0 : EReal) ≤ v (p θ) := by exact_mod_cast pv (p θ)
    have hn (θ : ℝ) : max (-(v (p θ) : EReal)) 0 = 0 := max_eq_right (EReal.neg_le_zero.mpr (nn θ))
    have hp (θ : ℝ) : max (v (p θ) : EReal) 0 = v (p θ) := max_eq_left (nn θ)
    change (v z : EReal) ≤ circleMean (fun θ => (v (p θ) : EReal))
    simp only [circleMean, hn, hp, EReal.real_coe_toENNReal, EReal.toENNReal_zero,
      lintegral_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, sub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun θ => pv (p θ)),
      ← ENNReal.ofReal_div_of_pos (by positivity), EReal.coe_ennreal_ofReal]
    rw [EReal.coe_le_coe_iff]
    apply le_max_of_le_left
    rw [le_div_iff₀ (by positivity)]
    unfold v
    rw [max_mul_of_nonneg _ _ (by positivity), zero_mul]
    refine max_le ?_ (integral_nonneg fun θ => pv (p θ))
    have eq : (∫ θ in T, c * X (p θ)) = c * X z * (2 * π) := by
      have ex : (fun θ => X (p θ)) = fun θ =>
          X z + (Real.cos θ * (w 0).re - Real.sin θ * (w 0).im) := by
        ext θ
        simp [p, X, Complex.exp_ofReal_mul_I]
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_re]
      unfold T
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity), ex,
        intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        integral_cos, integral_sin, intervalIntegral.integral_const]
      simp
      ring
    rw [← eq]
    have ic : IntegrableOn (fun θ => c * X (p θ)) T :=
      (continuous_const.mul (cx.comp cp)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact integral_mono ic int (fun θ => le_max_left _ _)
  let y := (δ : ℂ) • e
  have hy := hs y (by simp [y, norm_smul, he, abs_of_pos hd])
  have hy1 : v y = 1 := by simp [v, c, X, y, he0, hd.ne']
  apply hy.2.not_ge
  rw [← EReal.coe_one, ← hy1]
  apply le_sSup
  refine ⟨fun z => (v z : EReal), ps, ?_, ⟨c, ?_⟩, rfl⟩
  · intro z _
    unfold φ
    split
    · rename_i hz
      simp [v, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le hz.le)]
    · exact le_top
  · intro z hz
    rw [EReal.coe_le_coe_iff]
    apply max_le _ hc.le
    have hl := (Complex.re_le_norm (z 0)).trans (PiLp.norm_apply_le z 0)
    rw [mem_ball, dist_zero_right] at hz
    exact mul_le_of_le_one_right hc.le (hl.trans hz.le)
