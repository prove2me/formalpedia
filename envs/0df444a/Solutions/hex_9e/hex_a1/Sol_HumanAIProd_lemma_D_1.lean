-- Prove2me | solution 1 for HumanAIProd.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:52.680547+00:00
-- url     : https://prove2.me/submissions/96a2d8e4-a71a-496f-ba30-15f40c7a0827

import Mathlib
import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

open HumanAIProd Set Filter

private lemma optimizer (f : ℝ → ℝ) (hf : Continuous f) (tail : ∀ᶠ x in atTop, f x < f 0) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x} (largestMaximizer f) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 tail
  let S := {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x}
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hf.continuousOn
  have hne : S.Nonempty := by
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rcases le_total y (max R 0) with h | h
    · exact hmax ⟨hy, h⟩
    · exact (hR y ((le_max_left _ _).trans h)).le.trans (hmax ⟨le_rfl, h0⟩)
  have hb : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    exact le_of_not_gt fun h => (hR x h.le).not_ge (hx.2 0 le_rfl)
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ {x | ∀ y, 0 ≤ y → f y ≤ f x})
    simp only [ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const hf)
  exact ⟨hc.csSup_mem hne hb, fun _ hx => le_csSup hb hx⟩


private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]

private lemma increments {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) (hab : a ≤ b) :
    p (y+b) - p (x+b) ≤ p (y+a) - p (x+a) := by
  let f := fun z => p (z+b) - p (z+a)
  have hd (z : ℝ) : HasDerivAt f (deriv p (z+b) - deriv p (z+a)) z := by
    simpa [f, Function.comp_def] using!
      (((hp.diff (z+b)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const b)).sub
        ((hp.diff (z+a)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const a)))
  have hf : Differentiable ℝ f := fun z => (hd z).differentiableAt
  have hm : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hd z).deriv]
    exact sub_nonpos.2 (hp.concave.antitoneOn_deriv (fun t _ => hp.diff t)
      (add_nonneg hz' ha) (add_nonneg hz' (ha.trans hab)) (by linarith))
  have ht := hm hx (hx.trans hxy) hxy
  unfold f at ht
  linarith

private lemma best {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {u v q : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let f := fun e => q*p (e+u) + (1-q)*p (e+v) - γ*e
    IsGreatest {e : ℝ | 0 ≤ e ∧ ∀ y, 0 ≤ y → f y ≤ f e} (largestMaximizer f) := by
  intro f
  apply optimizer
  · have hp' := hp.diff.continuous
    unfold f
    fun_prop
  · filter_upwards [growthTail hp u (f 0), eventually_ge_atTop 0] with e he he'
    apply lt_of_le_of_lt _ he
    have hm := hp.mono (add_nonneg he' hv) (add_nonneg he' (hv.trans hu))
      (add_le_add_right hu e)
    change q*p (e+u) + (1-q)*p (e+v) - γ*e ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.2 hq')]

private lemma compareBest {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {u v q U V Q : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hV : v ≤ V) (hU : u ≤ U) (hUV : V ≤ U) (hQ : q ≤ Q) (hQ' : Q ≤ 1) :
    largestMaximizer (fun e => Q*p (e+U) + (1-Q)*p (e+V) - γ*e) ≤
    largestMaximizer (fun e => q*p (e+u) + (1-q)*p (e+v) - γ*e) := by
  have A := best hp hv hu hq hq'
  have B := best hp (hv.trans hV) hUV (hq.trans hQ) hQ'
  by_contra! h
  apply h.not_ge
  refine A.2 ⟨B.1.1, fun z hz => (A.1.2 z hz).trans ?_⟩
  have i := increments hp A.1.1 h.le (hv.trans hu) hU
  have j := increments hp A.1.1 h.le hv hV
  have k := increments hp A.1.1 h.le hv hu
  linarith only [B.1.2 _ A.1.1, mul_le_mul_of_nonneg_left i (hq.trans hQ),
    mul_le_mul_of_nonneg_left j (sub_nonneg.2 hQ'), mul_le_mul_of_nonneg_left k (sub_nonneg.2 hQ)]

theorem solution (p : ℝ → ℝ) (γ : ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ) :
    (∀ abar q, 0 ≤ abar → 0 ≤ q → q ≤ 1 →
        AntitoneOn (fun s => effort p (fun s a => s + a) γ s abar q) (Ici 0)) ∧
      (∀ s q, 0 ≤ s → 0 ≤ q → q ≤ 1 →
        AntitoneOn (fun abar => effort p (fun s a => s + a) γ s abar q) (Ici 0)) ∧
      (∀ s abar, 0 ≤ s → 0 ≤ abar →
        AntitoneOn (fun q => effort p (fun s a => s + a) γ s abar q) (Icc 0 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a q ha hq hq' s hs t ht hst
    exact compareBest hp (add_nonneg hs le_rfl) (by dsimp; linarith) hq hq'
      (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) le_rfl hq'
  · intro s q hs hq hq' a ha b hb hab
    exact compareBest hp (add_nonneg hs le_rfl) (add_le_add_right ha s) hq hq'
      le_rfl (add_le_add_right hab s) (add_le_add_right hb s) le_rfl hq'
  · intro s a hs ha q hq r hr hqr
    exact compareBest hp (add_nonneg hs le_rfl) (add_le_add_right ha s) hq.1 hq.2
      le_rfl le_rfl (add_le_add_right ha s) hqr hr.2
