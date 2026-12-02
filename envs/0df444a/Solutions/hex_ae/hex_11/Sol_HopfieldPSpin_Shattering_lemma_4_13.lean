-- Prove2me | solution 1 for HopfieldPSpin.Shattering.lemma_4_13
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:45.354083+00:00
-- url     : https://prove2.me/submissions/5c972da4-0912-40a4-b06e-48bcf9d262bf

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

private noncomputable def radius (ε : ℝ) (p : ℕ) : ℝ := 1 / (2 * (p : ℝ) ^ (1+ε/4))
private noncomputable def bigRadius (ε : ℝ) (p : ℕ) : ℝ := ε / (8 * (p : ℝ))
private noncomputable def gap (p : ℕ) (β r R : ℝ) : ℝ :=
  ⨅ x : Set.Icc r R, β^2 / 2 *
    ((1-(1-2*(x : ℝ))^p) / (1+(1-2*(x : ℝ))^p)) - Real.binEntropy x

private theorem entropy_upper {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.binEntropy x ≤ x * (1 - Real.log x) := by
  have hd : 0 < 1-x := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hd
  have hm := mul_le_mul_of_nonneg_left hlog hd.le
  have heq : (1-x)*(1-(1-x)⁻¹) = -x := by field_simp <;> ring
  rw [heq] at hm
  simp only [Real.binEntropy, Real.log_inv]
  nlinarith

private theorem ratio_bound (p : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    ((p : ℝ)*x) / (1+(p : ℝ)*x) ≤ (1-(1-2*x)^p) / (1+(1-2*x)^p) := by
  have hq : 0 ≤ 1-2*x := by linarith
  have hqp : 0 ≤ (1-2*x)^p := pow_nonneg hq _
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 2*x by linarith) p
  have hp := pow_le_one₀ (n := p) (mul_nonneg hq (show 0 ≤ 1+2*x by linarith))
    (show (1-2*x)*(1+2*x) ≤ 1 by nlinarith [sq_nonneg x])
  rw [mul_pow] at hp
  have hm := mul_le_mul_of_nonneg_left hb hqp
  have hprod : (1-2*x)^p * (1+2*(p : ℝ)*x) ≤ 1 := by nlinarith
  rw [div_le_div_iff₀ (by positivity : 0 < 1+(p : ℝ)*x) (by linarith : 0 < 1+(1-2*x)^p)]
  nlinarith

private theorem fraction_bound {u δ : ℝ} (hu0 : 0 ≤ u) (huδ : u ≤ δ) :
    (1-δ)*u ≤ u/(1+u) := by
  rw [le_div_iff₀ (by linarith : 0 < 1+u)]
  have hδ : 0 ≤ δ := hu0.trans huδ
  nlinarith [mul_nonneg hu0 (sub_nonneg.mpr huδ), mul_nonneg hδ (sq_nonneg u)]

private theorem coefficient_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1+ε/2+ε ≤ (1+ε)^2*(1-ε/8) := by
  nlinarith [sq_nonneg ε,
    mul_nonneg (show 0 ≤ 1-ε by linarith) (sq_nonneg ε)]

private theorem radius_pos {ε : ℝ} {p : ℕ} (hp : 0 < (p : ℝ)) : 0 < radius ε p := by
  dsimp [radius]
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _))

private theorem radius_log {ε : ℝ} {p : ℕ} (hp : 0 < (p : ℝ)) :
    Real.log (radius ε p) = -Real.log 2 - (1+ε/4)*Real.log p := by
  rw [radius, one_div, Real.log_inv, Real.log_mul (by norm_num)
    (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp]
  ring

private theorem pointwise_gap {ε : ℝ} {p : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp : 1 < (p : ℝ))
    (hlarge : Real.log 2 + 1 ≤ (ε/4)*Real.log p)
    {x β : ℝ} (hx0 : 0 < x) (hxr : radius ε p ≤ x)
    (hxR : x ≤ bigRadius ε p)
    (hβ : (1+ε)*Real.sqrt (2*Real.log p/p) ≤ β) :
    ε*x*Real.log p ≤ β^2/2 * ((1-(1-2*x)^p)/(1+(1-2*x)^p)) - Real.binEntropy x := by
  have hp0 : 0 < (p : ℝ) := lt_trans (by norm_num) hp
  have hlog : 0 < Real.log p := Real.log_pos hp
  have hxhalf : x < 1/2 := by
    have hr := (le_div_iff₀ (show 0 < 8*(p : ℝ) by positivity)).mp hxR
    have hpos := mul_pos (show 0 < (p : ℝ)-1 by linarith) hx0
    nlinarith
  have hpx : (p : ℝ)*x ≤ ε/8 := by
    have hr : x * (8*(p : ℝ)) ≤ ε := (le_div_iff₀ (by positivity)).mp hxR
    nlinarith
  have hrat := (fraction_bound (mul_nonneg (Nat.cast_nonneg p) hx0.le) hpx).trans
    (ratio_bound p hx0.le hxhalf.le)
  have hsqrt : (Real.sqrt (2*Real.log p/p))^2 = 2*Real.log p/p :=
    Real.sq_sqrt (by positivity)
  have hb2 := pow_le_pow_left₀
    (mul_nonneg (show 0 ≤ 1+ε by linarith) (Real.sqrt_nonneg _)) hβ 2
  rw [mul_pow, hsqrt] at hb2
  have hb2' : (1+ε)^2*Real.log p/p ≤ β^2/2 := by
    calc
      _ = ((1+ε)^2*(2*Real.log p/p))/2 := by ring
      _ ≤ β^2/2 := div_le_div_of_nonneg_right hb2 (by norm_num)
  have hlow0 : 0 ≤ (1-ε/8)*((p : ℝ)*x) :=
    mul_nonneg (by linarith) (by positivity)
  have hprod := mul_le_mul hb2' hrat hlow0 (show 0 ≤ β^2/2 by positivity)
  have heq : ((1+ε)^2*Real.log p/p) * ((1-ε/8)*((p : ℝ)*x)) =
      (1+ε)^2*(1-ε/8)*x*Real.log p := by field_simp <;> ring
  rw [heq] at hprod
  have hent := entropy_upper hx0 (by linarith)
  have hlogr := Real.log_le_log (radius_pos hp0) hxr
  rw [radius_log hp0] at hlogr
  have hm := mul_le_mul_of_nonneg_left hlogr hx0.le
  have hlarge' := mul_le_mul_of_nonneg_left hlarge hx0.le
  have hc := mul_le_mul_of_nonneg_right (coefficient_bound hε0 hε1)
    (mul_nonneg hx0.le hlog.le)
  nlinarith

/-- The mesoscopic annulus has a positive uniform free-energy gap for all large orders. -/
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
      2 * radius ε p < bigRadius ε p ∧ bigRadius ε p < 1/2 ∧
      ∀ β : ℝ, (1+ε)*Real.sqrt (2*Real.log p/p) ≤ β →
        ε*radius ε p*Real.log p ≤ gap p β (radius ε p) (bigRadius ε p) ∧
        0 < ε*radius ε p*Real.log p := by
  have hn : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (show 0 < ε/4 by linarith)).comp hn
  have hpow' := Filter.Tendsto.const_mul_atTop hε0 hpow
  have hlog := Filter.Tendsto.const_mul_atTop (show 0 < ε/4 by linarith)
    (Real.tendsto_log_atTop.comp hn)
  have he : ∀ᶠ p : ℕ in atTop,
      1 < (p : ℝ) ∧ 8 < ε*(p : ℝ)^(ε/4) ∧ Real.log 2+1 ≤ (ε/4)*Real.log p := by
    filter_upwards [hn.eventually_gt_atTop 1, hpow'.eventually_gt_atTop 8,
      hlog.eventually_ge_atTop (Real.log 2+1)] with p hp hq hl
    exact ⟨hp, hq, hl⟩
  obtain ⟨p₀, hp₀⟩ := he.exists_forall_of_atTop
  refine ⟨p₀, ?_⟩
  intro p hp
  obtain ⟨hp1,hpow,hlog⟩ := hp₀ p hp
  have hp0 : 0 < (p : ℝ) := lt_trans (by norm_num) hp1
  have hr0 : 0 < radius ε p := radius_pos hp0
  have hq0 : 0 < (p : ℝ)^(ε/4) := Real.rpow_pos_of_pos hp0 _
  have hrR : 2*radius ε p < bigRadius ε p := by
    rw [radius, Real.rpow_add hp0, Real.rpow_one, bigRadius, mul_one_div]
    apply (div_lt_div_iff₀ (show 0 < 2*((p : ℝ)*(p : ℝ)^(ε/4)) by positivity)
      (show 0 < 8*(p : ℝ) by positivity)).2
    nlinarith [mul_lt_mul_of_pos_left hpow hp0]
  have hR : bigRadius ε p < 1/2 := by
    rw [bigRadius, div_lt_iff₀ (show 0 < 8*(p : ℝ) by positivity)]
    nlinarith
  refine ⟨hrR,hR,?_⟩
  intro β hβ
  constructor
  · have hrle : radius ε p ≤ bigRadius ε p := by linarith
    letI : Nonempty (Set.Icc (radius ε p) (bigRadius ε p)) :=
      ⟨⟨radius ε p, le_rfl, hrle⟩⟩
    apply le_ciInf
    intro x
    have hx0 : 0 < (x : ℝ) := hr0.trans_le x.property.1
    have hh := pointwise_gap hε0 hε1 hp1 hlog hx0 x.property.1 x.property.2 hβ
    have hleft := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left x.property.1 hε0.le) (Real.log_pos hp1).le
    exact hleft.trans hh
  · exact mul_pos (mul_pos hε0 hr0) (Real.log_pos hp1)

#print axioms solution
