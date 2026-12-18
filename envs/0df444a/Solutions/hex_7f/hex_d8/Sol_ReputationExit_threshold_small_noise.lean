-- Prove2me | solution 1 for ReputationExit.threshold_small_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:50:47.932959+00:00
-- url     : https://prove2.me/submissions/d9488b05-e3b1-4451-9275-030ca6cdafa6

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

-- ===== part P5A =====


namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

/-- `Q(t) = ∫_{(-∞,t)} q`. -/
def Qc (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ e in Iic t, q e

variable {q : ℝ → ℝ}

lemma Qc_sub (hqi : Integrable q) (a b : ℝ) : Qc q b - Qc q a = ∫ e in a..b, q e :=
  intervalIntegral.integral_Iic_sub_Iic hqi.integrableOn hqi.integrableOn

lemma Qc_cont (hqi : Integrable q) : Continuous (Qc q) := by
  have e : Qc q = fun b => Qc q 0 + ∫ e in (0 : ℝ)..b, q e := by
    funext b; rw [← Qc_sub hqi]; ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hqi.intervalIntegrable) 0)

lemma Qc_strictMono (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) : StrictMono (Qc q) := by
  intro a b hab
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hqi.intervalIntegrable
    (fun x _ => hqpos x) hab
  rw [← Qc_sub hqi] at this; linarith

lemma Qc_nonneg (hqpos : ∀ x, 0 < q x) (t : ℝ) : 0 ≤ Qc q t :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => (hqpos x).le)

lemma Qc_le_one (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1) (t : ℝ) :
    Qc q t ≤ 1 := by
  rw [← hq1]
  exact setIntegral_le_integral hqi (Eventually.of_forall (fun x => (hqpos x).le))

/-- The aggregate attack against a cutoff profile. -/
lemma attack_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

/-- **Regime-change threshold of a cutoff profile.** If every dissident attacks exactly below
the signal `x`, the regime falls (`θ ≤ A(θ)`) exactly at the strengths `θ ≤ θ̂(x)`, and the
threshold `θ̂` is strictly increasing in the cutoff. -/
theorem cutoff_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) :
    ∃ θh : ℝ → ℝ, StrictMono θh ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
  -- `φ_x(θ) = Q((x-θ)/ς) - θ` is continuous and strictly decreasing
  set φ : ℝ → ℝ → ℝ := fun x θ => Qc G.q ((x - θ) / ς) - θ with hφ
  have hanti : ∀ x, StrictAnti (φ x) := by
    intro x a b hab
    have : (x - b) / ς < (x - a) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ]; linarith
  have hcont : ∀ x, Continuous (φ x) := fun x =>
    ((Qc_cont hqi).comp ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
  have hroot : ∀ x, ∃ θ, φ x θ = 0 := by
    intro x
    have h1 : 0 ≤ φ x (-1) := by
      simp only [hφ]; linarith [Qc_nonneg hqpos ((x - -1) / ς)]
    have h2 : φ x 2 ≤ 0 := by
      simp only [hφ]; linarith [Qc_le_one hqi hqpos hq1 ((x - 2) / ς)]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 2 by norm_num)
      (hcont x).continuousOn ⟨h2, h1⟩
    exact ⟨θ, hθ⟩
  choose θh hθh using hroot
  have hiff : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
    intro x θ
    rw [attack_cutoff G hς]
    have : θ ≤ Qc G.q ((x - θ) / ς) ↔ 0 ≤ φ x θ := by
      simp only [hφ]; constructor <;> intro h <;> linarith
    rw [this, ← hθh x]
    exact (hanti x).le_iff_ge
  refine ⟨θh, fun x y hxy => ?_, hiff⟩
  -- `θ̂(x) < θ̂(y)`
  have h1 : φ y (θh x) > 0 := by
    have hx := hθh x
    have : (x - θh x) / ς < (y - θh x) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ] at hx ⊢; linarith
  by_contra hle; push Not at hle
  have := (hanti y).antitone hle
  rw [hθh y] at this; linarith

end

end ReputationExit.P5

-- ===== part T2E =====


namespace ReputationExit.T2

open MeasureTheory Set Filter Topology

noncomputable section

variable {q : ℝ → ℝ}

lemma Qc_atTop (hqi : Integrable q) (hq1 : ∫ x, q x = 1) :
    Tendsto (P5.Qc q) atTop (𝓝 1) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := q) (s := fun t : ℝ => Iic t)
    (fun t => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 hab)
    (by rw [iUnion_Iic]; exact hqi.integrableOn)
  rw [iUnion_Iic, setIntegral_univ, hq1] at h
  exact h

lemma Qc_atBot : Tendsto (P5.Qc q) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

lemma div_atTop {a : ℝ} (ha : 0 < a) : Tendsto (fun ς : ℝ => a / ς) (𝓝[>] 0) atTop := by
  simp_rw [div_eq_mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop ha

end

end ReputationExit.T2

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem threshold_small_noise_main (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (x : ℝ) (θh : ℝ → ℝ)
    (hθh : ∀ ς > 0, ∀ θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh ς) :
    Tendsto θh (𝓝[>] 0) (𝓝 (max 0 (min x 1))) := by
  set m := max 0 (min x 1) with hm
  have hA : ∀ ς > 0, ∀ θ, G.attackMass ς (RegimeGame.cutoff x).1 θ = P5.Qc G.q ((x - θ) / ς) :=
    fun ς hς θ => P5.attack_cutoff G hς x θ
  have hpos : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς := self_mem_nhdsWithin
  -- lower bound `0 ≤ θh`
  have h0 : ∀ ς > 0, 0 ≤ θh ς := fun ς hς =>
    (hθh ς hς 0).1 (by rw [hA ς hς]; exact P5.Qc_nonneg hqpos _)
  -- upper bound `θh ≤ 1`
  have h1 : ∀ ς > 0, θh ς ≤ 1 := fun ς hς => by
    have := (hθh ς hς (θh ς)).2 le_rfl
    rw [hA ς hς] at this
    exact this.trans (P5.Qc_le_one hqi hqpos hq1 _)
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · filter_upwards [hpos] with ς hς; exact lt_of_lt_of_le ha0 (h0 ς hς)
    push_neg at ha0
    -- here `0 ≤ a < m = min x 1`
    have hax : a < min x 1 := by
      rcases le_total 0 (min x 1) with h | h
      · rw [hm, max_eq_right h] at ha; exact ha
      · rw [hm, max_eq_left h] at ha; linarith
    set θ0 := (a + min x 1) / 2 with hθ0
    have hθ0a : a < θ0 := by rw [hθ0]; linarith
    have hθ0x : θ0 < x := by rw [hθ0]; linarith [min_le_left x 1]
    have hθ01 : θ0 < 1 := by rw [hθ0]; linarith [min_le_right x 1]
    have hlim : Tendsto (fun ς => P5.Qc G.q ((x - θ0) / ς)) (𝓝[>] 0) (𝓝 1) :=
      (T2.Qc_atTop hqi hq1).comp (T2.div_atTop (by linarith))
    filter_upwards [hpos, hlim.eventually (lt_mem_nhds hθ01)] with ς hς hlt
    have : θ0 ≤ θh ς := (hθh ς hς θ0).1 (by rw [hA ς hς]; exact hlt.le)
    linarith
  · intro b hb
    by_cases hb1 : 1 < b
    · filter_upwards [hpos] with ς hς; exact lt_of_le_of_lt (h1 ς hς) hb1
    push_neg at hb1
    have hxb : max x 0 < b := by
      have : m ≤ b := hb.le
      rcases le_total x 0 with h | h
      · rw [max_eq_right h]; exact lt_of_le_of_lt (le_max_left _ _) hb
      · rcases le_total x 1 with h' | h'
        · rw [max_eq_left h]; rw [hm, min_eq_left h', max_eq_right h] at hb; exact hb
        · rw [hm, min_eq_right h', max_eq_right zero_le_one] at hb; linarith
    set θ1 := (max x 0 + b) / 2 with hθ1
    have hθ1b : θ1 < b := by rw [hθ1]; linarith
    have hθ1x : x < θ1 := by rw [hθ1]; linarith [le_max_left x 0]
    have hθ1p : 0 < θ1 := by rw [hθ1]; linarith [le_max_right x 0]
    have hlim : Tendsto (fun ς => P5.Qc G.q ((x - θ1) / ς)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ς : ℝ => (x - θ1) / ς) (𝓝[>] 0) atBot := by
        have := T2.div_atTop (a := θ1 - x) (by linarith)
        have h3 := tendsto_neg_atTop_atBot.comp this
        refine h3.congr (fun ς => ?_)
        simp only [Function.comp]; ring
      exact T2.Qc_atBot.comp h2
    filter_upwards [hpos, hlim.eventually (gt_mem_nhds hθ1p)] with ς hς hlt
    by_contra hc
    push_neg at hc
    have : θ1 ≤ θh ς := le_trans hθ1b.le hc
    have h4 := (hθh ς hς θ1).2 this
    rw [hA ς hς] at h4
    linarith

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (x : ℝ) (θh : ℝ → ℝ)
    (hθh : ∀ ς > 0, ∀ θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh ς) :
    Tendsto θh (𝓝[>] 0) (𝓝 (max 0 (min x 1))) :=
  ReputationExit.threshold_small_noise_main G hqpos hqi hq1 x θh hθh
