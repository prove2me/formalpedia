-- Prove2me | solution 1 for ChanceStateCtrl.General.theorem_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:51:58.25712+00:00
-- url     : https://prove2.me/submissions/59ae23e1-125b-43ae-bfa2-f263aa6a1416

import Mathlib
import Definitions.hex_7d.hex_f6.Def_ChanceStateCtrl_General_Setting
import Definitions.hex_87.hex_e8.Def_ChanceStateCtrl_General_Radial
import Theorems.hex_e8.hex_0b.Thm_ChanceStateCtrl_General_theorem_2_2_lipschitz
import Theorems.hex_09.hex_02.Thm_ChanceStateCtrl_General_eq_14_spherical_radial
import Theorems.hex_ff.hex_19.Thm_ChanceStateCtrl_General_theorem_2_2_subdiff

open MeasureTheory Filter Topology ProbabilityTheory
open ChanceStateCtrl.General

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CSCThm24Aux

/-! ### The chi CDF (General namespace version) -/

noncomputable def Feta (m : ℕ) (t : ℝ) : ℝ := (chiLaw m (Set.Icc 0 t)).toReal

lemma chiConst_nonneg (m : ℕ) : 0 ≤ chiConst m := by
  unfold chiConst
  refine inv_nonneg.2 (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

lemma chiDensity_nonneg (m : ℕ) (t : ℝ) : 0 ≤ chiDensity m t := by
  unfold chiDensity
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (chiConst_nonneg m) (pow_nonneg h _)) (Real.exp_pos _).le
  · exact le_rfl

lemma chiDensity_contOn (m : ℕ) : ContinuousOn (chiDensity m) (Set.Ici 0) := by
  have hc : Continuous fun t : ℝ => chiConst m * t ^ (m - 1) * Real.exp (-t ^ 2 / 2) := by
    fun_prop
  refine hc.continuousOn.congr fun t ht => ?_
  simp [chiDensity, if_pos (Set.mem_Ici.1 ht)]

lemma chiDensity_contAt (m : ℕ) (t : ℝ) (ht : 0 < t) : ContinuousAt (chiDensity m) t :=
  (chiDensity_contOn m).continuousAt (Ici_mem_nhds ht)

lemma chiDensity_ii (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (chiDensity m) volume a b := by
  refine ((chiDensity_contOn m).mono ?_).intervalIntegrable
  intro x hx
  rw [Set.uIcc] at hx
  exact Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)

lemma Feta_eq (m : ℕ) (t : ℝ) (ht : 0 ≤ t) : Feta m t = ∫ x in (0:ℝ)..t, chiDensity m x := by
  have hint : IntegrableOn (chiDensity m) (Set.Icc 0 t) :=
    ((chiDensity_contOn m).mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  rw [Feta, chiLaw, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (chiDensity_nonneg m)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ => chiDensity_nonneg m x),
    intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

lemma Feta_sub (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Feta m b - Feta m a = ∫ x in a..b, chiDensity m x := by
  rw [Feta_eq m b hb, Feta_eq m a ha]
  exact intervalIntegral.integral_interval_sub_left (chiDensity_ii m 0 b le_rfl hb)
    (chiDensity_ii m 0 a le_rfl ha)

lemma Feta_mono (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : Feta m a ≤ Feta m b := by
  have := Feta_sub m a b ha (ha.trans hab)
  have h2 : 0 ≤ ∫ x in a..b, chiDensity m x :=
    intervalIntegral.integral_nonneg hab fun x _ => chiDensity_nonneg m x
  linarith

lemma Feta_approx (m : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, |a - ρ| < δ → |b - ρ| < δ →
      |Feta m b - Feta m a - chiDensity m ρ * (b - a)| ≤ ε * |b - a| := by
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.continuousAt_iff.1 (chiDensity_contAt m ρ hρ) ε hε
  refine ⟨min δ0 ρ, lt_min hδ0 hρ, fun a b ha hb => ?_⟩
  have ha0 : 0 ≤ a := by
    have := (abs_lt.1 ha).1; have := min_le_right δ0 ρ; linarith
  have hb0 : 0 ≤ b := by
    have := (abs_lt.1 hb).1; have := min_le_right δ0 ρ; linarith
  rw [Feta_sub m a b ha0 hb0]
  have hii := chiDensity_ii m a b ha0 hb0
  have heq : (∫ x in a..b, chiDensity m x) - chiDensity m ρ * (b - a) =
      ∫ x in a..b, (chiDensity m x - chiDensity m ρ) := by
    rw [intervalIntegral.integral_sub hii intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
  rw [heq]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε)
    (f := fun x => chiDensity m x - chiDensity m ρ) (fun x hx => by
      have hx' : x ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hx
      have hxd : dist x ρ < δ0 := by
        rw [Real.dist_eq]
        rw [Set.mem_uIcc] at hx'
        have h1 := abs_lt.1 ha; have h2 := abs_lt.1 hb
        have := min_le_left δ0 ρ
        rw [abs_lt]
        rcases hx' with h | h <;> constructor <;> linarith [h.1, h.2]
      have := hδ hxd
      rw [Real.dist_eq] at this
      simpa [Real.norm_eq_abs] using this.le)
  simpa [Real.norm_eq_abs] using this

/-- `χ` is integrable on `ℝ`, so `μ_η` is a finite measure. -/
lemma chiLaw_univ_ne_top (m : ℕ) : chiLaw m Set.univ ≠ ⊤ := by
  have hint : IntegrableOn (fun r : ℝ => r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun x : ℝ => x ^ ((m - 1 : ℕ) : ℝ) * Real.exp (-(1 / 2) * x ^ 2))
        (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by
        have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)
    refine IntegrableOn.congr_fun h1 (fun x hx => ?_) measurableSet_Ioi
    rw [Real.rpow_natCast]
    congr 2; ring
  have hint2 : IntegrableOn (fun r : ℝ => chiConst m * r ^ (m - 1) * Real.exp (-r ^ 2 / 2))
      (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have : IntegrableOn (fun r : ℝ => chiConst m * (r ^ (m - 1) * Real.exp (-r ^ 2 / 2)))
        (Set.Ioi 0) := Integrable.const_mul hint (chiConst m)
    refine IntegrableOn.congr_fun this (fun x _ => by ring) measurableSet_Ioi
  have hchi : chiDensity m = (Set.Ici (0:ℝ)).indicator
      (fun r : ℝ => chiConst m * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) := by
    funext t
    simp only [chiDensity, Set.indicator, Set.mem_Ici]
  have hI : Integrable (chiDensity m) := by
    rw [hchi, integrable_indicator_iff measurableSet_Ici]; exact hint2
  rw [chiLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hI.lintegral_lt_top).ne

/-! ### Structure of the radial feasible set -/

section Struct

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}

/-- The feasible radii `{r ≥ 0 | g(u, r w) ≤ 0}` form an interval `[0, R]` with `R > 0`
when `g(u, ·)` is convex and continuous, `g(u, 0) < 0`, and the set is bounded. -/
lemma feas_struct (G : EuclideanSpace ℝ (Fin m) → ℝ) (hGc : Continuous G)
    (hGcv : ConvexOn ℝ Set.univ G) (hG0 : G 0 < 0) (w : EuclideanSpace ℝ (Fin m))
    (Rb : ℝ) (hRb : ∀ r, 0 ≤ r → G (r • w) ≤ 0 → r ≤ Rb) :
    0 < sSup {r : ℝ | 0 ≤ r ∧ G (r • w) ≤ 0} ∧
      {r : ℝ | 0 ≤ r ∧ G (r • w) ≤ 0} = Set.Icc 0 (sSup {r : ℝ | 0 ≤ r ∧ G (r • w) ≤ 0}) := by
  set S := {r : ℝ | 0 ≤ r ∧ G (r • w) ≤ 0} with hS
  have hbdd : BddAbove S := ⟨Rb, fun r hr => hRb r hr.1 hr.2⟩
  have h0 : (0:ℝ) ∈ S := ⟨le_rfl, by simpa using hG0.le⟩
  have hcl : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le (hGc.comp (continuous_id.smul continuous_const)) continuous_const)
  have hRS : sSup S ∈ S := hcl.csSup_mem ⟨0, h0⟩ hbdd
  have hdown : ∀ r ∈ S, ∀ r', 0 ≤ r' → r' ≤ r → r' ∈ S := by
    intro r hr r' h0' hr'
    refine ⟨h0', ?_⟩
    rcases eq_or_lt_of_le hr.1 with h | h
    · have : r' = 0 := le_antisymm (h ▸ hr') h0'
      rw [this, zero_smul]; exact hG0.le
    · have hcomb : r' • w = (r' / r) • (r • w) + (1 - r' / r) • (0 : EuclideanSpace ℝ (Fin m)) := by
        rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ h.ne']
      have ha : 0 ≤ r' / r := div_nonneg h0' h.le
      have hb : 0 ≤ 1 - r' / r := by rw [sub_nonneg, div_le_one h]; exact hr'
      have := hGcv.2 (Set.mem_univ (r • w)) (Set.mem_univ 0) ha hb (by ring)
      rw [← hcomb] at this
      simp only [smul_eq_mul] at this
      have h1 : r' / r * G (r • w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hr.2
      have h2 : (1 - r' / r) * G 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hG0.le
      linarith
  have hSeq : S = Set.Icc 0 (sSup S) := by
    ext r; constructor
    · intro hr; exact ⟨hr.1, le_csSup hbdd hr⟩
    · intro hr; exact hdown _ hRS r hr.1 hr.2
  refine ⟨?_, hSeq⟩
  -- positivity: small radii are feasible
  have hct : Continuous fun r : ℝ => G (r • w) := hGc.comp (continuous_id.smul continuous_const)
  have hev : ∀ᶠ r in 𝓝 (0:ℝ), G (r • w) < 0 := by
    have := hct.tendsto 0
    simp only [zero_smul] at this
    exact this.eventually (gt_mem_nhds hG0)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hmem : δ / 2 ∈ S := ⟨by positivity, (hδb (δ / 2) (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)).le⟩
  exact lt_of_lt_of_le (by positivity) (le_csSup hbdd hmem)

end Struct

end CSCThm24Aux


open MeasureTheory Filter Topology ProbabilityTheory
open ChanceStateCtrl.General

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CSCThm24Aux

/-- Abstract per-direction setting: `e = F_η ∘ ρ` near `ub` with `ρ` concave, continuous, positive. -/
structure RSetup {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (m : ℕ) (ρ e : U → ℝ)
    (ub : U) (r1 : ℝ) (K : NNReal) : Prop where
  hr1 : 0 < r1
  conc : ConcaveOn ℝ (Metric.ball ub r1) ρ
  cont : ContinuousOn ρ (Metric.ball ub r1)
  pos : ∀ u ∈ Metric.ball ub r1, 0 < ρ u
  he : ∀ u ∈ Metric.ball ub r1, e u = Feta m (ρ u)
  lip : LipschitzOnWith K e (Metric.ball ub r1)

namespace RSetup

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ} {ρ e : U → ℝ} {ub : U}
  {r1 : ℝ} {K : NNReal} (S : RSetup m ρ e ub r1 K)
include S

lemma ub_mem : ub ∈ Metric.ball ub r1 := Metric.mem_ball_self S.hr1

lemma contAt (u : U) (hu : u ∈ Metric.ball ub r1) : ContinuousAt ρ u :=
  S.cont.continuousAt (Metric.isOpen_ball.mem_nhds hu)

/-- The three-point concavity inequality `τ ρ(u - t k) + t ρ(u + τ k) ≤ (t + τ) ρ(u)`. -/
lemma conc3 (u k : U) (t τ : ℝ) (ht : 0 < t) (hτ : 0 < τ)
    (h1 : u - t • k ∈ Metric.ball ub r1) (h2 : u + τ • k ∈ Metric.ball ub r1) :
    τ * ρ (u - t • k) + t * ρ (u + τ • k) ≤ (t + τ) * ρ u := by
  set a := τ / (t + τ)
  set b := t / (t + τ)
  have htt : 0 < t + τ := by linarith
  have hab : a + b = 1 := by
    simp only [a, b]; rw [← add_div, add_comm τ t, div_self htt.ne']
  have hab2 : b * τ - a * t = 0 := by simp only [a, b]; field_simp; ring
  have hcomb : a • (u - t • k) + b • (u + τ • k) = u := by
    have : a • (u - t • k) + b • (u + τ • k) = (a + b) • u + (b * τ - a * t) • k := by module
    rw [this, hab, hab2, one_smul, zero_smul, add_zero]
  have := S.conc.2 h1 h2 (by positivity) (by positivity) hab
  rw [hcomb] at this
  simp only [smul_eq_mul] at this
  have h3 : (t + τ) * (a * ρ (u - t • k) + b * ρ (u + τ • k)) =
      τ * ρ (u - t • k) + t * ρ (u + τ • k) := by
    simp only [a, b]; field_simp
  have h4 : (t + τ) * (a * ρ (u - t • k) + b * ρ (u + τ • k)) ≤ (t + τ) * ρ u :=
    mul_le_mul_of_nonneg_left this htt.le
  rw [h3] at h4
  exact h4

/-- (P1) `e°(ub; -k) ≤ -χ(ρ(ub)) (ρ(ub + τ k) - ρ(ub)) / τ`. -/
lemma clarke_neg_le (k : U) (τ : ℝ) (hτ : 0 < τ) (hk : ub + τ • k ∈ Metric.ball ub r1) :
    clarkeDir e ub (-k) ≤ -(chiDensity m (ρ ub) * ((ρ (ub + τ • k) - ρ ub) / τ)) := by
  set F := 𝓝 ub ×ˢ 𝓝[>] (0 : ℝ)
  set c := chiDensity m (ρ ub)
  have hc : 0 ≤ c := chiDensity_nonneg m _
  set σ : U → ℝ := fun u => (ρ (u + τ • k) - ρ u) / τ
  set σb := σ ub
  have hσ : Tendsto σ (𝓝 ub) (𝓝 σb) := by
    have h1 : Tendsto (fun u => ρ (u + τ • k)) (𝓝 ub) (𝓝 (ρ (ub + τ • k))) :=
      (S.contAt _ hk).tendsto.comp ((continuous_id.add continuous_const).tendsto ub)
    exact (h1.sub (S.contAt ub S.ub_mem).tendsto).div_const τ
  have hshift : Tendsto (fun q : U × ℝ => q.1 + q.2 • (-k)) F (𝓝 ub) := by
    have := (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0 : ℝ))).add
      (((tendsto_snd (f := 𝓝 ub) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).smul_const (-k))
    simpa using this
  have hball : ∀ᶠ u in 𝓝 ub, u ∈ Metric.ball ub r1 := Metric.isOpen_ball.mem_nhds S.ub_mem
  have hball2 : ∀ᶠ u in 𝓝 ub, u + τ • k ∈ Metric.ball ub r1 := by
    have : Tendsto (fun u : U => u + τ • k) (𝓝 ub) (𝓝 (ub + τ • k)) :=
      (continuous_id.add continuous_const).tendsto ub
    exact this.eventually (Metric.isOpen_ball.mem_nhds hk)
  have e1 : ∀ᶠ q : U × ℝ in F, q.1 ∈ Metric.ball ub r1 :=
    (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually hball
  have e2 : ∀ᶠ q : U × ℝ in F, q.1 + τ • k ∈ Metric.ball ub r1 :=
    (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually hball2
  have e3 : ∀ᶠ q : U × ℝ in F, q.1 + q.2 • (-k) ∈ Metric.ball ub r1 := hshift.eventually hball
  have e4 : ∀ᶠ q : U × ℝ in F, 0 < q.2 :=
    (tendsto_snd (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually self_mem_nhdsWithin
  have e5 : ∀ᶠ q : U × ℝ in F, q.2 < τ :=
    ((tendsto_snd (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hτ)
  -- coboundedness
  have hlow : ∀ᶠ q : U × ℝ in F, -(K * ‖k‖) ≤ (e (q.1 + q.2 • (-k)) - e q.1) / q.2 := by
    filter_upwards [e1, e3, e4] with q h1 h3 h4
    have := S.lip.dist_le_mul _ h3 _ h1
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h4.le,
      norm_neg] at this
    rw [le_div_iff₀ h4]
    have h5 := (abs_le.1 this).1
    have h6 : -(↑K * ‖k‖) * q.2 = -(↑K * (q.2 * ‖k‖)) := by ring
    rw [h6]; exact h5
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε' := η / (2 * (|σb| + 2))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδF⟩ := Feta_approx m (ρ ub) (S.pos ub S.ub_mem) ε' hε'
  set δ1 := min 1 (η / (2 * (c + 1)))
  have hδ1 : 0 < δ1 := lt_min one_pos (by positivity)
  have e6 : ∀ᶠ q : U × ℝ in F, |σ q.1 - σb| < δ1 := by
    have : ∀ᶠ u in 𝓝 ub, |σ u - σb| < δ1 := by
      have := Metric.tendsto_nhds.1 hσ δ1 hδ1
      filter_upwards [this] with u hu; rwa [Real.dist_eq] at hu
    exact (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually this
  have e7 : ∀ᶠ q : U × ℝ in F, |ρ q.1 - ρ ub| < δ / 2 := by
    have : ∀ᶠ u in 𝓝 ub, |ρ u - ρ ub| < δ / 2 := by
      have := Metric.tendsto_nhds.1 (S.contAt ub S.ub_mem).tendsto (δ / 2) (by positivity)
      filter_upwards [this] with u hu; rwa [Real.dist_eq] at hu
    exact (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually this
  have e8 : ∀ᶠ q : U × ℝ in F, q.2 * (|σb| + 1) < δ / 2 := by
    have : Tendsto (fun q : U × ℝ => q.2 * (|σb| + 1)) F (𝓝 (0 * (|σb| + 1))) :=
      ((tendsto_snd (f := 𝓝 ub) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hup : ∀ᶠ q : U × ℝ in F, (e (q.1 + q.2 • (-k)) - e q.1) / q.2 ≤ -(c * σb) + η := by
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with q h1 h2 h3 h4 h5 h6 h7 h8
    set t := q.2
    set u := q.1
    have h3' : u - t • k ∈ Metric.ball ub r1 := by rwa [smul_neg, ← sub_eq_add_neg] at h3
    have hconc0 := S.conc3 u k t τ h4 hτ h3' h2
    have hconc : ρ (u - t • k) ≤ ρ u - t * σ u := by
      rw [show ρ u - t * σ u = ((t + τ) * ρ u - t * ρ (u + τ • k)) / τ by
        simp only [σ]; field_simp; ring]
      rw [le_div_iff₀ hτ]; linarith
    set b := ρ u - t * σ u
    have hσu : |σ u| ≤ |σb| + 1 := by
      have := abs_sub_abs_le_abs_sub (σ u) σb
      have := min_le_left 1 (η / (2 * (c + 1)))
      linarith
    have hb : |b - ρ ub| < δ := by
      have : |t * σ u| < δ / 2 := by
        rw [abs_mul, abs_of_pos h4]
        calc t * |σ u| ≤ t * (|σb| + 1) := mul_le_mul_of_nonneg_left hσu h4.le
          _ < δ / 2 := h8
      have := abs_sub (ρ u - ρ ub) (t * σ u)
      calc |b - ρ ub| = |(ρ u - ρ ub) - t * σ u| := by simp only [b]; ring_nf
        _ ≤ |ρ u - ρ ub| + |t * σ u| := abs_sub _ _
        _ < δ := by linarith
    have hmono := Feta_mono m (ρ (u - t • k)) b (S.pos _ h3').le hconc
    have happ := (abs_le.1 (hδF (ρ u) b (by linarith) hb)).2
    have hbu : b - ρ u = -(t * σ u) := by simp only [b]; ring
    rw [hbu, abs_neg, abs_mul, abs_of_pos h4] at happ
    have heq1 : e (u + t • -k) = Feta m (ρ (u - t • k)) := by
      rw [S.he _ h3, smul_neg, ← sub_eq_add_neg]
    rw [heq1, S.he u h1, div_le_iff₀ h4]
    have hδ1' : δ1 ≤ η / (2 * (c + 1)) := min_le_right _ _
    have k1 : c * (σb - σ u) ≤ c * δ1 := mul_le_mul_of_nonneg_left
      (by linarith [(abs_lt.1 h6).1]) hc
    have k2 : c * δ1 ≤ η / 2 := by
      calc c * δ1 ≤ (c + 1) * (η / (2 * (c + 1))) :=
            mul_le_mul (by linarith) hδ1' hδ1.le (by linarith)
        _ = η / 2 := by field_simp
    have k3 : ε' * |σ u| ≤ η / 2 := by
      calc ε' * |σ u| ≤ ε' * (|σb| + 2) := mul_le_mul_of_nonneg_left (by linarith) hε'.le
        _ = η / 2 := by simp only [ε']; field_simp
    have k4 : -(c * (t * σ u)) + ε' * (t * |σ u|) ≤ t * (-(c * σb) + η) := by
      have : t * (c * (σb - σ u)) ≤ t * (η / 2) := mul_le_mul_of_nonneg_left (k1.trans k2) h4.le
      have : t * (ε' * |σ u|) ≤ t * (η / 2) := mul_le_mul_of_nonneg_left k3 h4.le
      nlinarith
    nlinarith
  unfold clarkeDir
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hlow) hup

/-- (PV) Lower-regularity estimate: for `y ∈ ∂^C e(ub)`, the forward difference quotients of `e`
in direction `k` are eventually at most `y k + ε`. -/
lemma pv (y : StrongDual ℝ U) (hy : y ∈ clarkeSubdiff e ub) (k : U) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (e (ub + t • k) - e ub) / t ≤ y k + ε := by
  set c := chiDensity m (ρ ub)
  have hc : 0 ≤ c := chiDensity_nonneg m _
  set τ1 := r1 / (2 * (‖k‖ + 1))
  have hτ1 : 0 < τ1 := div_pos S.hr1 (by positivity)
  have hτk : τ1 * ‖k‖ < r1 := by
    simp only [τ1]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg k, S.hr1]
  have hmem : ∀ t : ℝ, |t| ≤ τ1 → ub + t • k ∈ Metric.ball ub r1 := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖k‖ ≤ τ1 * ‖k‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ < r1 := hτk
  have hp : ub + τ1 • k ∈ Metric.ball ub r1 := hmem τ1 (by rw [abs_of_pos hτ1])
  have hm : ub - τ1 • k ∈ Metric.ball ub r1 := by
    have := hmem (-τ1) (by rw [abs_neg, abs_of_pos hτ1])
    rwa [neg_smul, ← sub_eq_add_neg] at this
  set ρb := ρ ub
  set sl := (ρ (ub + τ1 • k) - ρb) / τ1
  set su := (ρb - ρ (ub - τ1 • k)) / τ1
  set C := |sl| + |su| + 1
  have hC : 0 < C := by positivity
  -- slope bounds
  have hslope : ∀ t : ℝ, 0 < t → t ≤ τ1 →
      sl ≤ (ρ (ub + t • k) - ρb) / t ∧ (ρ (ub + t • k) - ρb) / t ≤ su := by
    intro t ht htτ
    have hmt : ub + t • k ∈ Metric.ball ub r1 := hmem t (by rw [abs_of_pos ht]; exact htτ)
    constructor
    · rcases eq_or_lt_of_le htτ with htt | htlt
      · have : (ρ (ub + t • k) - ρb) / t = sl := by simp only [sl, htt]
        exact this.ge
      have h0 := S.conc3 (ub + t • k) k t (τ1 - t) ht (by linarith)
        (by rw [add_sub_cancel_right]; exact S.ub_mem) (by
          have : ub + t • k + (τ1 - t) • k = ub + τ1 • k := by module
          rw [this]; exact hp)
      rw [add_sub_cancel_right] at h0
      have h2 : ub + t • k + (τ1 - t) • k = ub + τ1 • k := by module
      rw [h2] at h0
      rw [div_le_div_iff₀ hτ1 ht]
      nlinarith
    · have h0 := S.conc3 ub k τ1 t hτ1 ht hm hmt
      rw [div_le_div_iff₀ ht hτ1]
      nlinarith
  -- `y k ≥ χ̄ σ_t`
  have hyk : ∀ t : ℝ, 0 < t → t ≤ τ1 → c * ((ρ (ub + t • k) - ρb) / t) ≤ y k := by
    intro t ht htτ
    have h1 := hy (-k)
    have h2 := S.clarke_neg_le k t ht (hmem t (by rw [abs_of_pos ht]; exact htτ))
    rw [map_neg] at h1
    linarith
  set ε' := ε / C
  have hε' : 0 < ε' := div_pos hε hC
  obtain ⟨δ, hδ, hδF⟩ := Feta_approx m ρb (S.pos ub S.ub_mem) ε' hε'
  have hρt : ∀ᶠ t in 𝓝[>] (0:ℝ), |ρ (ub + t • k) - ρb| < δ := by
    have h1 : Tendsto (fun t : ℝ => ub + t • k) (𝓝 0) (𝓝 ub) :=
      (show Continuous fun t : ℝ => ub + t • k by fun_prop).tendsto' 0 ub (by simp)
    have h2 := (S.contAt ub S.ub_mem).tendsto.comp h1
    have := Metric.tendsto_nhds.1 h2 δ hδ
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun t ht => by
      simpa [Real.dist_eq] using ht
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < τ1 :=
    (Filter.Tendsto.eventually (tendsto_id.mono_left nhdsWithin_le_nhds) (gt_mem_nhds hτ1))
  filter_upwards [hρt, hsmall, self_mem_nhdsWithin] with t h1 h2 h3
  have ht : (0:ℝ) < t := h3
  have hmt : ub + t • k ∈ Metric.ball ub r1 := hmem t (by rw [abs_of_pos ht]; exact h2.le)
  rw [S.he _ hmt, S.he _ S.ub_mem]
  have happ := (abs_le.1 (hδF ρb (ρ (ub + t • k)) (by simpa using hδ) h1)).2
  obtain ⟨hsl, hsu⟩ := hslope t ht h2.le
  have hyk' := hyk t ht h2.le
  set σt := (ρ (ub + t • k) - ρb) / t
  have hdiff : ρ (ub + t • k) - ρb = t * σt := by simp only [σt]; field_simp
  rw [hdiff, abs_mul, abs_of_pos ht] at happ
  have hσC : |σt| ≤ C := by
    have : |σt| ≤ |sl| + |su| := by
      rw [abs_le]; constructor
      · have := neg_abs_le sl; have := abs_nonneg su; linarith
      · have := le_abs_self su; have := abs_nonneg sl; linarith
    linarith
  have hεC : ε' * |σt| ≤ ε := by
    calc ε' * |σt| ≤ ε' * C := mul_le_mul_of_nonneg_left hσC hε'.le
      _ = ε := by simp only [ε']; field_simp
  rw [div_le_iff₀ ht]
  have : t * (c * σt) ≤ t * y k := mul_le_mul_of_nonneg_left hyk' ht.le
  have : t * (ε' * |σt|) ≤ t * ε := mul_le_mul_of_nonneg_left hεC ht.le
  nlinarith

end RSetup

end CSCThm24Aux


open MeasureTheory Filter Topology ProbabilityTheory
open scoped MatrixOrder Pointwise
open ChanceStateCtrl.General

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CSCThm24Aux

lemma sqrtCov_inj {m : ℕ} (Sigma : Matrix (Fin m) (Fin m) ℝ) (hS : Sigma.PosDef)
    (x : EuclideanSpace ℝ (Fin m)) (hx : sqrtCov Sigma x = 0) : x = 0 := by
  have h0 : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ Sigma := hS.posSemidef.nonneg
  have hmul : CFC.sqrt Sigma * CFC.sqrt Sigma = Sigma := CFC.sqrt_mul_sqrt_self Sigma h0
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma x = 0 := by
    rw [← hmul, map_mul]
    change sqrtCov Sigma (sqrtCov Sigma x) = 0
    rw [hx, map_zero]
  by_contra hne
  have hne' : WithLp.ofLp x ≠ 0 := by
    intro h; apply hne; exact (WithLp.ofLp_eq_zero 2).mp h
  have := hS.dotProduct_mulVec_pos hne'
  have h3 : Sigma.mulVec (WithLp.ofLp x) = 0 := by
    rw [← Matrix.ofLp_toEuclideanCLM, h2]; rfl
  rw [h3] at this; simp at this

section Radius

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}

/-- Continuity of the radius on an open set where the feasible radii form `[0, ρ(u)]`. -/
lemma rho_contOn (G : U → ℝ → ℝ) (hG : Continuous (Function.uncurry G))
    (hGcv : ∀ u, ∀ r ρ0 : ℝ, 0 < ρ0 → 0 ≤ r → r ≤ ρ0 →
      G u r ≤ (r / ρ0) * G u ρ0 + (1 - r / ρ0) * G u 0)
    (B : Set U) (hB : IsOpen B) (ρ : U → ℝ) (hpos : ∀ u ∈ B, 0 < ρ u)
    (hG0 : ∀ u ∈ B, G u 0 < 0)
    (hS : ∀ u ∈ B, {r : ℝ | 0 ≤ r ∧ G u r ≤ 0} = Set.Icc 0 (ρ u)) :
    ContinuousOn ρ B := by
  intro u0 hu0
  have hcu : ∀ r, Tendsto (fun u => G u r) (𝓝 u0) (𝓝 (G u0 r)) := fun r =>
    (hG.comp (Continuous.prodMk continuous_id continuous_const)).tendsto u0
  refine (Metric.tendsto_nhds.2 fun ε hε => ?_).mono_left nhdsWithin_le_nhds
  have hBev : ∀ᶠ u in 𝓝 u0, u ∈ B := hB.mem_nhds hu0
  have hup : ∀ᶠ u in 𝓝 u0, ρ u < ρ u0 + ε := by
    set r := ρ u0 + ε / 2 with hr
    have hpos0 := hpos u0 hu0
    have hGr : 0 < G u0 r := by
      by_contra hc; push Not at hc
      have : r ∈ {r : ℝ | 0 ≤ r ∧ G u0 r ≤ 0} := ⟨by rw [hr]; positivity, hc⟩
      rw [hS u0 hu0] at this
      have := this.2; rw [hr] at this; linarith
    filter_upwards [(hcu r).eventually (lt_mem_nhds hGr), hBev] with u h1 h2
    by_contra hc; push Not at hc
    have : r ∈ Set.Icc 0 (ρ u) := ⟨by rw [hr]; positivity, by rw [hr]; linarith⟩
    rw [← hS u h2] at this
    linarith [this.2]
  have hlow : ∀ᶠ u in 𝓝 u0, ρ u0 - ε < ρ u := by
    by_cases hcase : ρ u0 - ε / 2 ≤ 0
    · filter_upwards [hBev] with u hu
      have := hpos u hu; linarith
    · push Not at hcase
      set r := ρ u0 - ε / 2 with hr
      have hpos0 := hpos u0 hu0
      have hGr : G u0 r < 0 := by
        have h1 := hGcv u0 r (ρ u0) hpos0 hcase.le (by rw [hr]; linarith)
        have h2 : ρ u0 ∈ {r : ℝ | 0 ≤ r ∧ G u0 r ≤ 0} := by
          rw [hS u0 hu0]; exact ⟨hpos0.le, le_rfl⟩
        have h3 : 0 < 1 - r / ρ u0 := by
          rw [sub_pos, div_lt_one hpos0, hr]; linarith
        have h4 := hG0 u0 hu0
        have h5 : r / ρ u0 * G u0 (ρ u0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hcase.le hpos0.le) h2.2
        have h6 : (1 - r / ρ u0) * G u0 0 < 0 := mul_neg_of_pos_of_neg h3 h4
        linarith
      filter_upwards [(hcu r).eventually (gt_mem_nhds hGr), hBev] with u h1 h2
      have : r ∈ {r : ℝ | 0 ≤ r ∧ G u r ≤ 0} := ⟨hcase.le, h1.le⟩
      rw [hS u h2] at this
      rw [hr] at this; linarith [this.2]
  filter_upwards [hup, hlow] with u h1 h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Radius

theorem main {Ω U : Type*} [MeasurableSpace Ω] [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin m)) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (g : U → EuclideanSpace ℝ (Fin m) → ℝ) (hA : Assumption21 P ξ Sigma g)
    (hg_jc : ConvexOn ℝ Set.univ (Function.uncurry g))
    (ub : U) (h10 : g ub 0 < 0) (hM : Bornology.IsBounded {z | g ub z ≤ 0}) :
    clarkeSubdiff (probFn P ξ g) ub =
      aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) ub) := by
  classical
  apply Set.Subset.antisymm (theorem_2_2_subdiff P ξ Sigma g hA ub h10 (Or.inr hM)).1
  haveI := hA.isProb
  have hm := hA.dim_pos
  have hσ0 : (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere Set.univ ≠ 0 := by
    intro h
    have := (Measure.toSphere_eq_zero_iff_finrank
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))).1 (Measure.measure_univ_eq_zero.1 h)
    rw [finrank_euclideanSpace_fin] at this
    exact hm.ne' this
  haveI : IsProbabilityMeasure (sphereLaw m) := ⟨by
    rw [sphereLaw, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hσ0 (measure_ne_top _ _)]⟩
  have hgc : Continuous (Function.uncurry g) := hA.locLip.continuous
  have hgu : ∀ u, Continuous (g u) := fun u =>
    hgc.comp (Continuous.prodMk continuous_const continuous_id)
  have hmeasE : ∀ u, Measurable fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      chiLaw m {r : ℝ | 0 ≤ r ∧ g u (r • sqrtCov Sigma (v : EuclideanSpace ℝ (Fin m))) ≤ 0} := by
    intro u
    set S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × ℝ) :=
      {q | 0 ≤ q.2 ∧ g u (q.2 • sqrtCov Sigma (q.1 : EuclideanSpace ℝ (Fin m))) ≤ 0} with hSdef
    have hS : MeasurableSet S := by
      apply IsClosed.measurableSet
      apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
      exact isClosed_le ((hgu u).comp (continuous_snd.smul
        ((sqrtCov Sigma).continuous.comp (continuous_subtype_val.comp continuous_fst))))
        continuous_const
    haveI : SFinite (chiLaw m) := by unfold chiLaw; infer_instance
    exact measurable_measure_prodMk_left (ν := chiLaw m) (s := S) hS
  have hmeas : ∀ u, Measurable (fun v => radialProb Sigma g u v) := fun u =>
    (hmeasE u).ennreal_toReal
  have hfin := chiLaw_univ_ne_top m
  have hint : ∀ u, Integrable (fun v => radialProb Sigma g u v) (sphereLaw m) := fun u =>
    Integrable.mono' (integrable_const (chiLaw m Set.univ).toReal) (hmeas u).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        show ‖(chiLaw m _).toReal‖ ≤ _
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hfin (measure_mono (Set.subset_univ _)))
  obtain ⟨⟨K, t, ht, hK⟩, hφlip⟩ := theorem_2_2_lipschitz P ξ Sigma g hA ub h10 (Or.inr hM)
  obtain ⟨r0, hr0, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hL : ∀ v, LipschitzOnWith K (fun u => radialProb Sigma g u v) (Metric.ball ub r0) :=
    fun v => (hK v).mono hball
  have hphi : probFn P ξ g = fun u => ∫ v, radialProb Sigma g u v ∂(sphereLaw m) :=
    funext (eq_14_spherical_radial P ξ Sigma g hA)
  -- a uniform neighbourhood on which the feasible sets are bounded
  obtain ⟨Rm, hRm⟩ := hM.exists_norm_le
  set Rp := max Rm 0 + 1 with hRp
  have hRp0 : 0 < Rp := by positivity
  have hsph : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) Rp, 0 < g ub z := by
    intro z hz
    by_contra hc; push Not at hc
    have h1 := hRm z hc
    rw [mem_sphere_zero_iff_norm] at hz
    have := le_max_left Rm 0
    linarith
  have htube : ∀ᶠ u in 𝓝 ub, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) Rp, 0 < g u z := by
    refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) Rp).eventually_forall_of_forall_eventually fun z hz => ?_
    exact (hgc.tendsto (ub, z)).eventually (lt_mem_nhds (hsph z hz))
  have h0ev : ∀ᶠ u in 𝓝 ub, g u 0 < 0 :=
    ((hgc.comp (Continuous.prodMk continuous_id continuous_const)).tendsto ub).eventually
      (gt_mem_nhds h10)
  obtain ⟨r1', hr1', hr1b⟩ := Metric.eventually_nhds_iff_ball.1 (htube.and h0ev)
  set r1 := min r1' r0
  have hr1 : 0 < r1 := lt_min hr1' hr0
  have hr1sub : Metric.ball ub r1 ⊆ Metric.ball ub r0 := Metric.ball_subset_ball (min_le_right _ _)
  have hgood : ∀ u ∈ Metric.ball ub r1, g u 0 < 0 ∧ ∀ z, g u z ≤ 0 → ‖z‖ < Rp := by
    intro u hu
    have hu' : u ∈ Metric.ball ub r1' := Metric.ball_subset_ball (min_le_left _ _) hu
    obtain ⟨hsp, hg0⟩ := hr1b u hu'
    refine ⟨hg0, fun z hz => ?_⟩
    by_contra hc; push Not at hc
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hRp0 hc
    set lam := Rp / ‖z‖
    have hlam0 : 0 < lam := div_pos hRp0 hzpos
    have hlam1 : lam ≤ 1 := by rw [div_le_one hzpos]; exact hc
    have hmem : lam • z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) Rp := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hlam0.le, div_mul_cancel₀ _
        hzpos.ne']
    have h1 := hsp _ hmem
    have h2 := (hA.convex_snd u).2 (Set.mem_univ z) (Set.mem_univ (0 : EuclideanSpace ℝ (Fin m))) hlam0.le
      (by linarith : 0 ≤ 1 - lam) (by ring)
    simp only [smul_zero, add_zero, smul_eq_mul] at h2
    nlinarith
  -- per-direction setups
  have hsetup : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ∃ ρ : U → ℝ,
      RSetup m ρ (fun u => radialProb Sigma g u v) ub r1 K := by
    intro v
    set w := sqrtCov Sigma (v : EuclideanSpace ℝ (Fin m)) with hw
    have hw0 : w ≠ 0 := by
      intro h
      have := sqrtCov_inj Sigma hA.posDef (v : EuclideanSpace ℝ (Fin m)) h
      have hv := v.2
      rw [this, mem_sphere_zero_iff_norm, norm_zero] at hv
      exact zero_ne_one hv
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set ρ : U → ℝ := fun u => sSup {r : ℝ | 0 ≤ r ∧ g u (r • w) ≤ 0} with hρ
    have hst : ∀ u ∈ Metric.ball ub r1, 0 < ρ u ∧
        {r : ℝ | 0 ≤ r ∧ g u (r • w) ≤ 0} = Set.Icc 0 (ρ u) := by
      intro u hu
      obtain ⟨hg0, hbd⟩ := hgood u hu
      exact feas_struct (g u) (hgu u) (hA.convex_snd u) hg0 w (Rp / ‖w‖) (fun r hr hgr => by
        have := hbd _ hgr
        rw [norm_smul, Real.norm_of_nonneg hr] at this
        rw [le_div_iff₀ hwpos]; exact this.le)
    refine ⟨ρ, ⟨hr1, ?_, ?_, fun u hu => (hst u hu).1, ?_, (hL v).mono hr1sub⟩⟩
    · -- concavity
      refine ⟨convex_ball ub r1, fun u1 hu1 u2 hu2 a b ha hb hab => ?_⟩
      have hm1 : ρ u1 ∈ {r : ℝ | 0 ≤ r ∧ g u1 (r • w) ≤ 0} := by
        rw [(hst u1 hu1).2]; exact ⟨(hst u1 hu1).1.le, le_rfl⟩
      have hm2 : ρ u2 ∈ {r : ℝ | 0 ≤ r ∧ g u2 (r • w) ≤ 0} := by
        rw [(hst u2 hu2).2]; exact ⟨(hst u2 hu2).1.le, le_rfl⟩
      have hmix := (convex_ball ub r1) hu1 hu2 ha hb hab
      have hc := hg_jc.2 (Set.mem_univ (u1, ρ u1 • w)) (Set.mem_univ (u2, ρ u2 • w)) ha hb hab
      simp only [Function.uncurry, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
      have hcomb : a • ρ u1 • w + b • ρ u2 • w = (a * ρ u1 + b * ρ u2) • w := by
        rw [smul_smul, smul_smul, add_smul]
      rw [hcomb] at hc
      have hfe : a * ρ u1 + b * ρ u2 ∈ {r : ℝ | 0 ≤ r ∧ g (a • u1 + b • u2) (r • w) ≤ 0} := by
        refine ⟨by have := hm1.1; have := hm2.1; positivity, ?_⟩
        have h1 : a * g u1 (ρ u1 • w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hm1.2
        have h2 : b * g u2 (ρ u2 • w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hm2.2
        linarith
      rw [(hst _ hmix).2] at hfe
      simp only [smul_eq_mul]
      exact hfe.2
    · -- continuity
      refine rho_contOn (fun u r => g u (r • w)) ?_ ?_ (Metric.ball ub r1) Metric.isOpen_ball ρ
        (fun u hu => (hst u hu).1) (fun u hu => by simpa using (hgood u hu).1)
        (fun u hu => (hst u hu).2)
      · exact hgc.comp (Continuous.prodMk continuous_fst (continuous_snd.smul continuous_const))
      · intro u r ρ0 hρ0 hr hrρ
        have hcomb : r • w = (r / ρ0) • (ρ0 • w) + (1 - r / ρ0) • (0 : EuclideanSpace ℝ (Fin m)) := by
          rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hρ0.ne']
        have ha : 0 ≤ r / ρ0 := div_nonneg hr hρ0.le
        have hb : 0 ≤ 1 - r / ρ0 := by rw [sub_nonneg, div_le_one hρ0]; exact hrρ
        have := (hA.convex_snd u).2 (Set.mem_univ (ρ0 • w)) (Set.mem_univ 0) ha hb (by ring)
        rw [← hcomb] at this
        simpa [smul_eq_mul, zero_smul] using this
    · intro u hu
      show radialProb Sigma g u v = Feta m (ρ u)
      simp only [radialProb, Feta]
      rw [← hw, (hst u hu).2]
  -- the inclusion `⊇`
  rintro x ⟨s, hs, hsint, hx⟩
  intro h
  rw [hphi]
  set φf : U → ℝ := fun u => ∫ v, radialProb Sigma g u v ∂(sphereLaw m)
  show x h ≤ clarkeDir φf ub h
  obtain ⟨Kφ, tφ, htφ, hKφ⟩ := hφlip
  rw [hphi] at hKφ
  -- bounded quotients
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝 ub ×ˢ 𝓝[>] (0 : ℝ))
      (fun q : U × ℝ => (φf (q.1 + q.2 • h) - φf q.1) / q.2) := by
    refine isBoundedUnder_of_eventually_le (a := Kφ * ‖h‖) ?_
    have hsh : Tendsto (fun q : U × ℝ => q.1 + q.2 • h) (𝓝 ub ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ub) := by
      have := (tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0 : ℝ))).add
        (((tendsto_snd (f := 𝓝 ub) (g := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).smul_const h)
      simpa using this
    filter_upwards [(tendsto_fst (f := 𝓝 ub) (g := 𝓝[>] (0 : ℝ))).eventually htφ,
      hsh.eventually htφ,
      (tendsto_snd (f := 𝓝 ub) (g := 𝓝[>] (0:ℝ))).eventually self_mem_nhdsWithin] with q h1 h2 h3
    have h3' : (0:ℝ) < q.2 := h3
    have := hKφ.dist_le_mul _ h2 _ h1
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h3'.le] at this
    rw [div_le_iff₀ h3']
    have := (abs_le.1 this).2
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- the sequence `t_n → 0+`
  set t0 := r0 / (2 * (‖h‖ + 1))
  have ht0 : 0 < t0 := div_pos hr0 (by positivity)
  set tn : ℕ → ℝ := fun n => t0 * (1 / ((n : ℝ) + 1))
  have htn_pos : ∀ n, 0 < tn n := fun n => mul_pos ht0 (by positivity)
  have htn_le : ∀ n, tn n ≤ t0 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    calc tn n ≤ t0 * 1 := mul_le_mul_of_nonneg_left this ht0.le
      _ = t0 := mul_one _
  have htn : Tendsto tn atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall htn_pos⟩
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t0
    rwa [mul_zero] at this
  have hmemn : ∀ n, ub - tn n • h ∈ Metric.ball ub r0 := by
    intro n
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (htn_pos n).le]
    calc tn n * ‖h‖ ≤ t0 * (‖h‖ + 1) :=
          mul_le_mul (htn_le n) (by linarith) (norm_nonneg _) ht0.le
      _ = r0 / 2 := by simp only [t0]; field_simp
      _ < r0 := by linarith
  set q : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ := fun n v =>
    (radialProb Sigma g ub v - radialProb Sigma g (ub - tn n • h) v) / tn n
  set b : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ := fun v => s v h - ε / 2
  have hqbd : ∀ n v, |q n v| ≤ K * ‖h‖ := by
    intro n v
    have := (hL v).dist_le_mul _ (Metric.mem_ball_self hr0) _ (hmemn n)
    rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel, norm_smul,
      Real.norm_of_nonneg (htn_pos n).le] at this
    simp only [q]
    rw [abs_div, abs_of_pos (htn_pos n), div_le_iff₀ (htn_pos n)]
    nlinarith
  have hqm : ∀ n, AEStronglyMeasurable (q n) (sphereLaw m) := fun n =>
    (((hmeas ub).sub (hmeas _)).div_const _).aestronglyMeasurable
  have hbint : Integrable b (sphereLaw m) := (hsint h).sub (integrable_const _)
  set G : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ := fun n v => min (q n v) (b v)
  have hGm : ∀ n, AEStronglyMeasurable (G n) (sphereLaw m) := fun n =>
    (hqm n).inf hbint.aestronglyMeasurable
  have hGbd : ∀ n v, ‖G n v‖ ≤ K * ‖h‖ + |b v| := by
    intro n v
    rw [Real.norm_eq_abs]
    have h1 := hqbd n v
    simp only [G]
    rcases le_total (q n v) (b v) with hle | hle
    · rw [min_eq_left hle]; linarith [abs_nonneg (b v)]
    · rw [min_eq_right hle]
      have : (0:ℝ) ≤ K * ‖h‖ := by positivity
      linarith
  have hboundint : Integrable (fun v => K * ‖h‖ + |b v|) (sphereLaw m) :=
    (integrable_const _).add hbint.abs
  have hGint : ∀ n, Integrable (G n) (sphereLaw m) := fun n =>
    Integrable.mono' hboundint (hGm n) (Eventually.of_forall (hGbd n))
  have hqint : ∀ n, Integrable (q n) (sphereLaw m) := fun n =>
    ((hint ub).sub (hint _)).div_const _
  -- pointwise convergence `G n → b`
  have hlim : ∀ᵐ v ∂(sphereLaw m), Tendsto (fun n => G n v) atTop (𝓝 (b v)) := by
    filter_upwards [hs] with v hv
    obtain ⟨ρ, S⟩ := hsetup v
    have hpv := S.pv (s v) hv (-h) (ε / 2) (half_pos hε)
    have hev : ∀ᶠ n in atTop, G n v = b v := by
      filter_upwards [htn.eventually hpv] with n hn
      simp only [G, b, q]
      apply min_eq_right
      rw [map_neg] at hn
      have hn' : (radialProb Sigma g (ub + tn n • -h) v - radialProb Sigma g ub v) / tn n ≤
          -(s v h) + ε / 2 := hn
      rw [smul_neg, ← sub_eq_add_neg] at hn'
      have : (radialProb Sigma g ub v - radialProb Sigma g (ub - tn n • h) v) / tn n =
          -((radialProb Sigma g (ub - tn n • h) v - radialProb Sigma g ub v) / tn n) := by ring
      rw [this]; linarith
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hdct : Tendsto (fun n => ∫ v, G n v ∂(sphereLaw m)) atTop (𝓝 (∫ v, b v ∂(sphereLaw m))) :=
    tendsto_integral_of_dominated_convergence _ hGm hboundint
      (fun n => Eventually.of_forall (hGbd n)) hlim
  have hbval : ∫ v, b v ∂(sphereLaw m) = x h - ε / 2 := by
    simp only [b]
    rw [integral_sub (hsint h) (integrable_const _), ← hx h, integral_const]
    simp
  rw [hbval] at hdct
  have hev2 : ∀ᶠ n in atTop, x h - ε ≤ (φf ub - φf (ub - tn n • h)) / tn n := by
    filter_upwards [hdct.eventually (lt_mem_nhds (by linarith : x h - ε < x h - ε / 2))]
      with n hn
    have h1 : (φf ub - φf (ub - tn n • h)) / tn n = ∫ v, q n v ∂(sphereLaw m) := by
      simp only [φf, q]
      rw [integral_div, integral_sub (hint ub) (hint _)]
    have h2 : ∫ v, G n v ∂(sphereLaw m) ≤ ∫ v, q n v ∂(sphereLaw m) :=
      integral_mono (hGint n) (hqint n) fun v => min_le_left _ _
    rw [h1]; linarith
  have hpath : Tendsto (fun n => (ub - tn n • h, tn n)) atTop (𝓝 ub ×ˢ 𝓝[>] (0 : ℝ)) := by
    refine Tendsto.prodMk ?_ htn
    have : Tendsto (fun n => ub - tn n • h) atTop (𝓝 (ub - (0:ℝ) • h)) :=
      tendsto_const_nhds.sub ((htn.mono_right nhdsWithin_le_nhds).smul_const h)
    simpa using this
  have hfreq : ∃ᶠ p in 𝓝 ub ×ˢ 𝓝[>] (0 : ℝ),
      x h - ε ≤ (φf (p.1 + p.2 • h) - φf p.1) / p.2 := by
    refine hpath.frequently (hev2.frequently.mono fun n hn => ?_)
    simp only [sub_add_cancel]; exact hn
  have := le_limsup_of_frequently_le hfreq hbdd
  unfold clarkeDir
  linarith

end CSCThm24Aux


open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder Pointwise
open ChanceStateCtrl.General

theorem solution {Ω U : Type*} [MeasurableSpace Ω] [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
    (P : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin m)) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (g : U → EuclideanSpace ℝ (Fin m) → ℝ) (hA : Assumption21 P ξ Sigma g)
    (hg_jc : ConvexOn ℝ Set.univ (Function.uncurry g))
    (ub : U) (h10 : g ub 0 < 0) (hM : Bornology.IsBounded {z | g ub z ≤ 0}) :
    clarkeSubdiff (probFn P ξ g) ub =
      aumann (sphereLaw m) (fun v => clarkeSubdiff (fun u => radialProb Sigma g u v) ub) :=
  CSCThm24Aux.main P ξ Sigma g hA hg_jc ub h10 hM
