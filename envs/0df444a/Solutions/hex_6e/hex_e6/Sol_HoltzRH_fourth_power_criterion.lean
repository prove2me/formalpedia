-- Prove2me | solution 1 for HoltzRH.fourth_power_criterion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T13:09:38.071431+00:00
-- url     : https://prove2.me/submissions/0d170be8-4bab-4c47-9844-ed5a5af24330
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_bb.hex_cc.Def_HoltzRH
import Definitions.hex_37.hex_75.Def_GRHLeanT002
import Theorems.hex_1b.hex_7c.Thm_GRHLean_isPolar_primeError
import Theorems.hex_cd.hex_b5.Thm_HoltzRH_landau_lemma
import Mathlib
import Theorems.hex_c2.hex_37.Thm_HoltzRH_fourth_power_quadrature
import Theorems.hex_0e.hex_60.Thm_HoltzRH_choice_of_d
import Theorems.hex_2c.hex_a6.Thm_HoltzRH_admissible_primes_count
import Theorems.hex_7a.hex_32.Thm_riemannHypothesis_iff_zeros_in_strip_on_line

/-
Proof of Theorem 1.1 of O. Holtz, "The Riemann Hypothesis for humans" (arXiv:2612.03144):
the fourth-power hypothesis (H) implies RH.

The facts about twisted Dirichlet `L`-functions in section `T11a` are adapted from the
platform's GRHLean development (Apache-2.0), with the same options and `open`s.
-/

section T11a
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace HoltzRH.T11
open GRHLean

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real _root_.GRHLean.Calc

/-! Facts on the twisted and untwisted `L`-functions (from the platform's GRHLean proof). -/

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n :=
  show _ = _ * (chiK d).ringHomComp (algebraMap ..) n by  grind [quadTwist, MulChar.mul_apply,
  changeLevel_eq_cast_of_dvd', apply_eq_zero_iff, IsCoprime.mul_right]

lemma quadTwist_ne_one (hd : d ≠ 2) (h : N.Coprime d) : quadTwist χ d ≠ 1 :=
  (quadraticChar_exists_neg_one (ZMod.ringChar_zmod_n d ▸ hd)).elim fun a _ e ↦ (chineseRemainder
  h 1 a.val).rec fun n _ ↦ by obtain := quadTwist_apply χ d n, (quadTwist χ d).mul_apply 1 n
                              simp_all [legendreSym, ← ZMod.natCast_eq_natCast_iff, neg_eq_self]

variable [NeZero N] {s : ℂ}

lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]; grind [LFunction_ne_zero_of_one_le_re, LFunctionTrivChar₁_apply_one_ne_zero]

lemma tendsto_sub_mul_logDeriv_entireL : (analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧
  Tendsto (fun z ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s) (𝓝 (analyticOrderNatAt (entireL χ)
  s + 0)) := have ⟨g, a, b, e⟩ := (analyticAt_entireL ..).analyticOrderAt_ne_top.1 (entireL_ne_zero
    χ le_rfl congr($((analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 ·) 1))
  ⟨by simp [e.eq_of_nhds, b], .congr' (mem_inf_principal.2 (by
    filter_upwards [e.deriv, e, a.continuousAt.eventually_ne b, a.eventually_analyticAt]
    cases analyticOrderNatAt (entireL χ) s <;> simp +contextual (disch := fun_prop) [logDeriv,
      field]
    grind)) (.const_add _ (.trans_eq (tendsto_inf_left (.mul (.sub_const le_rfl s)
  (a.deriv.div a b).continuousAt)) (by simp)))⟩

lemma order_eq_zero_iff : analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0 :=
  (tendsto_sub_mul_logDeriv_entireL χ).1

end HoltzRH.T11

end T11a

section T11b
set_option maxHeartbeats 4000000

open Complex Filter Topology Set MeasureTheory Metric

namespace HoltzRH.T11

/-- The Mellin-type transform `F(z) = ∫₁^∞ A(t) t^{-z} dt`. -/
noncomputable def mT (A : ℝ → ℝ) (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-z)

/-- The set of real `σ` for which `A(t) t^{-σ}` is integrable on `(1, ∞)`. -/
def convSet (A : ℝ → ℝ) : Set ℝ := {σ : ℝ | IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)}

lemma convSet_mono {A : ℝ → ℝ} (hm : Measurable A) {σ σ' : ℝ} (h : σ ∈ convSet A) (hle : σ ≤ σ') :
    σ' ∈ convSet A := by
  show IntegrableOn (fun t : ℝ => A t * t ^ (-σ')) (Ioi 1)
  refine Integrable.mono h ?_ ?_
  · exact (hm.mul (by fun_prop)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) (-σ')),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) (-σ))]
    gcongr
    · exact ht1.le

/-- For real `σ`, the transform is the real integral. -/
lemma mT_ofReal (A : ℝ → ℝ) (σ : ℝ) :
    mT A σ = ((∫ t in Ioi (1 : ℝ), A t * t ^ (-σ) : ℝ) : ℂ) := by
  rw [mT, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := le_trans zero_le_one (le_of_lt ht)
  simp only [ofReal_mul]
  rw [ofReal_cpow ht0]; push_cast; rfl

lemma mT_re_nonneg {A : ℝ → ℝ} (hpos : ∀ t : ℝ, 1 < t → 0 ≤ A t) (σ : ℝ) : 0 ≤ (mT A σ).re := by
  rw [mT_ofReal, ofReal_re]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  exact mul_nonneg (hpos t ht) (Real.rpow_nonneg (by linarith [show (1:ℝ) < t from ht]) _)

/-- Identity theorem: a meromorphic function on a convex open set that vanishes near one point
vanishes in a punctured neighbourhood of every point. -/
lemma eventually_eq_of_meromorphicOn {D : ℂ → ℂ} {V : Set ℂ} (hD : MeromorphicOn D V)
    (hV : Convex ℝ V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (h0 : D =ᶠ[𝓝 z₀] 0) {z : ℂ} (hz : z ∈ V) :
    D =ᶠ[𝓝[≠] z] 0 := by
  have htop : meromorphicOrderAt D z₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds h0)
  by_contra hne
  have : meromorphicOrderAt D z ≠ ⊤ := fun h => hne (meromorphicOrderAt_eq_top_iff.1 h)
  exact (hD.meromorphicOrderAt_ne_top_of_isPreconnected hV.isPreconnected hz hz₀ this) htop

/-- The abstract form of the end of the proof of Theorem 1.1 (Landau's argument). -/
theorem landau_contradiction (A : ℝ → ℝ) (hm : Measurable A) (hpos : ∀ t : ℝ, 1 < t → 0 ≤ A t)
    (K : ℂ → ℂ) (b : ℝ) (hK : MeromorphicOn K {z : ℂ | b < z.re})
    (σ₀ : ℝ) (h4 : σ₀ ∈ convSet A) (σ₁ : ℝ) (hFK : ∀ z : ℂ, σ₁ < z.re → mT A z = K z)
    (ρ : ℂ) (hρb : b < ρ.re) (c : ℂ) (hc : c ≠ 0)
    (hres : Tendsto (fun z => (z - ρ) * K z) (𝓝[≠] ρ) (𝓝 c))
    (hreal : ∀ x : ℝ, ρ.re ≤ x → ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h x ∧
      K =ᶠ[𝓝[≠] (x : ℂ)] fun z => h z - R₀ / (z - x)) : False := by
  obtain ⟨L1, L2⟩ := HoltzRH.landau_lemma A hm hpos
  have hL1 : ∀ s : ℂ, (∃ σ ∈ convSet A, σ < s.re) → AnalyticAt ℂ (mT A) s := by
    rintro s ⟨σ, hσ, hlt⟩; exact L1 s ⟨σ, hlt, hσ⟩
  -- the identity theorem on a half-plane where `mT A` is analytic
  have ident : ∀ a : ℝ, b ≤ a → (∀ z : ℂ, a < z.re → AnalyticAt ℂ (mT A) z) →
      ∀ z : ℂ, a < z.re → mT A =ᶠ[𝓝[≠] z] K := by
    intro a hab han z hz
    set V : Set ℂ := {w : ℂ | a < w.re}
    have hVo : IsOpen V := isOpen_lt continuous_const continuous_re
    have hVc : Convex ℝ V := convex_halfSpace_re_gt a
    have hD : MeromorphicOn (fun w => mT A w - K w) V := by
      intro w hw
      exact (han w hw).meromorphicAt.sub (hK w (lt_of_le_of_lt hab hw))
    set z₀ : ℂ := ((max a σ₁ + 1 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ V := by simp [V, z₀]; linarith [le_max_left a σ₁]
    have h0 : (fun w => mT A w - K w) =ᶠ[𝓝 z₀] 0 := by
      have : {w : ℂ | σ₁ < w.re} ∈ 𝓝 z₀ :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (by simp [z₀]; linarith [le_max_right a σ₁])
      filter_upwards [this] with w hw
      show mT A w - K w = 0
      rw [hFK w hw, sub_self]
    have := eventually_eq_of_meromorphicOn hD hVc hz₀ h0 hz
    filter_upwards [this] with w hw
    simpa [sub_eq_zero] using hw
  -- Step 1: every point of convergence lies to the right of `Re ρ`.
  have step1 : ∀ σ ∈ convSet A, ρ.re ≤ σ := by
    intro σ₀ hσ₀
    by_contra hlt
    push Not at hlt
    have han : ∀ z : ℂ, max σ₀ b < z.re → AnalyticAt ℂ (mT A) z :=
      fun z hz => hL1 z ⟨σ₀, hσ₀, lt_of_le_of_lt (le_max_left _ _) hz⟩
    have hEq := ident (max σ₀ b) (le_max_right _ _) han ρ (max_lt hlt hρb)
    have hF0 : Tendsto (fun z => (z - ρ) * mT A z) (𝓝[≠] ρ) (𝓝 0) := by
      have : Tendsto (fun z => (z - ρ) * mT A z) (𝓝 ρ) (𝓝 ((ρ - ρ) * mT A ρ)) :=
        ((continuous_id.sub continuous_const).continuousAt.mul
          (han ρ (max_lt hlt hρb)).continuousAt)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds this
    have hK0 : Tendsto (fun z => (z - ρ) * K z) (𝓝[≠] ρ) (𝓝 0) :=
      hF0.congr' (hEq.mono fun z hz => by rw [hz])
    exact hc (tendsto_nhds_unique hres hK0)
  -- Step 2: the abscissa `σc`.
  have hne : (convSet A).Nonempty := ⟨σ₀, h4⟩
  have hbdd : BddBelow (convSet A) := ⟨ρ.re, step1⟩
  set σc := sInf (convSet A)
  have hglb : IsGLB (convSet A) σc := isGLB_csInf hne hbdd
  have hσc : ρ.re ≤ σc := le_csInf hne step1
  have hanV : ∀ z : ℂ, σc < z.re → AnalyticAt ℂ (mT A) z := by
    intro z hz
    obtain ⟨σ, hσ, hσlt⟩ := exists_lt_of_csInf_lt hne hz
    exact hL1 z ⟨σ, hσ, hσlt⟩
  have hEqV := ident σc (le_trans hρb.le hσc) hanV
  obtain ⟨R₀, hR₀, h, hh, hKh⟩ := hreal σc hσc
  -- a ball around `σc` on which `K = h - R₀/(z - σc)` off the centre and `h` is analytic
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ ball (σc : ℂ) ε, AnalyticAt ℂ h z ∧
      (z ≠ (σc : ℂ) → K z = h z - R₀ / (z - (σc : ℂ))) := by
    have h1 := hh.eventually_analyticAt
    have h2 : ∀ᶠ z : ℂ in 𝓝 (σc : ℂ), z ≠ (σc : ℂ) → K z = h z - R₀ / (z - (σc : ℂ)) :=
      eventually_nhdsWithin_iff.1 hKh
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    exact ⟨ε, hε, hsub⟩
  -- on the right part of the ball, `mT A = h - R₀/(z - σc)`
  have hFball : ∀ z ∈ ball (σc : ℂ) ε, σc < z.re → mT A z = h z - R₀ / (z - σc) := by
    intro z hz hzre
    have hzne : z ≠ σc := by intro e; rw [e] at hzre; simp at hzre
    have hcont1 : ContinuousAt (mT A) z := (hanV z hzre).continuousAt
    have hcont2 : ContinuousAt (fun w => h w - R₀ / (w - σc)) z :=
      (hball z hz).1.continuousAt.sub (continuousAt_const.div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hzne))
    have hev : mT A =ᶠ[𝓝[≠] z] fun w => h w - R₀ / (w - σc) := by
      have hO : ball (σc : ℂ) ε \ {(σc : ℂ)} ∈ 𝓝 z :=
        (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hzne⟩
      filter_upwards [hEqV z hzre, nhdsWithin_le_nhds hO] with w hw1 hw2
      rw [hw1]; exact (hball w hw2.1).2 hw2.2
    exact tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hev)
      (hcont2.tendsto.mono_left nhdsWithin_le_nhds)
  rcases hR₀.eq_or_lt with h0 | hpos'
  · -- removable: contradicts Landau's lemma
    apply L2 σc hglb
    refine ⟨h, hh, ?_⟩
    filter_upwards [ball_mem_nhds (σc : ℂ) hε] with z hz hzre
    show h z = mT A z
    rw [hFball z hz hzre, ← h0]; simp
  · -- a pole with negative residue: the transform tends to `-∞` along the real axis
    have hlim : Tendsto (fun σ : ℝ => R₀ / (σ - σc)) (𝓝[>] σc) atTop := by
      have : Tendsto (fun σ : ℝ => σ - σc) (𝓝[>] σc) (𝓝[>] 0) := by
        have h1 : Tendsto (fun σ : ℝ => σ - σc) (𝓝 σc) (𝓝 0) := by
          have := (tendsto_id (x := 𝓝 σc)).sub_const σc
          simpa using this
        refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with σ (hσ : σc < σ) using show (0:ℝ) < σ - σc from sub_pos.2 hσ
      exact (tendsto_inv_nhdsGT_zero.comp this).const_mul_atTop hpos' |>.congr fun σ => by
        simp [div_eq_mul_inv]
    have hcontre : ContinuousAt (fun σ : ℝ => (h σ).re) σc :=
      (continuous_re.continuousAt.comp (hh.continuousAt.comp continuous_ofReal.continuousAt))
    have hbd : ∀ᶠ σ : ℝ in 𝓝[>] σc, (h σ).re < (h σc).re + 1 :=
      nhdsWithin_le_nhds (hcontre.eventually (gt_mem_nhds (lt_add_one _)))
    have hinball : ∀ᶠ σ : ℝ in 𝓝[>] σc, ((σ : ℂ) ∈ ball (σc : ℂ) ε) := by
      have : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝 σc) (𝓝 (σc : ℂ)) :=
        continuous_ofReal.continuousAt
      exact nhdsWithin_le_nhds (this.eventually (ball_mem_nhds _ hε))
    obtain ⟨σ, hσ1, hσ2, hσ3, hσ4⟩ := (hbd.and (hinball.and ((hlim.eventually
      (eventually_gt_atTop ((h σc).re + 1))).and self_mem_nhdsWithin))).exists
    have hF := hFball σ hσ2 (by simpa using hσ4)
    have hnn := mT_re_nonneg hpos σ
    rw [hF] at hnn
    have : ((R₀ : ℂ) / ((σ : ℂ) - σc)).re = R₀ / (σ - σc) := by
      rw [← ofReal_sub, ← ofReal_div, ofReal_re]
    rw [sub_re, this] at hnn
    linarith

end HoltzRH.T11

end T11b

section T11c
open Complex Filter Topology Set Metric

namespace HoltzRH.T11

/-- Laurent expansion at a simple pole: a meromorphic `Φ` with `(z - x) Φ(z) → L` is
`L/(z - x)` plus an analytic function near `x`. -/
lemma exists_analytic_of_simple_pole {Φ : ℂ → ℂ} {x L : ℂ} (hm : MeromorphicAt Φ x)
    (hL : Tendsto (fun z => (z - x) * Φ z) (𝓝[≠] x) (𝓝 L)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h x ∧ Φ =ᶠ[𝓝[≠] x] fun z => L / (z - x) + h z := by
  set g : ℂ → ℂ := Function.update (fun z => (z - x) * Φ z) x L
  have hgm : MeromorphicAt g x := by
    have : MeromorphicAt (fun z => (z - x) * Φ z) x := (by fun_prop : MeromorphicAt (fun z => z - x) x).mul hm
    exact this.congr (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [g, Function.update_of_ne (show z ≠ x from hz)])
  have hgc : ContinuousAt g x := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    simp only [g, Function.update_self]
    refine hL.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [Function.update_of_ne (show z ≠ x from hz)]
  have hga : AnalyticAt ℂ g x := hgm.analyticAt hgc
  obtain ⟨ε, hε, hgball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ g) x hga
  have hdiff : DifferentiableOn ℂ g (ball x ε) := fun z hz => (hgball hz).differentiableAt.differentiableWithinAt
  have hds : DifferentiableOn ℂ (dslope g x) (ball x ε) :=
    (differentiableOn_dslope (ball_mem_nhds x hε)).2 hdiff
  refine ⟨dslope g x, hds.analyticAt (ball_mem_nhds x hε), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ x := hz
  have hsub : z - x ≠ 0 := sub_ne_zero.2 hz'
  rw [dslope_of_ne _ hz', slope_def_field]
  simp only [g, Function.update_self, Function.update_of_ne hz']
  field_simp
  ring

end HoltzRH.T11

end T11c

section T11d
open Complex Filter Topology MeasureTheory Finset

namespace HoltzRH.T11

/-- The sequence supported on fourth powers: `b(j⁴) = c(j)` for `j ≥ 1`, and `b(k) = 0` otherwise. -/
def bq (c : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Icc 1 k, if j ^ 4 = k then c j else 0

lemma sum_bq (c : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, bq c k = ∑ j ∈ (Icc 1 N).filter (fun j => j ^ 4 ≤ N), c j := by
  have h1 : ∀ k ∈ Icc 1 N, bq c k = ∑ j ∈ Icc 1 N, if j ^ 4 = k then c j else 0 := by
    intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.1 hk
    unfold bq
    apply Finset.sum_subset
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hjN hjk
      simp only [Finset.mem_Icc, not_and, not_le] at hjN hjk
      have hj1 : 1 ≤ j := hjN.1
      have : k < j ^ 4 := lt_of_lt_of_le (hjk hj1) (Nat.le_self_pow (by norm_num) j)
      simp [this.ne']
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj1, -⟩ := Finset.mem_Icc.1 hj
  rw [Finset.sum_ite_eq]
  have : 1 ≤ j ^ 4 := Nat.one_le_pow _ _ hj1
  simp only [Finset.mem_Icc]
  by_cases h : j ^ 4 ≤ N <;> simp [h, this]

lemma bq_pow (c : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) : bq c (m ^ 4) = c m := by
  unfold bq
  have hinj : ∀ j, j ^ 4 = m ^ 4 ↔ j = m := fun j =>
    (Nat.pow_left_injective (by norm_num : (4 : ℕ) ≠ 0)).eq_iff
  simp only [hinj]
  rw [Finset.sum_ite_eq']
  have : m ∈ Icc 1 (m ^ 4) := Finset.mem_Icc.2 ⟨hm, Nat.le_self_pow (by norm_num) m⟩
  simp [this]

lemma bq_eq_zero (c : ℕ → ℝ) {k : ℕ} (hk : bq c k ≠ 0) : ∃ j, 1 ≤ j ∧ j ^ 4 = k := by
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  refine ⟨j, (Finset.mem_Icc.1 hj).1, ?_⟩
  by_contra h; simp [h] at hne

/-- The step function `B(t) = ∑_{k ≤ t} b(k) = ∑_{j⁴ ≤ t} c(j)`. -/
noncomputable def Bq (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊t⌋₊, bq c k

lemma Bq_eq (c : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Bq c t = ∑ j ∈ Icc 1 ⌊t ^ (4 : ℝ)⁻¹⌋₊, c j := by
  rw [Bq, sum_bq]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have key : j ^ 4 ≤ ⌊t⌋₊ ↔ j ≤ ⌊t ^ (4 : ℝ)⁻¹⌋₊ := by
    rw [Nat.le_floor_iff ht, Nat.le_floor_iff (Real.rpow_nonneg ht _)]
    rw [Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg j) ht (by norm_num)]
    norm_cast
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, key.1 h2⟩
  · rintro ⟨h1, h2⟩
    have h3 := key.2 h2
    exact ⟨⟨h1, le_trans (Nat.le_self_pow (by norm_num) j) h3⟩, h3⟩

lemma measurable_Bq (c : ℕ → ℝ) : Measurable (Bq c) := by
  have : Bq c = (fun n : ℕ => ∑ k ∈ Icc 1 n, bq c k) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma abs_bq_le (c : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D) (hc : ∀ j, |c j| ≤ D * (j : ℝ) ^ 7) (k : ℕ) :
    |bq c k| ≤ D * (k : ℝ) ^ 3 := by
  unfold bq
  calc |∑ j ∈ Icc 1 k, if j ^ 4 = k then c j else 0|
      ≤ ∑ j ∈ Icc 1 k, |if j ^ 4 = k then c j else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Icc 1 k, D * (k : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        split_ifs with h
        · have hj7 : (j : ℝ) ^ 7 ≤ (k : ℝ) ^ 2 := by
            rw [← h]; push_cast
            have : (1 : ℝ) ≤ j ∨ j = (0 : ℝ) := by
              rcases Nat.eq_zero_or_pos j with h0 | h0
              · right; simp [h0]
              · left; exact_mod_cast h0
            rcases this with h1 | h0
            · calc (j : ℝ) ^ 7 ≤ (j : ℝ) ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
                _ = ((j : ℝ) ^ 4) ^ 2 := by ring
            · rw [h0]; norm_num
          exact (hc j).trans (by gcongr)
        · rw [abs_zero]; positivity
    _ = k * (D * (k : ℝ) ^ 2) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ = D * (k : ℝ) ^ 3 := by ring

lemma abs_Bq_le (c : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D) (hc : ∀ j, |c j| ≤ D * (j : ℝ) ^ 7) {t : ℝ}
    (ht : 0 ≤ t) : |Bq c t| ≤ D * t ^ 4 := by
  unfold Bq
  calc |∑ k ∈ Icc 1 ⌊t⌋₊, bq c k| ≤ ∑ k ∈ Icc 1 ⌊t⌋₊, |bq c k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Icc 1 ⌊t⌋₊, D * t ^ 3 := by
        refine Finset.sum_le_sum fun k hk => (abs_bq_le c hD hc k).trans ?_
        have : (k : ℝ) ≤ t := (Nat.le_floor_iff ht).1 (Finset.mem_Icc.1 hk).2
        gcongr
    _ = ⌊t⌋₊ * (D * t ^ 3) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ t * (D * t ^ 3) := by gcongr; exact Nat.floor_le ht
    _ = D * t ^ 4 := by ring

/-- The `L`-series of the fourth-power-supported sequence, reindexed. -/
lemma LSeries_bq (c : ℕ → ℝ) (z : ℂ) :
    LSeries (fun k => (bq c k : ℂ)) z =
      ∑' j : ℕ, (c (j + 1) : ℂ) / ((((j + 1) ^ 4 : ℕ) : ℂ)) ^ z := by
  rw [LSeries]
  have hinj : Function.Injective (fun j : ℕ => (j + 1) ^ 4) := fun a b h =>
    by simpa using (Nat.pow_left_injective (by norm_num : (4 : ℕ) ≠ 0)) h
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun j => ?_
    rw [LSeries.term_of_ne_zero (by positivity), bq_pow c (by omega)]
  · intro n hn
    rw [Function.mem_support] at hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    rw [LSeries.term_of_ne_zero hn0] at hn
    have : bq c n ≠ 0 := by intro h; simp [h] at hn
    obtain ⟨j, hj1, rfl⟩ := bq_eq_zero c this
    exact ⟨j - 1, by simp only; congr 1; omega⟩

end HoltzRH.T11

end T11d

section T11e
open Complex Filter Topology MeasureTheory Finset

namespace HoltzRH.T11

variable (c : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D) (hc : ∀ j, |c j| ≤ D * (j : ℝ) ^ 7)
include hD hc

lemma LSeriesSummable_bq {z : ℂ} (hz : 4 < z.re) : LSeriesSummable (fun k => (bq c k : ℂ)) z := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 4) hz ⟨D, fun n _ => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (abs_bq_le c hD hc n).trans (le_of_eq ?_)
  rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma isBigO_sum_bq : (fun n : ℕ => ∑ k ∈ Icc 1 n, (bq c k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (4 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound D (Eventually.of_forall fun n => ?_)
  have h := abs_Bq_le c hD hc (t := n) (Nat.cast_nonneg n)
  rw [Bq, Nat.floor_natCast] at h
  have e : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast (n : ℝ) 4
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, e,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity)]
  exact h

lemma integrableOn_Bq {z : ℂ} (hz : 4 < z.re) :
    IntegrableOn (fun t : ℝ => (Bq c t : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 1) := by
  have hint : IntegrableOn (fun t : ℝ => D * t ^ (4 - z.re - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul D
  refine hint.mono' ?_ ?_
  · refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact Complex.measurable_ofReal.comp (measurable_Bq c)
    · exact (by fun_prop : Measurable fun t : ℝ => (t : ℂ) ^ (-(z + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hB := abs_Bq_le c hD hc ht0.le
    calc |Bq c t| * t ^ (-(z + 1)).re ≤ D * t ^ 4 * t ^ (-(z + 1)).re := by gcongr
      _ = D * t ^ (4 - z.re - 1) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 2; simp; ring

/-- The transform identity: for `Re z > 4`,
`∫₁^∞ (C t^θ - B(t))/t · t^{-z} dt = C/(z - θ) - L(z)/z`. -/
lemma mT_eq (C θ : ℝ) (hθ : θ < 1) {z : ℂ} (hz : 4 < z.re) :
    mT (fun t => (C * t ^ θ - Bq c t) / t) z =
      C / (z - θ) - LSeries (fun k => (bq c k : ℂ)) z / z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
  have hre : ((θ : ℂ) - 1 - z).re < -1 := by simp; linarith
  have h1 : IntegrableOn (fun t : ℝ => (C : ℂ) * (t : ℂ) ^ ((θ : ℂ) - 1 - z)) (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h2 := integrableOn_Bq c hD hc hz
  have hpt : ∀ t ∈ Set.Ioi (1 : ℝ),
      (((C * t ^ θ - Bq c t) / t : ℝ) : ℂ) * (t : ℂ) ^ (-z) =
        (C : ℂ) * (t : ℂ) ^ ((θ : ℂ) - 1 - z) - (Bq c t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    push_cast
    rw [ofReal_cpow ht0.le, show (θ : ℂ) - 1 - z = θ + (-1) + (-z) by ring,
      cpow_add _ _ htc, cpow_add _ _ htc, show -(z + 1) = (-1) + (-z) by ring, cpow_add _ _ htc,
      cpow_neg_one]
    field_simp
  rw [mT, setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub h1 h2, integral_const_mul,
    integral_Ioi_cpow_of_lt hre one_pos]
  have hL := LSeries_eq_mul_integral (fun k => (bq c k : ℂ)) (r := 4) (by norm_num) hz
    (LSeriesSummable_bq c hD hc hz) (isBigO_sum_bq c hD hc)
  have hI : ∫ t in Set.Ioi (1 : ℝ), (Bq c t : ℂ) * (t : ℂ) ^ (-(z + 1)) =
      LSeries (fun k => (bq c k : ℂ)) z / z := by
    rw [hL, mul_div_cancel_left₀ _ hz0]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [Bq]
  rw [hI]
  have hθz : (θ : ℂ) - 1 - z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hθz' : z - θ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  simp only [ofReal_one, one_cpow]
  field_simp
  ring

end HoltzRH.T11

end T11e

section T11f
set_option maxHeartbeats 4000000

open Complex Filter Topology MeasureTheory Finset

namespace HoltzRH.T11

open GRHLean

/-- The residue function of `isPolar_primeError` at modulus `Q`. -/
noncomputable def resid (d : Nat.Primes) (s : ℂ) : ℂ :=
  (∑ ξ : DirichletCharacter ℂ Q, (analyticOrderNatAt (@entireL Q _ ξ) s -
    analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) s : ℂ)) / (Nat.totient Q) / (s * (1 - s))

lemma admissible_mod8 {d : ℕ} (hd : d % Q = 9239) : d % 8 = 7 := by
  have hd' : d % 18480 = 9239 := hd
  omega

lemma admissible_coprime (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239) : Q.Coprime d := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd d.2).2 fun h => ?_)
  have hle : (d : ℕ) ≤ 18480 := Nat.le_of_dvd (by norm_num) h
  have hd' : (d : ℕ) % 18480 = 9239 := hd
  have : (d : ℕ) = 9239 := by omega
  rw [this] at h; norm_num at h

lemma isPolar (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239) :
    IsPolar (fun v => R d (Real.exp v)) (resid d) :=
  isPolar_primeError (admissible_mod8 hd) (admissible_coprime d hd)

/-- Twisted orders vanish where the twisted `L`-function does not. -/
lemma twisted_order_zero (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239) (ξ : DirichletCharacter ℂ Q)
    {s : ℂ} (hs : DirichletCharacter.LFunction (quadTwist ξ (d : ℕ)) s ≠ 0) :
    analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) s = 0 := by
  rw [order_eq_zero_iff, entireL, if_neg]
  · exact hs
  · exact quadTwist_ne_one ξ d (by have := admissible_mod8 hd; omega) (admissible_coprime d hd)

lemma resid_eq (d : Nat.Primes) {s : ℂ}
    (htw : ∀ ξ : DirichletCharacter ℂ Q, analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) s = 0) :
    resid d s = ((∑ ξ : DirichletCharacter ℂ Q, analyticOrderNatAt (@entireL Q _ ξ) s : ℕ) : ℂ) /
      (Nat.totient Q) / (s * (1 - s)) := by
  unfold resid; congr 2; push_cast; refine Finset.sum_congr rfl fun ξ _ => ?_; rw [htw ξ]; simp

/-- `r(ρ) ≠ 0` at a zero of `ζ` where the twists do not vanish. -/
lemma resid_ne_zero (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239) {ρ : ℂ} (h1 : 1 / 2 < ρ.re)
    (h2 : ρ.re < 1) (hζ : riemannZeta ρ = 0)
    (good : ∀ ξ : DirichletCharacter ℂ Q, DirichletCharacter.LFunction (quadTwist ξ (d : ℕ)) ρ ≠ 0) :
    resid d ρ ≠ 0 := by
  rw [resid_eq d fun ξ => twisted_order_zero d hd ξ (good ξ)]
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
  have hord : analyticOrderNatAt (@entireL Q _ 1) ρ ≠ 0 := by
    rw [Ne, order_eq_zero_iff, not_not, entireL, if_pos rfl,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ1,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hρ1, hζ]
    simp
  have hpos : 0 < ∑ ξ : DirichletCharacter ℂ Q, analyticOrderNatAt (@entireL Q _ ξ) ρ :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hord)
      (Finset.single_le_sum (f := fun ξ => analyticOrderNatAt (@entireL Q _ ξ) ρ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1))
  have htot : (Nat.totient Q : ℂ) ≠ 0 := by norm_num [Q]
  have h1ρ : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ1)
  refine div_ne_zero (div_ne_zero ?_ htot) (mul_ne_zero hρ0 h1ρ)
  exact_mod_cast hpos.ne'

/-- On the real axis right of `Re ρ` the residue is a nonnegative real number. -/
lemma resid_real_nonneg (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239) {ρ : ℂ}
    (good : ∀ ξ : DirichletCharacter ℂ Q, ∀ x : ℝ, ρ.re ≤ x → x ≤ 1 →
      DirichletCharacter.LFunction (quadTwist ξ (d : ℕ)) x ≠ 0)
    (hρ : 1 / 2 < ρ.re) (x : ℝ) (hx : ρ.re ≤ x) : ∃ R₁ : ℝ, 0 ≤ R₁ ∧ resid d x = R₁ := by
  have htw : ∀ ξ : DirichletCharacter ℂ Q, analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) x = 0 := by
    intro ξ
    by_cases hx1 : x ≤ 1
    · exact twisted_order_zero d hd ξ (good ξ x hx hx1)
    · rw [order_eq_zero_iff]; exact entireL_ne_zero _ (by simp; linarith)
  rw [resid_eq d htw]
  by_cases hx1 : x < 1
  · refine ⟨(∑ ξ : DirichletCharacter ℂ Q, analyticOrderNatAt (@entireL Q _ ξ) (x : ℂ) : ℕ) /
      (Nat.totient Q : ℝ) / (x * (1 - x)), ?_, by push_cast; rfl⟩
    have : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (by linarith)
    positivity
  · refine ⟨0, le_rfl, ?_⟩
    have hun : ∀ ξ : DirichletCharacter ℂ Q, analyticOrderNatAt (@entireL Q _ ξ) (x : ℂ) = 0 :=
      fun ξ => (order_eq_zero_iff ξ).2 (entireL_ne_zero ξ (by simp; linarith))
    simp [hun]

/-- The bound `|R_d(y)| ≤ C₀ y` for `y ≥ 1`, from the polar bound. -/
lemma abs_R_le {d : Nat.Primes} {C₀ : ℝ} (hb : ∀ v ≥ 0, |R d (Real.exp v)| ≤ C₀ * Real.exp v)
    {y : ℝ} (hy : 1 ≤ y) : |R d y| ≤ C₀ * y := by
  have := hb (Real.log y) (Real.log_nonneg hy)
  rwa [Real.exp_log (by linarith)] at this

/-- The Mellin transform of `R_d` equals the Laplace-type transform in `isPolar`. -/
lemma mellin_eq_laplace (d : Nat.Primes) (z : ℂ) :
    ∫ y in Set.Ioi (1 : ℝ), (R d y : ℂ) * (y : ℂ) ^ (-z) =
      ∫ v in Set.Ioi (0 : ℝ), (R d (Real.exp v) : ℂ) * Complex.exp ((1 - z) * v) := by
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  simp only [real_smul]
  rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos v).ne'), ← ofReal_log (Real.exp_pos v).le,
    Real.log_exp, ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; ring

end HoltzRH.T11

end T11f

section T11g
set_option maxHeartbeats 4000000

open Complex Filter Topology MeasureTheory Finset

namespace HoltzRH.T11

open GRHLean

/-- The sequence `c(j) = 4 j³ R_d(j⁴)`. -/
noncomputable def cseq (d : Nat.Primes) (j : ℕ) : ℝ := 4 * (j : ℝ) ^ 3 * R d ((j : ℝ) ^ 4)

lemma abs_cseq_le {d : Nat.Primes} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hR : ∀ y : ℝ, 1 ≤ y → |R d y| ≤ C₀ * y) (j : ℕ) :
    |cseq d j| ≤ (4 * C₀) * (j : ℝ) ^ 7 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [cseq]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj4 : (1 : ℝ) ≤ (j : ℝ) ^ 4 := one_le_pow₀ hj1
  rw [cseq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℝ) ^ 3)]
  calc 4 * (j : ℝ) ^ 3 * |R d ((j : ℝ) ^ 4)| ≤ 4 * (j : ℝ) ^ 3 * (C₀ * (j : ℝ) ^ 4) := by
        gcongr; exact hR _ hj4
    _ = 4 * C₀ * (j : ℝ) ^ 7 := by ring

lemma Bq_cseq (d : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    Bq (cseq d) t = fourthPowerSum d (t ^ (4 : ℝ)⁻¹) := by
  rw [Bq_eq _ ht, fourthPowerSum]; rfl

lemma series_term (d : Nat.Primes) (z : ℂ) (j : ℕ) :
    (cseq d (j + 1) : ℂ) / ((((j + 1) ^ 4 : ℕ) : ℂ)) ^ z =
      4 * ((j + 1 : ℕ) : ℂ) ^ (3 - 4 * z) * (R d (((j + 1 : ℕ) : ℝ) ^ 4) : ℂ) := by
  have hm : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_sub _ _ hm,
    show ((3 : ℂ)) = ((3 : ℕ) : ℂ) by norm_num, cpow_natCast]
  simp only [cseq]
  push_cast
  ring

/-- The heart of the proof of Theorem 1.1: an off-line zero contradicts (H). -/
theorem main (H : FourthPowerHypothesis) {ρ : ℂ} (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1)
    (hζ : riemannZeta ρ = 0) (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239)
    (goodρ : ∀ ξ : DirichletCharacter ℂ Q, DirichletCharacter.LFunction (quadTwist ξ (d : ℕ)) ρ ≠ 0)
    (goodx : ∀ ξ : DirichletCharacter ℂ Q, ∀ x : ℝ, ρ.re ≤ x → x ≤ 1 →
      DirichletCharacter.LFunction (quadTwist ξ (d : ℕ)) x ≠ 0) : False := by
  set β := ρ.re
  -- the exponent: `ε = 2β - 1`, `θ = (2 + ε)/4 = (1 + 2β)/4 ∈ (1/2, β)`
  set ε : ℝ := 2 * β - 1 with hε
  have hεpos : 0 < ε := by linarith
  set θ : ℝ := (2 + ε) / 4 with hθ
  have hθβ : θ < β := by rw [hθ, hε]; linarith
  have hθ1 : θ < 1 := by linarith
  have hθh : 1 / 2 < θ := by rw [hθ]; linarith
  -- identity (4): the Mellin transform is polar (from the platform)
  obtain ⟨-, C₀, Φ, hΦm, hbound, hΦint, -, hres⟩ := isPolar d hd
  have hC₀ : 0 ≤ C₀ := by
    have := hbound 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  have hR : ∀ y : ℝ, 1 ≤ y → |R d y| ≤ C₀ * y := fun y hy => abs_R_le hbound hy
  -- Lemma 2.1
  obtain ⟨G, hGd, hGeq⟩ := HoltzRH.fourth_power_quadrature d hd
  have hGan : ∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ G z := fun z hz =>
    hGd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
  -- hypothesis (H)
  obtain ⟨C, hC⟩ := H ε hεpos d hd
  set C' : ℝ := |C| + |4 * R d 1|
  set c := cseq d
  have hc := abs_cseq_le hC₀ hR
  set A : ℝ → ℝ := fun t => (C' * t ^ θ - Bq c t) / t
  have hAm : Measurable A := by
    have := measurable_Bq c
    exact ((measurable_const.mul (by fun_prop)).sub this).div measurable_id
  -- positivity of `g = C' y^θ - B(y)`
  have h16 : (16 : ℝ) ^ (4 : ℝ)⁻¹ = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hB : ∀ t : ℝ, 1 < t → Bq c t ≤ C' * t ^ θ := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hθpos : 1 ≤ t ^ θ := Real.one_le_rpow ht.le (by linarith)
    rw [Bq_cseq d ht0]
    by_cases h16' : 16 ≤ t
    · have hT : 2 ≤ t ^ (4 : ℝ)⁻¹ := by
        rw [← h16]; exact Real.rpow_le_rpow (by norm_num) h16' (by norm_num)
      have := hC _ hT
      rw [← Real.rpow_mul ht0, show (4 : ℝ)⁻¹ * (2 + ε) = θ by rw [hθ]; ring] at this
      refine this.trans ?_
      gcongr
      exact (le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg _))
    · push Not at h16'
      have hfl : ⌊t ^ (4 : ℝ)⁻¹⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (Real.rpow_nonneg ht0 _)]
        constructor
        · simpa using Real.one_le_rpow ht.le (by norm_num : (0:ℝ) ≤ (4:ℝ)⁻¹)
        · have : t ^ (4 : ℝ)⁻¹ < (16 : ℝ) ^ (4 : ℝ)⁻¹ :=
            Real.rpow_lt_rpow ht0 h16' (by norm_num)
          rw [h16] at this
          norm_num; linarith
      rw [fourthPowerSum, hfl]
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_pow, mul_one]
      calc 4 * R d 1 ≤ |4 * R d 1| := le_abs_self _
        _ ≤ C' := le_add_of_nonneg_left (abs_nonneg _)
        _ = C' * 1 := (mul_one _).symm
        _ ≤ C' * t ^ θ := by gcongr
  have hApos : ∀ t : ℝ, 1 < t → 0 ≤ A t := fun t ht =>
    div_nonneg (sub_nonneg.2 (hB t ht)) (by linarith)
  -- `5` lies in the region of absolute convergence
  have h5 : (5 : ℝ) ∈ convSet A := by
    show MeasureTheory.IntegrableOn (fun t : ℝ => A t * t ^ (-(5 : ℝ))) (Set.Ioi 1)
    have hint : MeasureTheory.IntegrableOn
        (fun t : ℝ => C' * t ^ (θ - 6) + (4 * C₀) * t ^ (-2 : ℝ)) (Set.Ioi 1) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C').add
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _)
    refine hint.mono' ((hAm.mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := by linarith
    have hBt := abs_Bq_le c (by positivity) hc ht0.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_div,
      abs_of_pos ht0]
    have hC'0 : 0 ≤ C' := by positivity
    have e1 : |C' * t ^ θ - Bq c t| ≤ C' * t ^ θ + 4 * C₀ * t ^ 4 := by
      calc |C' * t ^ θ - Bq c t| ≤ |C' * t ^ θ| + |Bq c t| := abs_sub _ _
        _ ≤ C' * t ^ θ + 4 * C₀ * t ^ 4 := by
          rw [abs_of_nonneg (by positivity)]; linarith
    calc |C' * t ^ θ - Bq c t| / t * t ^ (-(5 : ℝ))
        ≤ (C' * t ^ θ + 4 * C₀ * t ^ 4) / t * t ^ (-(5 : ℝ)) := by gcongr
      _ = C' * t ^ (θ - 6) + 4 * C₀ * t ^ (-2 : ℝ) := by
        have e2 : t ^ (θ - 6) = t ^ θ / t * t ^ (-(5 : ℝ)) := by
          rw [show θ - 6 = θ + (-1) + (-(5 : ℝ)) by ring, Real.rpow_add ht0, Real.rpow_add ht0,
            Real.rpow_neg_one]; ring
        have e3 : t ^ (-2 : ℝ) = t ^ (4 : ℕ) / t * t ^ (-(5 : ℝ)) := by
          rw [← Real.rpow_natCast, show (-2 : ℝ) = (4 : ℕ) + (-1) + (-(5 : ℝ)) by norm_num,
            Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_neg_one]; ring
        rw [e2, e3]; ring
  -- the meromorphic function `K`
  set K : ℂ → ℂ := fun z => C' / (z - θ) - (Φ z - G z) / z
  have hK : MeromorphicOn K {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    have hG := (hGan z hz).meromorphicAt
    have hΦ := hΦm z
    exact (MeromorphicAt.const _ _).div ((MeromorphicAt.id _).sub (MeromorphicAt.const _ _))
      |>.sub ((hΦ.sub hG).div (MeromorphicAt.id _))
  -- the transform identity
  have hFK : ∀ z : ℂ, 4 < z.re → mT A z = K z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
    rw [mT_eq c (by positivity : 0 ≤ 4 * C₀) hc C' θ hθ1 hz, LSeries_bq]
    have hser : ∑' j : ℕ, (c (j + 1) : ℂ) / ((((j + 1) ^ 4 : ℕ) : ℂ)) ^ z = Φ z - G z := by
      rw [tsum_congr (series_term d z), hGeq z (by linarith), hΦint z (by linarith),
        mellin_eq_laplace]
      ring
    rw [hser]
  -- the residue at `ρ`
  have hρ0 : ρ ≠ 0 := by
    intro h
    have : β = 0 := by simp only [β, h, zero_re]
    linarith
  have hρθ : ρ - θ ≠ 0 := by
    intro h
    have h' : (ρ - θ).re = 0 := by rw [h, zero_re]
    have : β - θ = 0 := by simpa [β] using h'
    linarith
  have hresK : Tendsto (fun z => (z - ρ) * K z) (𝓝[≠] ρ) (𝓝 (-(resid d ρ / ρ))) := by
    have e : ∀ z, (z - ρ) * K z = (z - ρ) * (C' / (z - θ)) - ((z - ρ) * Φ z) / z +
        (z - ρ) * G z / z := by intro z; simp only [K]; ring
    simp_rw [e]
    have t1 : Tendsto (fun z => (z - ρ) * (C' / (z - θ))) (𝓝[≠] ρ) (𝓝 0) := by
      have : ContinuousAt (fun z : ℂ => (z - ρ) * (C' / (z - θ))) ρ :=
        (continuousAt_id.sub continuousAt_const).mul
          (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hρθ)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun z => ((z - ρ) * Φ z) / z) (𝓝[≠] ρ) (𝓝 (resid d ρ / ρ)) :=
      (hres ρ (by linarith)).div (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) hρ0
    have t3 : Tendsto (fun z => (z - ρ) * G z / z) (𝓝[≠] ρ) (𝓝 0) := by
      have : ContinuousAt (fun z : ℂ => (z - ρ) * G z / z) ρ :=
        ((continuousAt_id.sub continuousAt_const).mul (hGan ρ h1).continuousAt).div
          continuousAt_id hρ0
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (t1.sub t2).add t3
  have hc0 : -(resid d ρ / ρ) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (resid_ne_zero d hd h1 h2 hζ goodρ) hρ0)
  -- the real points right of `Re ρ`: at worst simple poles of negative residue
  have hreal : ∀ x : ℝ, ρ.re ≤ x → ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h x ∧
      K =ᶠ[𝓝[≠] (x : ℂ)] fun z => h z - R₀ / (z - x) := by
    intro x hx
    obtain ⟨R₁, hR₁, hr⟩ := resid_real_nonneg d hd goodx h1 x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
    have hxθ : (x : ℂ) - θ ≠ 0 := by
      rw [← ofReal_sub]; exact_mod_cast (show x - θ ≠ 0 by linarith)
    have hlim := hres x (by simp; linarith)
    rw [hr] at hlim
    obtain ⟨h₁, hh₁, hΦ⟩ := exists_analytic_of_simple_pole (hΦm x) hlim
    refine ⟨R₁ / x, div_nonneg hR₁ (by linarith),
      fun z => C' / (z - θ) - (h₁ z - G z) / z + (R₁ / x) / z, ?_, ?_⟩
    · have hGx := hGan x (by simp; linarith)
      refine ((analyticAt_const.div (analyticAt_id.sub analyticAt_const) hxθ).sub
        ((hh₁.sub hGx).div analyticAt_id hx0)).add (analyticAt_const.div analyticAt_id hx0)
    · have hne : ∀ᶠ z in 𝓝[≠] (x : ℂ), z ≠ 0 :=
        nhdsWithin_le_nhds (continuousAt_id.eventually_ne hx0)
      filter_upwards [hΦ, hne, self_mem_nhdsWithin] with z hz hz0 hzx
      have hzx' : z - x ≠ 0 := sub_ne_zero.2 hzx
      simp only [K, hz]
      push_cast
      field_simp
      ring
  exact landau_contradiction A hAm hApos K (1 / 2) hK 5 h5 4 hFK ρ h1 _ hc0 hresK hreal

end HoltzRH.T11

end T11g

section T11h
set_option maxHeartbeats 4000000

open Complex Filter Topology

namespace HoltzRH.T11

open GRHLean

/-- Choice of `d` (end of §3): there are `≫ Z / log Z` admissible primes in `(Z, 2Z]` but only
`≪ Z^{1-δ}` bad ones, so some admissible `d` is good for `ρ`. -/
theorem exists_good_d {ρ : ℂ} (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1) :
    ∃ d : Nat.Primes, (d : ℕ) % Q = 9239 ∧
      (∀ ξ : DirichletCharacter ℂ Q, DirichletCharacter.LFunction (quadTwist ξ (d : ℕ)) ρ ≠ 0) ∧
      (∀ ξ : DirichletCharacter ℂ Q, ∀ x : ℝ, ρ.re ≤ x → x ≤ 1 →
        DirichletCharacter.LFunction (quadTwist ξ (d : ℕ)) x ≠ 0) := by
  obtain ⟨δ, hδ, C, hC⟩ := choice_of_d ρ h1 h2
  obtain ⟨c, hc, hev⟩ := admissible_primes_count
  have hδ2 : 0 < δ / 2 := by linarith
  have hbig : ∀ᶠ Z : ℝ in atTop, 2 * (|C| + 1) / (δ * c) < Z ^ (δ / 2) :=
    (tendsto_rpow_atTop hδ2).eventually (eventually_gt_atTop _)
  obtain ⟨Z, hZadm, hZbig, hZ2⟩ := (hev.and (hbig.and (eventually_ge_atTop (2 : ℝ)))).exists
  have hZ0 : 0 < Z := by linarith
  have hlog : 0 < Real.log Z := Real.log_pos (by linarith)
  set adm := {d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ IsAdmissible d}
  set bad := {d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ ∃ hd : IsAdmissible d,
      ∃ ψ : DirichletCharacter ℂ Q, ∃ s : ℂ, (s = ρ ∨ (s.im = 0 ∧ ρ.re ≤ s.re ∧ s.re ≤ 1)) ∧
        (haveI : Fact d.Prime := ⟨hd.1⟩; haveI : NeZero d := ⟨hd.1.ne_zero⟩;
          DirichletCharacter.LFunction (GRHLean.quadTwist ψ d) s) = 0}
  have hbadZ := hC Z (by linarith)
  have hadmfin : adm.Finite := by
    apply (Set.finite_Iic ⌊2 * Z⌋₊).subset
    intro d hd
    exact Nat.le_floor hd.2.1
  have hsub : bad ⊆ adm := fun d hd => ⟨hd.1, hd.2.1, hd.2.2.1⟩
  -- counting: `C Z^{1-δ} < c Z / log Z`
  have hcount : C * Z ^ (1 - δ) < c * Z / Real.log Z := by
    rw [lt_div_iff₀ hlog]
    have hl : Real.log Z ≤ Z ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hZ0.le hδ2
    have e1 : Z ^ (1 - δ) * Z ^ (δ / 2) = Z ^ (1 - δ / 2) := by
      rw [← Real.rpow_add hZ0]; ring_nf
    have e2 : Z = Z ^ (δ / 2) * Z ^ (1 - δ / 2) := by
      rw [← Real.rpow_add hZ0]; ring_nf; rw [Real.rpow_one]
    have hp : 0 < Z ^ (1 - δ / 2) := Real.rpow_pos_of_pos hZ0 _
    have hq : 0 < Z ^ (1 - δ) := Real.rpow_pos_of_pos hZ0 _
    calc C * Z ^ (1 - δ) * Real.log Z ≤ |C| * Z ^ (1 - δ) * (Z ^ (δ / 2) / (δ / 2)) := by
          have : C * Z ^ (1 - δ) * Real.log Z ≤ |C| * Z ^ (1 - δ) * Real.log Z := by
            gcongr; exact le_abs_self C
          refine this.trans ?_
          gcongr
      _ = (2 * |C| / δ) * Z ^ (1 - δ / 2) := by
          rw [← e1]; field_simp
      _ < (2 * (|C| + 1) / δ) * Z ^ (1 - δ / 2) := by
          gcongr; linarith
      _ = c * (2 * (|C| + 1) / (δ * c)) * Z ^ (1 - δ / 2) := by
          field_simp
      _ < c * Z ^ (δ / 2) * Z ^ (1 - δ / 2) := by gcongr
      _ = c * Z := by rw [mul_assoc, ← e2]
  have hlt : bad.ncard < adm.ncard := by
    have : (bad.ncard : ℝ) < adm.ncard := lt_of_le_of_lt hbadZ (hcount.trans_le hZadm)
    exact_mod_cast this
  obtain ⟨d, hdadm, hdbad⟩ : ∃ d ∈ adm, d ∉ bad := by
    by_contra hcon
    push Not at hcon
    exact absurd (Set.ncard_le_ncard hcon (hadmfin.subset hsub)) (not_le.2 hlt)
  obtain ⟨hZd, hd2Z, hdA⟩ := hdadm
  obtain ⟨dp, rfl⟩ : ∃ dp : Nat.Primes, (dp : ℕ) = d := ⟨⟨d, hdA.1⟩, rfl⟩
  have hgood : ∀ ψ : DirichletCharacter ℂ Q, ∀ s : ℂ,
      (s = ρ ∨ (s.im = 0 ∧ ρ.re ≤ s.re ∧ s.re ≤ 1)) →
      DirichletCharacter.LFunction (quadTwist ψ (dp : ℕ)) s ≠ 0 :=
    fun ψ s hs h0 => hdbad ⟨hZd, hd2Z, hdA, ψ, s, hs, h0⟩
  refine ⟨dp, hdA.2, fun ξ => hgood ξ ρ (Or.inl rfl), fun ξ x hx1 hx2 => ?_⟩
  exact hgood ξ x (Or.inr ⟨ofReal_im x, by simpa using hx1, by simpa using hx2⟩)

/-- A zero of `ζ` in the strip with real part `> 1/2` is impossible under (H). -/
theorem no_zero_right (H : FourthPowerHypothesis) {ρ : ℂ} (h1 : 1 / 2 < ρ.re) (h2 : ρ.re < 1)
    (hζ : riemannZeta ρ = 0) : False := by
  obtain ⟨d, hd, gρ, gx⟩ := exists_good_d h1 h2
  exact main H h1 h2 hζ d hd gρ gx

/-- **Theorem 1.1** (Holtz): the fourth-power hypothesis (H) implies RH. -/
theorem fourth_power_criterion' (H : FourthPowerHypothesis) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_zeros_in_strip_on_line]
  intro s hs h0 h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- reflect: `1 - s` is a zero with real part `> 1/2`
    have hn : ∀ n : ℕ, s ≠ -n := by
      intro n h; rw [h] at h0; simp at h0; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have h1' : s ≠ 1 := by intro h; rw [h] at h1; simp at h1
    have hz : riemannZeta (1 - s) = 0 := by rw [riemannZeta_one_sub hn h1', hs, mul_zero]
    exact no_zero_right H (by simp; linarith) (by simp; linarith) hz
  · exact no_zero_right H hgt h1 hs

end HoltzRH.T11

end T11h

theorem solution : HoltzRH.FourthPowerHypothesis → RiemannHypothesis :=
  HoltzRH.T11.fourth_power_criterion'
