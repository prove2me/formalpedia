-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:30:37.514088+00:00
-- url     : https://prove2.me/submissions/84b79f11-4e88-4604-a781-5ef4efd7c514

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.LegendreAux

variable (μ : Measure ℝ)

/-- the moment generating function as a lower integral -/
noncomputable def Mg (γ : ℝ) : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (Real.exp (γ * t)) ∂μ

/-- the bracket `γ u - Λ(γ)` -/
noncomputable def brk (γ u : ℝ) : EReal :=
  ((γ * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF μ id γ

noncomputable def Ir (u : ℝ) : EReal := BellWilliams2001.ThresholdPolicy.legendre
  (BellWilliams2001.ThresholdPolicy.logMGF μ id) u

/-- the real log-MGF -/
noncomputable def Lr (γ : ℝ) : ℝ := Real.log (Mg μ γ).toReal

lemma Ir_eq (u : ℝ) : Ir μ u = ⨆ γ, brk μ γ u := rfl

variable {μ}

lemma Mg_pos [IsProbabilityMeasure μ] (γ : ℝ) : 0 < Mg μ γ := by
  unfold Mg
  rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  obtain ⟨ω, hω⟩ := h.exists
  simp at hω; exact absurd hω (not_le.2 (Real.exp_pos _))

lemma brk_of_top (γ u : ℝ) (h : Mg μ γ = ⊤) : brk μ γ u = ⊥ := by
  unfold brk BellWilliams2001.ThresholdPolicy.logMGF
  simp only [id]
  rw [show (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * ω)) ∂μ) = Mg μ γ from rfl, h]
  simp

lemma brk_of_ne_top [IsProbabilityMeasure μ] (γ u : ℝ) (h : Mg μ γ ≠ ⊤) :
    brk μ γ u = ((γ * u - Lr μ γ : ℝ) : EReal) := by
  unfold brk BellWilliams2001.ThresholdPolicy.logMGF Lr
  simp only [id]
  rw [show (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * ω)) ∂μ) = Mg μ γ from rfl,
    ENNReal.log_pos_real (Mg_pos γ).ne' h]
  rfl

lemma Mg_ne_top_iff (γ : ℝ) : Mg μ γ ≠ ⊤ ↔ Integrable (fun t => Real.exp (γ * t)) μ :=
  lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)

lemma Mg_toReal (γ : ℝ) (h : Mg μ γ ≠ ⊤) :
    (Mg μ γ).toReal = ∫ t, Real.exp (γ * t) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop)]
  rfl

/-- characterisation of a finite value of the Legendre transform -/
lemma Ir_eq_coe_iff [IsProbabilityMeasure μ] (u r : ℝ) :
    Ir μ u = (r : EReal) ↔
      (∀ γ, Mg μ γ ≠ ⊤ → γ * u - Lr μ γ ≤ r) ∧
      (∀ ε > 0, ∃ γ, Mg μ γ ≠ ⊤ ∧ r - ε < γ * u - Lr μ γ) := by
  rw [Ir_eq]
  constructor
  · intro h
    refine ⟨fun γ hγ => ?_, fun ε hε => ?_⟩
    · have := le_iSup (fun γ => brk μ γ u) γ
      rw [h, brk_of_ne_top γ u hγ] at this
      exact_mod_cast this
    · have hlt : ((r - ε : ℝ) : EReal) < ⨆ γ, brk μ γ u := by
        rw [h]; exact_mod_cast (by linarith : r - ε < r)
      obtain ⟨γ, hγ⟩ := lt_iSup_iff.1 hlt
      by_cases ht : Mg μ γ = ⊤
      · rw [brk_of_top γ u ht] at hγ; exact absurd hγ (not_lt_bot)
      · rw [brk_of_ne_top γ u ht] at hγ
        exact ⟨γ, ht, by exact_mod_cast hγ⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · refine iSup_le fun γ => ?_
      by_cases ht : Mg μ γ = ⊤
      · rw [brk_of_top γ u ht]; exact bot_le
      · rw [brk_of_ne_top γ u ht]; exact_mod_cast h1 γ ht
    · by_contra hlt
      push Not at hlt
      obtain ⟨γ0, hγ0, -⟩ := h2 1 one_pos
      have hb : brk μ γ0 u ≤ ⨆ γ, brk μ γ u := le_iSup (fun γ => brk μ γ u) γ0
      rw [brk_of_ne_top γ0 u hγ0] at hb
      have hne_bot : (⨆ γ, brk μ γ u) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hb
      have hne_top : (⨆ γ, brk μ γ u) ≠ ⊤ := ne_top_of_lt hlt
      set q := (⨆ γ, brk μ γ u).toReal
      have hq : (⨆ γ, brk μ γ u) = (q : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
      rw [hq] at hlt
      have hqr : q < r := by exact_mod_cast hlt
      obtain ⟨γ, hγ, hgt⟩ := h2 (r - q) (by linarith)
      have := le_iSup (fun γ => brk μ γ u) γ
      rw [hq, brk_of_ne_top γ u hγ] at this
      have : γ * u - Lr μ γ ≤ q := by exact_mod_cast this
      linarith


lemma Mg_eq_ofReal_exp [IsProbabilityMeasure μ] (γ : ℝ) (h : Mg μ γ ≠ ⊤) :
    Mg μ γ = ENNReal.ofReal (Real.exp (Lr μ γ)) := by
  unfold Lr
  rw [Real.exp_log (ENNReal.toReal_pos (Mg_pos γ).ne' h), ENNReal.ofReal_toReal h]

lemma Mg_zero [IsProbabilityMeasure μ] : Mg μ 0 = 1 := by simp [Mg]

lemma Lr_zero [IsProbabilityMeasure μ] : Lr μ 0 = 0 := by simp [Lr, Mg_zero]

lemma Ir_nonneg [IsProbabilityMeasure μ] (u : ℝ) : 0 ≤ Ir μ u := by
  rw [Ir_eq]
  refine le_trans ?_ (le_iSup _ (0 : ℝ))
  rw [brk_of_ne_top 0 u (by rw [Mg_zero]; exact ENNReal.one_ne_top), Lr_zero]
  simp

lemma Ir_coe [IsProbabilityMeasure μ] (u : ℝ) (h : Ir μ u ≠ ⊤) :
    Ir μ u = ((Ir μ u).toReal : EReal) :=
  (EReal.coe_toReal h (ne_bot_of_le_ne_bot EReal.zero_ne_bot (Ir_nonneg u))).symm

/-- the bracket is below the real value of the transform -/
lemma brk_le [IsProbabilityMeasure μ] (u γ : ℝ) (h : Ir μ u ≠ ⊤) (hγ : Mg μ γ ≠ ⊤) :
    γ * u - Lr μ γ ≤ (Ir μ u).toReal :=
  ((Ir_eq_coe_iff u _).1 (Ir_coe u h)).1 γ hγ

lemma exists_brk_gt [IsProbabilityMeasure μ] (u : ℝ) (h : Ir μ u ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ, Mg μ γ ≠ ⊤ ∧ (Ir μ u).toReal - ε < γ * u - Lr μ γ :=
  ((Ir_eq_coe_iff u _).1 (Ir_coe u h)).2 ε hε

lemma toReal_nonneg' [IsProbabilityMeasure μ] (u : ℝ) : 0 ≤ (Ir μ u).toReal :=
  EReal.toReal_nonneg (Ir_nonneg u)

/-- coercivity: brackets at points of `[u0-δ,u0+δ]` decay linearly in `|γ|` -/
lemma brk_coercive [IsProbabilityMeasure μ] (u0 δ : ℝ) (hδ : 0 < δ)
    (hp : Ir μ (u0 + 2 * δ) ≠ ⊤) (hm : Ir μ (u0 - 2 * δ) ≠ ⊤) (v : ℝ) (hv : |v - u0| ≤ δ)
    (γ : ℝ) (hγ : Mg μ γ ≠ ⊤) :
    γ * v - Lr μ γ ≤ max (Ir μ (u0 + 2 * δ)).toReal (Ir μ (u0 - 2 * δ)).toReal - |γ| * δ := by
  have h1 := brk_le (u0 + 2 * δ) γ hp hγ
  have h2 := brk_le (u0 - 2 * δ) γ hm hγ
  have hv' := abs_le.1 hv
  rcases le_total 0 γ with hg | hg
  · rw [abs_of_nonneg hg]
    have : γ * v ≤ γ * (u0 + 2 * δ) - γ * δ := by nlinarith
    linarith [le_max_left (Ir μ (u0 + 2 * δ)).toReal (Ir μ (u0 - 2 * δ)).toReal]
  · rw [abs_of_nonpos hg]
    have : γ * v ≤ γ * (u0 - 2 * δ) + γ * δ := by nlinarith
    linarith [le_max_right (Ir μ (u0 + 2 * δ)).toReal (Ir μ (u0 - 2 * δ)).toReal]

/-- lower semicontinuity of the log-MGF along sequences (Fatou) -/
lemma Lr_lsc [IsProbabilityMeasure μ] (γs : ℕ → ℝ) (γ : ℝ) (hγ : Tendsto γs atTop (𝓝 γ))
    (hfin : ∀ k, Mg μ (γs k) ≠ ⊤) (L : ℕ → ℝ) (Lim : ℝ) (hL : Tendsto L atTop (𝓝 Lim))
    (hle : ∀ k, Lr μ (γs k) ≤ L k) : Mg μ γ ≠ ⊤ ∧ Lr μ γ ≤ Lim := by
  have hfat : Mg μ γ ≤ liminf (fun k => Mg μ (γs k)) atTop := by
    unfold Mg
    calc ∫⁻ t, ENNReal.ofReal (Real.exp (γ * t)) ∂μ
        = ∫⁻ t, liminf (fun k => ENNReal.ofReal (Real.exp (γs k * t))) atTop ∂μ := by
          congr 1; ext t
          have : Tendsto (fun k => ENNReal.ofReal (Real.exp (γs k * t))) atTop
              (𝓝 (ENNReal.ofReal (Real.exp (γ * t)))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp
              ((Real.continuous_exp.tendsto _).comp (hγ.mul_const t))
          exact this.liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le (fun k => by fun_prop)
  have hbd : liminf (fun k => Mg μ (γs k)) atTop ≤ ENNReal.ofReal (Real.exp Lim) := by
    have h1 : ∀ k, Mg μ (γs k) ≤ ENNReal.ofReal (Real.exp (L k)) := fun k => by
      rw [Mg_eq_ofReal_exp _ (hfin k)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hle k))
    have h2 : Tendsto (fun k => ENNReal.ofReal (Real.exp (L k))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp Lim))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hL)
    calc liminf (fun k => Mg μ (γs k)) atTop
        ≤ liminf (fun k => ENNReal.ofReal (Real.exp (L k))) atTop :=
          liminf_le_liminf (Eventually.of_forall h1)
      _ = _ := h2.liminf_eq
  have hM := hfat.trans hbd
  have hne : Mg μ γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM
  refine ⟨hne, ?_⟩
  rw [Mg_eq_ofReal_exp _ hne] at hM
  have := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hM
  exact Real.exp_le_exp.1 this

/-- a law concentrated at one point has infinite rate away from that point -/
lemma Ir_dirac_top [IsProbabilityMeasure μ] (c : ℝ) (hc : ∀ᵐ t ∂μ, t = c) (v : ℝ) (hv : v ≠ c) :
    Ir μ v = ⊤ := by
  have hM : ∀ γ, Mg μ γ = ENNReal.ofReal (Real.exp (γ * c)) := fun γ => by
    unfold Mg
    rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (Real.exp (γ * c)))
      (hc.mono fun t ht => by simp [ht])]
    rw [lintegral_const, measure_univ, mul_one]
  by_contra htop
  obtain ⟨h1, -⟩ := (Ir_eq_coe_iff v _).1 (Ir_coe v htop)
  set r := (Ir μ v).toReal
  have hL : ∀ γ, Lr μ γ = γ * c := fun γ => by
    simp [Lr, hM, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hfin : ∀ γ, Mg μ γ ≠ ⊤ := fun γ => by rw [hM]; exact ENNReal.ofReal_ne_top
  have hvc : v - c ≠ 0 := sub_ne_zero.2 hv
  have := h1 ((r + 1) / (v - c)) (hfin _)
  rw [hL] at this
  have e : (r + 1) / (v - c) * v - (r + 1) / (v - c) * c = r + 1 := by
    field_simp
  linarith

/-- the maximiser of the bracket at a point where the transform is finite nearby is unique -/
lemma max_unique [IsProbabilityMeasure μ] (u0 : ℝ) (hfin : ∀ᶠ v in 𝓝 u0, Ir μ v ≠ ⊤)
    (γ1 γ2 : ℝ) (h1 : Mg μ γ1 ≠ ⊤) (h2 : Mg μ γ2 ≠ ⊤)
    (e1 : γ1 * u0 - Lr μ γ1 = (Ir μ u0).toReal) (e2 : γ2 * u0 - Lr μ γ2 = (Ir μ u0).toReal) :
    γ1 = γ2 := by
  by_contra hne
  have hu0 : Ir μ u0 ≠ ⊤ := hfin.self_of_nhds
  set γm := (γ1 + γ2) / 2
  have i1 := (Mg_ne_top_iff γ1).1 h1
  have i2 := (Mg_ne_top_iff γ2).1 h2
  have im : Integrable (fun t => Real.exp (γm * t)) μ := by
    refine (i1.add i2).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
    rcases le_total (γ1 * t) (γ2 * t) with h | h
    · have : γm * t ≤ γ2 * t := by simp only [γm]; nlinarith
      linarith [Real.exp_le_exp.2 this, Real.exp_pos (γ1 * t)]
    · have : γm * t ≤ γ1 * t := by simp only [γm]; nlinarith
      linarith [Real.exp_le_exp.2 this, Real.exp_pos (γ2 * t)]
  have hm : Mg μ γm ≠ ⊤ := (Mg_ne_top_iff γm).2 im
  have em := brk_le u0 γm hu0 hm
  set A := ∫ t, Real.exp (γ1 * t) ∂μ
  set B := ∫ t, Real.exp (γ2 * t) ∂μ
  set C := ∫ t, Real.exp (γm * t) ∂μ
  have hA : 0 < A := integral_exp_pos i1
  have hB : 0 < B := integral_exp_pos i2
  have hC : 0 < C := integral_exp_pos im
  have LA : Lr μ γ1 = Real.log A := by rw [Lr, Mg_toReal γ1 h1]
  have LB : Lr μ γ2 = Real.log B := by rw [Lr, Mg_toReal γ2 h2]
  have LC : Lr μ γm = Real.log C := by rw [Lr, Mg_toReal γm hm]
  -- log C ≥ (log A + log B)/2
  have hlog : (Real.log A + Real.log B) / 2 ≤ Real.log C := by
    rw [← LA, ← LB, ← LC]; simp only [γm] at em ⊢; linarith
  have hCAB : Real.sqrt A * Real.sqrt B ≤ C := by
    rw [← Real.sqrt_mul hA.le, Real.sqrt_eq_rpow, ← Real.exp_log (mul_pos hA hB),
      ← Real.exp_mul, Real.log_mul hA.ne' hB.ne']
    calc Real.exp ((Real.log A + Real.log B) * (1 / 2)) = Real.exp ((Real.log A + Real.log B) / 2) := by ring_nf
      _ ≤ Real.exp (Real.log C) := Real.exp_le_exp.2 hlog
      _ = C := Real.exp_log hC
  -- the square integrand
  set f : ℝ → ℝ := fun t => (Real.sqrt B * Real.exp (γ1 * t / 2) - Real.sqrt A * Real.exp (γ2 * t / 2)) ^ 2
  have hf : ∀ t, f t = B * Real.exp (γ1 * t) - 2 * (Real.sqrt A * Real.sqrt B) * Real.exp (γm * t)
      + A * Real.exp (γ2 * t) := fun t => by
    simp only [f, γm]
    have e1 : Real.exp (γ1 * t / 2) ^ 2 = Real.exp (γ1 * t) := by rw [← Real.exp_nat_mul]; ring_nf
    have e2 : Real.exp (γ2 * t / 2) ^ 2 = Real.exp (γ2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
    have e3 : Real.exp (γ1 * t / 2) * Real.exp (γ2 * t / 2) = Real.exp ((γ1 + γ2) / 2 * t) := by
      rw [← Real.exp_add]; ring_nf
    have sA := Real.sq_sqrt hA.le
    have sB := Real.sq_sqrt hB.le
    nlinarith [e1, e2, e3, sA, sB]
  have hfi : Integrable f μ := by
    have : f = fun t => B * Real.exp (γ1 * t) - 2 * (Real.sqrt A * Real.sqrt B) * Real.exp (γm * t)
      + A * Real.exp (γ2 * t) := funext hf
    rw [this]
    exact ((i1.const_mul B).sub (im.const_mul _)).add (i2.const_mul A)
  have hint : ∫ t, f t ∂μ = 2 * (A * B) - 2 * (Real.sqrt A * Real.sqrt B) * C := by
    have : f = fun t => B * Real.exp (γ1 * t) - 2 * (Real.sqrt A * Real.sqrt B) * Real.exp (γm * t)
      + A * Real.exp (γ2 * t) := funext hf
    simp only [this]
    have ia : Integrable (fun t => B * Real.exp (γ1 * t) - 2 * (Real.sqrt A * Real.sqrt B) *
        Real.exp (γm * t)) μ := (i1.const_mul B).sub (im.const_mul _)
    rw [integral_add ia (i2.const_mul A),
      integral_sub (i1.const_mul B) (im.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
    ring
  have hsAB : Real.sqrt A * Real.sqrt B * (Real.sqrt A * Real.sqrt B) = A * B := by
    rw [← Real.sqrt_mul hA.le, Real.mul_self_sqrt (mul_pos hA hB).le]
  have hle0 : ∫ t, f t ∂μ ≤ 0 := by
    rw [hint]; nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B, mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
  have hf0 : 0 ≤ f := fun t => sq_nonneg _
  have hz : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf0 hfi).1
    (le_antisymm hle0 (integral_nonneg hf0))
  -- the law is concentrated at a point
  set c := 2 * Real.log (Real.sqrt B / Real.sqrt A) / (γ2 - γ1)
  have hγ : γ2 - γ1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hc : ∀ᵐ t ∂μ, t = c := by
    filter_upwards [hz] with t ht
    simp only [f, Pi.zero_apply, pow_eq_zero_iff (two_ne_zero), sub_eq_zero] at ht
    have hsA := Real.sqrt_pos.2 hA
    have hq : Real.exp (γ2 * t / 2 - γ1 * t / 2) = Real.sqrt B / Real.sqrt A := by
      rw [Real.exp_sub, eq_div_iff hsA.ne', div_mul_eq_mul_div, div_eq_iff (Real.exp_pos _).ne']
      linarith [ht]
    have := congrArg Real.log hq
    rw [Real.log_exp] at this
    simp only [c]; field_simp; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hfin
  -- pick a point near u0 different from c
  obtain ⟨v, hv1, hv2⟩ : ∃ v, dist v u0 < ε ∧ v ≠ c := by
    by_cases h : u0 = c
    · exact ⟨u0 + ε / 2, by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith,
        by rw [← h]; linarith⟩
    · exact ⟨u0, by simpa using hε, h⟩
  exact hball hv1 (Ir_dirac_top c hc v hv2)

/-- limits of approximate maximisers at points converging to `u0` are maximisers at `u0` -/
lemma limit_is_max [IsProbabilityMeasure μ] (u0 : ℝ) (hu0 : Ir μ u0 ≠ ⊤)
    (vs : ℕ → ℝ) (hfinv : ∀ k : ℕ, Ir μ (vs k) ≠ ⊤) (hv : Tendsto vs atTop (𝓝 u0))
    (γs : ℕ → ℝ) (hγfin : ∀ k, Mg μ (γs k) ≠ ⊤) (γ' : ℝ) (hγ : Tendsto γs atTop (𝓝 γ'))
    (es : ℕ → ℝ) (he : Tendsto es atTop (𝓝 0))
    (happ : ∀ k, (Ir μ (vs k)).toReal - es k ≤ γs k * vs k - Lr μ (γs k)) :
    Mg μ γ' ≠ ⊤ ∧ γ' * u0 - Lr μ γ' = (Ir μ u0).toReal := by
  -- for each η, a bound
  have key : ∀ η > 0, Mg μ γ' ≠ ⊤ ∧ (Ir μ u0).toReal - η ≤ γ' * u0 - Lr μ γ' := by
    intro η hη
    obtain ⟨g, hg, hgt⟩ := exists_brk_gt u0 hu0 η hη
    have hFv : ∀ k, g * vs k - Lr μ g ≤ (Ir μ (vs k)).toReal := fun k => brk_le (vs k) g (hfinv k) hg
    set L : ℕ → ℝ := fun k => γs k * vs k - (g * vs k - Lr μ g) + es k
    have hle : ∀ k, Lr μ (γs k) ≤ L k := fun k => by
      have := happ k; have := hFv k; simp only [L]; linarith
    have hL : Tendsto L atTop (𝓝 (γ' * u0 - (g * u0 - Lr μ g) + 0)) :=
      ((hγ.mul hv).sub ((hv.const_mul g).sub_const _)).add he
    obtain ⟨hfin', hlr⟩ := Lr_lsc γs γ' hγ hγfin L _ hL hle
    exact ⟨hfin', by linarith⟩
  refine ⟨(key 1 one_pos).1, le_antisymm (brk_le u0 γ' hu0 (key 1 one_pos).1) ?_⟩
  refine le_of_forall_pos_lt_add fun η hη => ?_
  have := (key (η / 2) (by positivity)).2
  linarith

/-- the transform is finite on a ball -/
lemma exists_ball [IsProbabilityMeasure μ] (u0 : ℝ) (hfin : ∀ᶠ v in 𝓝 u0, Ir μ v ≠ ⊤) :
    ∃ δ > 0, ∀ v, |v - u0| < 3 * δ → Ir μ v ≠ ⊤ := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hfin
  exact ⟨ε / 3, by positivity, fun v hv => h (by rw [Real.dist_eq]; linarith)⟩

/-- a priori bound on approximate maximisers -/
lemma approx_bound [IsProbabilityMeasure μ] (u0 δ : ℝ) (hδ : 0 < δ)
    (hball : ∀ v, |v - u0| < 3 * δ → Ir μ v ≠ ⊤) (v : ℝ) (hv : |v - u0| ≤ δ) (γ : ℝ)
    (hγ : Mg μ γ ≠ ⊤) (happ : (Ir μ v).toReal - 1 ≤ γ * v - Lr μ γ) :
    |γ| ≤ (max (Ir μ (u0 + 2 * δ)).toReal (Ir μ (u0 - 2 * δ)).toReal + 1) / δ := by
  have hp : Ir μ (u0 + 2 * δ) ≠ ⊤ := hball _ (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have hm : Ir μ (u0 - 2 * δ) ≠ ⊤ := hball _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
  have h := brk_coercive u0 δ hδ hp hm v hv γ hγ
  have h0 := toReal_nonneg' (μ := μ) v
  rw [le_div_iff₀ hδ]
  linarith

/-- existence of a maximiser at `u0` -/
lemma exists_max [IsProbabilityMeasure μ] (u0 : ℝ) (hfin : ∀ᶠ v in 𝓝 u0, Ir μ v ≠ ⊤) :
    ∃ γ, Mg μ γ ≠ ⊤ ∧ γ * u0 - Lr μ γ = (Ir μ u0).toReal := by
  obtain ⟨δ, hδ, hball⟩ := exists_ball u0 hfin
  have hu0 : Ir μ u0 ≠ ⊤ := hball u0 (by simp; linarith)
  have hex : ∀ k : ℕ, ∃ γ, Mg μ γ ≠ ⊤ ∧ (Ir μ u0).toReal - 1 / ((k : ℝ) + 1) < γ * u0 - Lr μ γ :=
    fun k => exists_brk_gt u0 hu0 _ (by positivity)
  choose γs hγfin hγapp using hex
  set R := (max (Ir μ (u0 + 2 * δ)).toReal (Ir μ (u0 - 2 * δ)).toReal + 1) / δ
  have hbd : ∀ k, γs k ∈ Metric.closedBall (0 : ℝ) R := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    refine approx_bound u0 δ hδ hball u0 (by simp; linarith) _ (hγfin k) ?_
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith [hγapp k]
  obtain ⟨γ', -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  have he : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨h1, h2⟩ := limit_is_max u0 hu0 (fun _ => u0) (fun _ => hu0) tendsto_const_nhds
    (γs ∘ φ) (fun k => hγfin _) γ' hlim _ he (fun k => (hγapp (φ k)).le)
  exact ⟨γ', h1, h2⟩

/-- approximate maximisers at nearby points converge to the maximiser -/
lemma approx_converge [IsProbabilityMeasure μ] (u0 : ℝ) (hfin : ∀ᶠ v in 𝓝 u0, Ir μ v ≠ ⊤)
    (γs : ℝ) (hs : Mg μ γs ≠ ⊤) (es : γs * u0 - Lr μ γs = (Ir μ u0).toReal) :
    ∀ ε > 0, ∃ η > 0, ∀ v, |v - u0| < η → ∀ γ, Mg μ γ ≠ ⊤ →
      (Ir μ v).toReal - (v - u0) ^ 2 ≤ γ * v - Lr μ γ → |γ - γs| < ε := by
  obtain ⟨δ, hδ, hball⟩ := exists_ball u0 hfin
  have hu0 : Ir μ u0 ≠ ⊤ := hball u0 (by simp; linarith)
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  have hex : ∀ k : ℕ, ∃ v, |v - u0| < min (min δ 1) (1 / ((k : ℝ) + 1)) ∧ ∃ γ, Mg μ γ ≠ ⊤ ∧
      (Ir μ v).toReal - (v - u0) ^ 2 ≤ γ * v - Lr μ γ ∧ ε ≤ |γ - γs| :=
    fun k => hbad _ (by positivity)
  choose vs hvs γk hγfin hγapp hγfar using hex
  have hvδ : ∀ k, |vs k - u0| ≤ δ := fun k =>
    ((hvs k).trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hv1 : ∀ k, |vs k - u0| ≤ 1 := fun k =>
    ((hvs k).trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hvfin : ∀ k, Ir μ (vs k) ≠ ⊤ := fun k => hball _ (by linarith [hvδ k])
  set R := (max (Ir μ (u0 + 2 * δ)).toReal (Ir μ (u0 - 2 * δ)).toReal + 1) / δ
  have hbd : ∀ k, γk k ∈ Metric.closedBall (0 : ℝ) R := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    refine approx_bound u0 δ hδ hball (vs k) (hvδ k) _ (hγfin k) ?_
    have : (vs k - u0) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hv1 k, abs_nonneg (vs k - u0)]
    linarith [hγapp k]
  obtain ⟨γ', -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  have hvt : Tendsto vs atTop (𝓝 u0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]; exact ((hvs k).trans_le (min_le_right _ _)).le
  have hvφ : Tendsto (vs ∘ φ) atTop (𝓝 u0) := hvt.comp hφ.tendsto_atTop
  have he : Tendsto (fun k => (vs (φ k) - u0) ^ 2) atTop (𝓝 0) := by
    have := ((hvφ.sub_const u0).pow 2)
    simpa using this
  obtain ⟨h1, h2⟩ := limit_is_max u0 hu0 (vs ∘ φ) (fun k => hvfin _) hvφ (γk ∘ φ)
    (fun k => hγfin _) γ' hlim _ he (fun k => hγapp (φ k))
  have heq := max_unique u0 hfin γ' γs h1 hs h2 es
  have hfar : ε ≤ |γ' - γs| := by
    have hc : Tendsto (fun k => |γk (φ k) - γs|) atTop (𝓝 (|γ' - γs|)) :=
      ((hlim.sub_const γs).abs)
    exact ge_of_tendsto hc (Eventually.of_forall fun k => hγfar (φ k))
  rw [heq, sub_self, abs_zero] at hfar
  linarith

/-- **Main result.** The Legendre transform of the log-MGF of a probability law is
differentiable at every point near which it is finite. -/
theorem Ir_hasDerivAt [IsProbabilityMeasure μ] (u0 : ℝ) (hfin : ∀ᶠ v in 𝓝 u0, Ir μ v ≠ ⊤) :
    ∃ γs, HasDerivAt (fun v => (Ir μ v).toReal) γs u0 := by
  obtain ⟨γs, hs, es⟩ := exists_max u0 hfin
  refine ⟨γs, ?_⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨η, hη, hconv⟩ := approx_converge u0 hfin γs hs es (c / 2) (by positivity)
  have hev : ∀ᶠ v in 𝓝 u0, |v - u0| < min η (c / 2) ∧ Ir μ v ≠ ⊤ :=
    (Metric.eventually_nhds_iff.2 ⟨min η (c / 2), by positivity, fun v hv => by
      rwa [Real.dist_eq] at hv⟩).and hfin
  filter_upwards [hev] with v ⟨hv, hvfin⟩
  have hu0 : Ir μ u0 ≠ ⊤ := hfin.self_of_nhds
  have hvη : |v - u0| < η := hv.trans_le (min_le_left _ _)
  have hvc : |v - u0| < c / 2 := hv.trans_le (min_le_right _ _)
  -- lower bound
  have hlow : γs * v - Lr μ γs ≤ (Ir μ v).toReal := brk_le v γs hvfin hs
  -- an approximate maximiser at v
  obtain ⟨γ, hγ, happ⟩ : ∃ γ, Mg μ γ ≠ ⊤ ∧
      (Ir μ v).toReal - (v - u0) ^ 2 ≤ γ * v - Lr μ γ := by
    by_cases hvu : v = u0
    · subst hvu; exact ⟨γs, hs, by rw [es]; simp⟩
    · obtain ⟨γ, hγ, h⟩ := exists_brk_gt v hvfin ((v - u0) ^ 2)
        (by have : v - u0 ≠ 0 := sub_ne_zero.2 hvu; positivity)
      exact ⟨γ, hγ, h.le⟩
  have hup : γ * u0 - Lr μ γ ≤ (Ir μ u0).toReal := brk_le u0 γ hu0 hγ
  have hclose := hconv v hvη γ hγ happ
  simp only [smul_eq_mul, Real.norm_eq_abs]
  -- 0 ≤ F v - F u0 - (v-u0) γs ≤ (γ - γs)(v - u0) + (v-u0)^2
  have hA : 0 ≤ (Ir μ v).toReal - (Ir μ u0).toReal - (v - u0) * γs := by nlinarith
  have hB : (Ir μ v).toReal - (Ir μ u0).toReal - (v - u0) * γs ≤ (γ - γs) * (v - u0) + (v - u0) ^ 2 := by
    nlinarith
  rw [abs_of_nonneg hA]
  have h1 : (γ - γs) * (v - u0) ≤ |γ - γs| * |v - u0| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : (v - u0) ^ 2 = |v - u0| * |v - u0| := by rw [abs_mul_abs_self, sq]
  have h3 : |γ - γs| * |v - u0| ≤ c / 2 * |v - u0| :=
    mul_le_mul_of_nonneg_right hclose.le (abs_nonneg _)
  have h4 : |v - u0| * |v - u0| ≤ c / 2 * |v - u0| :=
    mul_le_mul_of_nonneg_right hvc.le (abs_nonneg _)
  linarith

end BOLDSelect.LegendreAux

open BOLDSelect.Balance BOLDSelect.LegendreAux

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hfin : ∀ᶠ v in 𝓝 u, rateI Fam x v θ ≠ ⊤) :
    DifferentiableAt ℝ (fun v => (rateI Fam x v θ).toReal) u := by
  obtain ⟨g, hg⟩ := Ir_hasDerivAt (μ := Fam x θ) u hfin
  exact hg.differentiableAt
