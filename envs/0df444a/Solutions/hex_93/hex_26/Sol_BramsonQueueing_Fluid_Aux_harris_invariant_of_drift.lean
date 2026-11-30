-- Prove2me | solution 1 for BramsonQueueing.Fluid.Aux.harris_invariant_of_drift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:42:02.158056+00:00
-- url     : https://prove2.me/submissions/360e0086-c1a5-4037-aaf5-a29bf0b2fe6c

import Definitions.hex_9b.hex_ec.Def_BramsonQueueing_Fluid_MarkovProcess

namespace BQ3_HI
open MeasureTheory Set
open scoped ENNReal NNReal

lemma consts (γ K R α : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 ≤ K) (hR : 2*K < (1-γ)*R)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ β ab : ℝ, 0 < β ∧ 0 ≤ ab ∧ ab < 1 ∧
      (∀ s, R ≤ s → 2 + β*(γ*s+2*K) ≤ ab*(2+β*s)) ∧
      (∀ s, 0 ≤ s → 2*(1-α) + β*(γ*s+2*K) ≤ ab*(2+β*s)) := by
  have hRpos : 0 < R := by nlinarith
  set δ := (1-γ)*R - 2*K with hδdef
  have hδ : 0 < δ := by linarith
  set β := α/(2*(K+1)) with hβdef
  have hβ : 0 < β := by positivity
  have hβK : 2*β*K ≤ α := by
    rw [hβdef]
    have : 2 * (α / (2 * (K + 1))) * K = α * (K/(K+1)) := by field_simp
    rw [this]
    have : K/(K+1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  set η := min (min (α/2) (1-γ)) (β*δ/(2+β*R)) with hηdef
  have hη0 : 0 < η := by
    simp only [hηdef, lt_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by positivity⟩
  have hη1 : η ≤ α/2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη2 : η ≤ 1-γ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη3 : η*(2+β*R) ≤ β*δ := by
    have : η ≤ β*δ/(2+β*R) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨β, 1-η, hβ, by linarith, by linarith, ?_, ?_⟩
  · intro s hs
    have h1 : 0 ≤ β*(1-γ-η) := mul_nonneg hβ.le (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hs h1
    nlinarith
  · intro s hs
    have h1 : 0 ≤ β*s*(1-γ-η) := mul_nonneg (mul_nonneg hβ.le hs) (by linarith)
    nlinarith

lemma pw_real (pxP pxQ pyP pyQ uxP uxQ uyP uyQ Vx Vy γ K R α β ab : ℝ)
    (hx : pxP + pxQ = 1) (hy : pyP + pyQ = 1) (h1 : 0 ≤ pxP) (h2 : 0 ≤ pxQ) (h3 : 0 ≤ pyP)
    (h4 : 0 ≤ pyQ) (h5 : 0 ≤ uxP) (h6 : 0 ≤ uxQ) (h7 : 0 ≤ uyP) (h8 : 0 ≤ uyQ)
    (hVx : 0 ≤ Vx) (hVy : 0 ≤ Vy) (hβ : 0 < β)
    (hux : uxP + uxQ ≤ γ*Vx + K) (huy : uyP + uyQ ≤ γ*Vy + K)
    (hc1 : ∀ s, R ≤ s → 2 + β*(γ*s+2*K) ≤ ab*(2+β*s))
    (hc2 : ∀ s, 0 ≤ s → 2*(1-α) + β*(γ*s+2*K) ≤ ab*(2+β*s))
    (hov : Vx ≤ R → Vy ≤ R → pxP ≤ pyP + (1-α)) :
    pxP + β*uxP + (pyQ + β*uyQ) ≤
      ab*((1+β*Vx) + (1+β*Vy)) + (pyP + β*uyP) + (pxQ + β*uxQ) := by
  by_cases hs : R ≤ Vx + Vy
  · have := hc1 _ hs
    have e1 : β*uxP ≤ β*(γ*Vx+K) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have e2 : β*uyQ ≤ β*(γ*Vy+K) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have e3 : 0 ≤ β*uyP := mul_nonneg hβ.le h7
    have e4 : 0 ≤ β*uxQ := mul_nonneg hβ.le h6
    nlinarith
  · have hxR : Vx ≤ R := by linarith
    have hyR : Vy ≤ R := by linarith
    have := hc2 (Vx+Vy) (by linarith)
    have ho := hov hxR hyR
    have e1 : β*(uxP - uxQ) ≤ β*(γ*Vx+K) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have e2 : β*(uyQ - uyP) ≤ β*(γ*Vy+K) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    nlinarith

lemma ofR (a u β : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (hβ : 0 ≤ β) :
    ENNReal.ofReal (a + β*u) = ENNReal.ofReal a + ENNReal.ofReal β * ENNReal.ofReal u := by
  rw [ENNReal.ofReal_add ha (mul_nonneg hβ hu), ENNReal.ofReal_mul hβ]

section A
variable {S : Type*} [MeasurableSpace S]

def W (β : ℝ) (V : S → ℝ) (z : S) : ℝ≥0∞ := ENNReal.ofReal (1 + β * V z)

lemma W_eq (V : S → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hV0 : ∀ x, 0 ≤ V x) (z : S) :
    W β V z = 1 + ENNReal.ofReal β * ENNReal.ofReal (V z) := by
  unfold W; rw [ofR 1 _ _ zero_le_one (hV0 z) hβ, ENNReal.ofReal_one]

lemma W_meas (V : S → ℝ) (hVm : Measurable V) (β : ℝ) : Measurable (W β V) := by
  unfold W; fun_prop

lemma one_le_W (V : S → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hV0 : ∀ x, 0 ≤ V x) (z : S) : 1 ≤ W β V z := by
  rw [W_eq V β hβ hV0]; exact le_self_add

lemma setInt_W (V : S → ℝ) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) (β : ℝ) (hβ : 0 ≤ β)
    (μ : Measure S) (P : Set S) :
    ∫⁻ z in P, W β V z ∂μ = μ P + ENNReal.ofReal β * ∫⁻ z in P, ENNReal.ofReal (V z) ∂μ := by
  simp_rw [W_eq V β hβ hV0]
  rw [lintegral_add_left measurable_const, setLIntegral_one,
    lintegral_const_mul _ hVm.ennreal_ofReal]

lemma pw (G : S → Measure S) (hGp : ∀ x, IsProbabilityMeasure (G x)) (V : S → ℝ)
    (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (γ K R α β ab : ℝ) (hγ0 : 0 ≤ γ) (hK : 0 ≤ K) (hα1 : α ≤ 1) (hβ : 0 < β) (hab : 0 ≤ ab)
    (hc1 : ∀ s, R ≤ s → 2 + β*(γ*s+2*K) ≤ ab*(2+β*s))
    (hc2 : ∀ s, 0 ≤ s → 2*(1-α) + β*(γ*s+2*K) ≤ ab*(2+β*s))
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂G x ≤ ENNReal.ofReal (γ * V x + K))
    (hover : ∀ x y, V x ≤ R → V y ≤ R → ∀ P, MeasurableSet P →
      G x P ≤ G y P + ENNReal.ofReal (1 - α))
    (x y : S) (P : Set S) (hP : MeasurableSet P) :
    ∫⁻ z in P, W β V z ∂G x + ∫⁻ z in Pᶜ, W β V z ∂G y ≤
      ENNReal.ofReal ab * (W β V x + W β V y) + ∫⁻ z in P, W β V z ∂G y
        + ∫⁻ z in Pᶜ, W β V z ∂G x := by
  simp only [setInt_W V hVm hV0 β hβ.le]
  have fin : ∀ x Q, ∫⁻ z in Q, ENNReal.ofReal (V z) ∂G x ≠ ⊤ := fun x Q =>
    (lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
      (lt_of_le_of_lt (hdrift x) ENNReal.ofReal_lt_top)).ne
  have gen : ∀ e : ℝ≥0∞, e ≠ ⊤ → ∃ a : ℝ, 0 ≤ a ∧ e = ENNReal.ofReal a :=
    fun e he => ⟨e.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal he).symm⟩
  have hsplit : ∀ x, ∫⁻ z in P, ENNReal.ofReal (V z) ∂G x + ∫⁻ z in Pᶜ, ENNReal.ofReal (V z) ∂G x
      ≤ ENNReal.ofReal (γ * V x + K) := fun x => by
    rw [lintegral_add_compl _ hP]; exact hdrift x
  have hmass : ∀ x, G x P + G x Pᶜ = 1 := fun x => by
    rw [measure_add_measure_compl hP, measure_univ]
  have hov := fun hx hy => hover x y hx hy P hP
  have hdx := hsplit x
  have hdy := hsplit y
  have hmx := hmass x
  have hmy := hmass y
  obtain ⟨a1, ha1, e1⟩ := gen (G x P) (measure_ne_top _ _)
  obtain ⟨a2, ha2, e2⟩ := gen (G x Pᶜ) (measure_ne_top _ _)
  obtain ⟨a3, ha3, e3⟩ := gen (G y P) (measure_ne_top _ _)
  obtain ⟨a4, ha4, e4⟩ := gen (G y Pᶜ) (measure_ne_top _ _)
  obtain ⟨u1, hu1, f1⟩ := gen _ (fin x P)
  obtain ⟨u2, hu2, f2⟩ := gen _ (fin x Pᶜ)
  obtain ⟨u3, hu3, f3⟩ := gen _ (fin y P)
  obtain ⟨u4, hu4, f4⟩ := gen _ (fin y Pᶜ)
  rw [e1, e2] at hmx
  rw [e3, e4] at hmy
  rw [f1, f2] at hdx
  rw [f3, f4] at hdy
  rw [e1, e3] at hov
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  have hγx : 0 ≤ γ * V x + K := by have := hV0 x; positivity
  have hγy : 0 ≤ γ * V y + K := by have := hV0 y; positivity
  rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at hmx
  rw [← ENNReal.ofReal_add ha3 ha4, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at hmy
  rw [← ENNReal.ofReal_add hu1 hu2, ENNReal.ofReal_le_ofReal_iff hγx] at hdx
  rw [← ENNReal.ofReal_add hu3 hu4, ENNReal.ofReal_le_ofReal_iff hγy] at hdy
  have hov' : V x ≤ R → V y ≤ R → a1 ≤ a3 + (1 - α) := fun hx hy => by
    have := hov hx hy
    rwa [← ENNReal.ofReal_add ha3 (by linarith), ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
  have key := pw_real a1 a2 a3 a4 u1 u2 u3 u4 (V x) (V y) γ K R α β ab hmx hmy ha1 ha2 ha3 ha4
    hu1 hu2 hu3 hu4 (hV0 x) (hV0 y) hβ hdx hdy hc1 hc2 hov'
  have key' := ENNReal.ofReal_le_ofReal key
  have hb := hβ.le
  have n1 : 0 ≤ a1 + β*u1 := add_nonneg ha1 (mul_nonneg hb hu1)
  have n2 : 0 ≤ a2 + β*u2 := add_nonneg ha2 (mul_nonneg hb hu2)
  have n3 : 0 ≤ a3 + β*u3 := add_nonneg ha3 (mul_nonneg hb hu3)
  have n4 : 0 ≤ a4 + β*u4 := add_nonneg ha4 (mul_nonneg hb hu4)
  have nx : 0 ≤ 1 + β * V x := add_nonneg zero_le_one (mul_nonneg hb (hV0 x))
  have ny : 0 ≤ 1 + β * V y := add_nonneg zero_le_one (mul_nonneg hb (hV0 y))
  have nab : 0 ≤ ab*((1+β*V x) + (1+β*V y)) := mul_nonneg hab (add_nonneg nx ny)
  rw [ENNReal.ofReal_add n1 n4, ofR _ _ _ ha1 hu1 hb, ofR _ _ _ ha4 hu4 hb,
    ENNReal.ofReal_add (add_nonneg nab n3) n2, ENNReal.ofReal_add nab n3, ofR _ _ _ ha3 hu3 hb,
    ofR _ _ _ ha2 hu2 hb, ENNReal.ofReal_mul hab, ENNReal.ofReal_add nx ny] at key'
  unfold W
  exact key'

lemma bind_univ' (G : S → Measure S) (hGm : Measurable G) [∀ x, IsProbabilityMeasure (G x)]
    (σ : Measure S) : σ.bind G univ = σ univ := by
  rw [Measure.bind_apply MeasurableSet.univ hGm.aemeasurable]; simp

lemma bind_add' (G : S → Measure S) (hGm : Measurable G) (a b : Measure S) :
    (a + b).bind G = a.bind G + b.bind G := by
  ext s hs
  rw [Measure.add_apply, Measure.bind_apply hs hGm.aemeasurable,
    Measure.bind_apply hs hGm.aemeasurable, Measure.bind_apply hs hGm.aemeasurable,
    lintegral_add_measure]

lemma meas_setInt (G : S → Measure S) (hGm : Measurable G) (f : S → ℝ≥0∞) (hf : Measurable f)
    (P : Set S) (hP : MeasurableSet P) : Measurable fun x => ∫⁻ z in P, f z ∂G x := by
  simp_rw [← lintegral_indicator hP]
  exact (Measure.measurable_lintegral (hf.indicator hP)).comp hGm

lemma setInt_bind (G : S → Measure S) (hGm : Measurable G) (σ : Measure S) (f : S → ℝ≥0∞)
    (hf : Measurable f) (P : Set S) (hP : MeasurableSet P) :
    ∫⁻ z in P, f z ∂(σ.bind G) = ∫⁻ x, ∫⁻ z in P, f z ∂G x ∂σ := by
  rw [← lintegral_indicator hP, Measure.lintegral_bind hGm.aemeasurable
    (hf.indicator hP).aemeasurable]
  simp_rw [lintegral_indicator hP]

lemma meas_cancel (a b c : Measure S) [IsFiniteMeasure c] (h : a + c = b + c) : a = b := by
  ext s hs
  have := congrArg (fun μ : Measure S => μ s) h
  simp only [Measure.add_apply] at this
  exact (ENNReal.add_left_inj (measure_ne_top c s)).1 this

lemma step (G : S → Measure S) (hGm : Measurable G) [∀ x, IsProbabilityMeasure (G x)]
    (Wf : S → ℝ≥0∞) (hWm : Measurable Wf) (hW1 : ∀ z, 1 ≤ Wf z) (ab C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hGW : ∀ x, ∫⁻ z, Wf z ∂G x ≤ C * Wf x)
    (hpw : ∀ x y P, MeasurableSet P → ∫⁻ z in P, Wf z ∂G x + ∫⁻ z in Pᶜ, Wf z ∂G y ≤
      (ab * Wf x + ∫⁻ z in Pᶜ, Wf z ∂G x) + (ab * Wf y + ∫⁻ z in P, Wf z ∂G y))
    (σ1 σ2 : Measure S) (hm : σ1 univ = σ2 univ) (h1 : ∫⁻ z, Wf z ∂σ1 ≠ ⊤)
    (h2 : ∫⁻ z, Wf z ∂σ2 ≠ ⊤) :
    ∃ τ1 τ2 : Measure S, τ1 univ = τ2 univ ∧ σ1.bind G + τ2 = σ2.bind G + τ1 ∧
      ∫⁻ z, Wf z ∂τ1 + ∫⁻ z, Wf z ∂τ2 ≤ ab * (∫⁻ z, Wf z ∂σ1 + ∫⁻ z, Wf z ∂σ2) := by
  have fin : ∀ σ : Measure S, ∫⁻ z, Wf z ∂σ ≠ ⊤ → σ univ ≠ ⊤ := fun σ h =>
    ne_top_of_le_ne_top h (by rw [← lintegral_one]; exact lintegral_mono hW1)
  have : IsFiniteMeasure σ1 := ⟨lt_top_iff_ne_top.2 (fin σ1 h1)⟩
  have : IsFiniteMeasure σ2 := ⟨lt_top_iff_ne_top.2 (fin σ2 h2)⟩
  set ρ1 := σ1.bind G with hρ1
  set ρ2 := σ2.bind G with hρ2
  have hρ1u : ρ1 univ = σ1 univ := bind_univ' G hGm σ1
  have hρ2u : ρ2 univ = σ2 univ := bind_univ' G hGm σ2
  have : IsFiniteMeasure ρ1 := ⟨by rw [hρ1u]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure ρ2 := ⟨by rw [hρ2u]; exact measure_lt_top _ _⟩
  obtain ⟨P, hP⟩ := exists_isHahnDecomposition ρ2 ρ1
  have hPm := hP.measurableSet
  set τ1 := ρ1.restrict P - ρ2.restrict P with hτ1
  set τ2 := ρ2.restrict Pᶜ - ρ1.restrict Pᶜ with hτ2
  have e1 : τ1 + ρ2.restrict P = ρ1.restrict P := Measure.sub_add_cancel_of_le hP.le_on
  have e2 : τ2 + ρ1.restrict Pᶜ = ρ2.restrict Pᶜ := Measure.sub_add_cancel_of_le hP.ge_on_compl
  have eq : ρ1 + τ2 = ρ2 + τ1 := by
    calc ρ1 + τ2 = (ρ1.restrict P + ρ1.restrict Pᶜ) + τ2 := by
          rw [Measure.restrict_add_restrict_compl hPm]
      _ = ρ1.restrict P + (τ2 + ρ1.restrict Pᶜ) := by abel
      _ = (τ1 + ρ2.restrict P) + ρ2.restrict Pᶜ := by rw [e2, e1]
      _ = (ρ2.restrict P + ρ2.restrict Pᶜ) + τ1 := by abel
      _ = ρ2 + τ1 := by rw [Measure.restrict_add_restrict_compl hPm]
  refine ⟨τ1, τ2, ?_, eq, ?_⟩
  · have := congrArg (fun μ : Measure S => μ univ) eq
    simp only [Measure.add_apply] at this
    rw [hρ1u, hρ2u, hm] at this
    exact ((ENNReal.add_right_inj (fin σ2 h2)).1 this).symm
  set hPf := fun x => ∫⁻ z in P, Wf z ∂G x with hhPf
  set hQf := fun x => ∫⁻ z in Pᶜ, Wf z ∂G x with hhQf
  have mP : Measurable hPf := meas_setInt G hGm Wf hWm P hPm
  have mQ : Measurable hQf := meas_setInt G hGm Wf hWm Pᶜ hPm.compl
  have E1 : ∫⁻ z, Wf z ∂τ1 + ∫⁻ x, hPf x ∂σ2 = ∫⁻ x, hPf x ∂σ1 := by
    have := congrArg (fun μ : Measure S => ∫⁻ z, Wf z ∂μ) e1
    simp only [lintegral_add_measure] at this
    rw [hρ1, hρ2, setInt_bind G hGm σ1 Wf hWm P hPm, setInt_bind G hGm σ2 Wf hWm P hPm] at this
    exact this
  have E2 : ∫⁻ z, Wf z ∂τ2 + ∫⁻ x, hQf x ∂σ1 = ∫⁻ x, hQf x ∂σ2 := by
    have := congrArg (fun μ : Measure S => ∫⁻ z, Wf z ∂μ) e2
    simp only [lintegral_add_measure] at this
    rw [hρ1, hρ2, setInt_bind G hGm σ1 Wf hWm Pᶜ hPm.compl,
      setInt_bind G hGm σ2 Wf hWm Pᶜ hPm.compl] at this
    exact this
  set m := σ1 univ with hmdef
  by_cases hm0 : m = 0
  · have z1 : σ1 = 0 := Measure.measure_univ_eq_zero.1 hm0
    have z2 : σ2 = 0 := Measure.measure_univ_eq_zero.1 (hm ▸ hm0)
    rw [z1] at E1
    rw [z2] at E2
    simp only [lintegral_zero_measure] at E1 E2
    have a1 : ∫⁻ z, Wf z ∂τ1 = 0 := le_antisymm (by rw [← E1]; exact le_self_add) bot_le
    have a2 : ∫⁻ z, Wf z ∂τ2 = 0 := le_antisymm (by rw [← E2]; exact le_self_add) bot_le
    rw [a1, a2]; simp
  have hmt : m ≠ ⊤ := fin σ1 h1
  have hA : ∀ y, ∫⁻ x, hPf x ∂σ1 + hQf y * m ≤
      (ab * ∫⁻ z, Wf z ∂σ1 + ∫⁻ x, hQf x ∂σ1) + (ab * Wf y + hPf y) * m := by
    intro y
    have := lintegral_mono (μ := σ1) (fun x => hpw x y P hPm)
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_const, lintegral_const, lintegral_add_left (hWm.const_mul ab),
      lintegral_const_mul _ hWm] at this
    exact this
  have hB := lintegral_mono (μ := σ2) hA
  rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const, lintegral_const,
    lintegral_const, lintegral_mul_const _ mQ,
    lintegral_mul_const _ (show Measurable (fun a => ab * Wf a + hPf a) by fun_prop), lintegral_add_left (hWm.const_mul ab),
    lintegral_const_mul _ hWm, ← hm] at hB
  rw [← E1, ← E2] at hB
  have hC2 : ∀ (σ : Measure S) (Q : Set S), ∫⁻ z, Wf z ∂σ ≠ ⊤ →
      ∫⁻ x, ∫⁻ z in Q, Wf z ∂G x ∂σ ≠ ⊤ := by
    intro σ Q hσ
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hσ) ?_
    rw [← lintegral_const_mul _ hWm]
    exact lintegral_mono fun x => (setLIntegral_le_lintegral _ _).trans (hGW x)
  have f1 : ∫⁻ x, hPf x ∂σ2 + ∫⁻ x, hQf x ∂σ1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hC2 σ2 P h2, hC2 σ1 Pᶜ h1⟩
  have hB' : ((∫⁻ z, Wf z ∂τ1 + ∫⁻ z, Wf z ∂τ2) + (∫⁻ x, hPf x ∂σ2 + ∫⁻ x, hQf x ∂σ1)) * m ≤
      (ab * (∫⁻ z, Wf z ∂σ1 + ∫⁻ z, Wf z ∂σ2) + (∫⁻ x, hPf x ∂σ2 + ∫⁻ x, hQf x ∂σ1)) * m := by
    calc _ = (∫⁻ z, Wf z ∂τ1 + ∫⁻ x, hPf x ∂σ2) * m + (∫⁻ z, Wf z ∂τ2 + ∫⁻ x, hQf x ∂σ1) * m := by
            ring
      _ ≤ _ := hB
      _ = _ := by ring
  exact ENNReal.le_of_add_le_add_right f1 ((ENNReal.mul_le_mul_iff_left hm0 hmt).1 hB')

lemma eq_of_close (a b D r : ℝ≥0∞) (hr : r < 1) (hD : D ≠ ⊤) (h1 : ∀ N : ℕ, a ≤ b + r^N * D)
    (h2 : ∀ N : ℕ, b ≤ a + r^N * D) : a = b := by
  have ht : Filter.Tendsto (fun N : ℕ => r^N * D) Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hr)
      (Or.inr hD) (b := D)
    simpa using this
  have key : ∀ x y : ℝ≥0∞, (∀ N : ℕ, x ≤ y + r^N * D) → x ≤ y := by
    intro x y h
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨N, hN⟩ := ((tendsto_order.1 ht).2 (ε : ℝ≥0∞) (by exact_mod_cast hε)).exists
    exact (h N).trans (add_le_add_right hN.le _)
  exact le_antisymm (key a b h1) (key b a h2)

noncomputable def iterM (G : S → Measure S) (x0 : S) : ℕ → Measure S
  | 0 => Measure.dirac x0
  | n+1 => (iterM G x0 n).bind G

theorem exists_inv_abs (G : S → Measure S) (hGm : Measurable G) [∀ x, IsProbabilityMeasure (G x)]
    (Wf : S → ℝ≥0∞) (hWm : Measurable Wf) (hW1 : ∀ z, 1 ≤ Wf z) (hWt : ∀ z, Wf z ≠ ⊤)
    (ab C : ℝ≥0∞) (hab : ab < 1) (hC : C ≠ ⊤)
    (hGW : ∀ x, ∫⁻ z, Wf z ∂G x ≤ C * Wf x)
    (hpw : ∀ x y P, MeasurableSet P → ∫⁻ z in P, Wf z ∂G x + ∫⁻ z in Pᶜ, Wf z ∂G y ≤
      (ab * Wf x + ∫⁻ z in Pᶜ, Wf z ∂G x) + (ab * Wf y + ∫⁻ z in P, Wf z ∂G y)) (x0 : S) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ (∀ B, MeasurableSet B → μ B = ∫⁻ x, G x B ∂μ) ∧
      ∫⁻ z, Wf z ∂μ ≠ ⊤ := by
  set μs := iterM G x0 with hμs
  have μs_succ : ∀ n, μs (n+1) = (μs n).bind G := fun n => rfl
  have μs_univ : ∀ n, μs n univ = 1 := by
    intro n; induction n with
    | zero => simp [hμs, iterM]
    | succ n ih => rw [μs_succ, bind_univ' G hGm, ih]
  have Φbind : ∀ σ : Measure S, ∫⁻ z, Wf z ∂(σ.bind G) ≤ C * ∫⁻ z, Wf z ∂σ := by
    intro σ
    rw [Measure.lintegral_bind hGm.aemeasurable hWm.aemeasurable, ← lintegral_const_mul _ hWm]
    exact lintegral_mono hGW
  have μs_fin : ∀ n, ∫⁻ z, Wf z ∂(μs n) ≠ ⊤ := by
    intro n; induction n with
    | zero => simp only [hμs, iterM]; rw [lintegral_dirac' _ hWm]; exact hWt x0
    | succ n ih => exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ih) (Φbind _)
  set Φ := fun σ : Measure S => ∫⁻ z, Wf z ∂σ with hΦ
  set Good := fun p : Measure S × Measure S => p.1 univ = p.2 univ ∧ Φ p.1 ≠ ⊤ ∧ Φ p.2 ≠ ⊤
    with hGood
  have hstep : ∀ p : Measure S × Measure S, Good p → ∃ q : Measure S × Measure S, Good q ∧
      p.1.bind G + q.2 = p.2.bind G + q.1 ∧ Φ q.1 + Φ q.2 ≤ ab * (Φ p.1 + Φ p.2) := by
    intro p hp
    obtain ⟨τ1, τ2, hm, he, hb⟩ := step G hGm Wf hWm hW1 ab C hC hGW hpw p.1 p.2 hp.1 hp.2.1 hp.2.2
    have hfin : ab * (Φ p.1 + Φ p.2) ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_lt hab) (ENNReal.add_ne_top.2 ⟨hp.2.1, hp.2.2⟩)
    have hq := ne_top_of_le_ne_top hfin hb
    exact ⟨(τ1, τ2), ⟨hm, (ENNReal.add_ne_top.1 hq).1, (ENNReal.add_ne_top.1 hq).2⟩, he, hb⟩
  choose! nxt hnxt using hstep
  set p0 : Measure S × Measure S := (μs 1, μs 0) with hp0
  set sq := fun n => nxt^[n] p0 with hsq
  have sq_succ : ∀ n, sq (n+1) = nxt (sq n) := fun n => Function.iterate_succ_apply' _ _ _
  have good0 : Good p0 := ⟨by simp [hp0, μs_univ], μs_fin 1, μs_fin 0⟩
  have good : ∀ n, Good (sq n) := by
    intro n; induction n with
    | zero => exact good0
    | succ n ih => rw [sq_succ]; exact (hnxt _ ih).1
  have bindfin : ∀ σ : Measure S, Φ σ ≠ ⊤ → IsFiniteMeasure (σ.bind G) := by
    intro σ h
    have h2 : σ univ ≤ Φ σ := by rw [← lintegral_one]; exact lintegral_mono hW1
    constructor
    rw [bind_univ' G hGm]
    exact lt_top_iff_ne_top.2 (ne_top_of_le_ne_top h h2)
  have rel : ∀ n, μs (n+1) + (sq n).2 = μs n + (sq n).1 := by
    intro n; induction n with
    | zero => simp [hsq, hp0, add_comm]
    | succ n ih =>
      have hq := (hnxt _ (good n)).2.1
      have hG := congrArg (fun m => Measure.bind m G) ih
      simp only [bind_add' G hGm, ← μs_succ] at hG
      have := bindfin _ (good n).2.2
      rw [sq_succ]
      apply meas_cancel _ _ ((sq n).2.bind G)
      calc μs (n+1+1) + (nxt (sq n)).2 + (sq n).2.bind G
          = (μs (n+1+1) + (sq n).2.bind G) + (nxt (sq n)).2 := by abel
        _ = μs (n+1) + ((sq n).1.bind G + (nxt (sq n)).2) := by rw [hG]; abel
        _ = μs (n+1) + ((sq n).2.bind G + (nxt (sq n)).1) := by rw [hq]
        _ = μs (n+1) + (nxt (sq n)).1 + (sq n).2.bind G := by abel
  set Φ0 := Φ p0.1 + Φ p0.2 with hΦ0
  have Φbound : ∀ n, Φ (sq n).1 + Φ (sq n).2 ≤ ab^n * Φ0 := by
    intro n; induction n with
    | zero => rw [pow_zero, one_mul]; exact le_rfl
    | succ n ih =>
      rw [sq_succ, pow_succ]
      calc _ ≤ ab * (Φ (sq n).1 + Φ (sq n).2) := (hnxt _ (good n)).2.2
        _ ≤ ab * (ab^n * Φ0) := by gcongr
        _ = ab^n * ab * Φ0 := by ring
  set s1 := fun n => (sq n).1 with hs1
  set s2 := fun n => (sq n).2 with hs2
  have mass_le : ∀ σ : Measure S, σ univ ≤ Φ σ := fun σ => by
    rw [← lintegral_one]; exact lintegral_mono hW1
  have hΦ0t : Φ0 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨μs_fin 1, μs_fin 0⟩
  set D := Φ0 * (1 - ab)⁻¹ with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top hΦ0t (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hab).ne')
  have geo : ∀ N, ∑' n, ab^(n+N) * Φ0 = ab^N * D := by
    intro N
    simp_rw [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    rw [hD]; ring
  have tail1 : ∀ N, ∑' n, Φ (s1 (n+N)) ≤ ab^N * D := fun N =>
    (ENNReal.tsum_le_tsum fun n => le_trans le_self_add (Φbound (n+N))).trans (geo N).le
  have tail2 : ∀ N, ∑' n, Φ (s2 (n+N)) ≤ ab^N * D := fun N =>
    (ENNReal.tsum_le_tsum fun n => le_trans le_add_self (Φbound (n+N))).trans (geo N).le
  have mt1 : ∀ N, ∑' n, s1 (n+N) univ ≤ ab^N * D := fun N =>
    (ENNReal.tsum_le_tsum fun n => mass_le _).trans (tail1 N)
  have mt2 : ∀ N, ∑' n, s2 (n+N) univ ≤ ab^N * D := fun N =>
    (ENNReal.tsum_le_tsum fun n => mass_le _).trans (tail2 N)
  have hpow : ∀ N, ab^N * D ≠ ⊤ := fun N =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ne_top_of_lt hab)) hDt

  have hpart : ∀ N, μs N + ∑ n ∈ Finset.range N, s2 n = μs 0 + ∑ n ∈ Finset.range N, s1 n := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc μs (N+1) + (∑ n ∈ Finset.range N, s2 n + s2 N)
          = (μs (N+1) + s2 N) + ∑ n ∈ Finset.range N, s2 n := by abel
        _ = s1 N + (μs N + ∑ n ∈ Finset.range N, s2 n) := by rw [hs2, hs1, rel N]; abel
        _ = _ := by rw [ih]; abel
  have partialE : ∀ N E, MeasurableSet E →
      μs N E + ∑ n ∈ Finset.range N, s2 n E = μs 0 E + ∑ n ∈ Finset.range N, s1 n E := by
    intro N E hE
    have := congrArg (fun m : Measure S => m E) (hpart N)
    simpa [Measure.finsetSum_apply] using this
  set A := μs 0 + Measure.sum s1 with hA
  set Bm := Measure.sum s2 with hBm
  have hBA : Bm ≤ A := by
    rw [Measure.le_iff]
    intro E hE
    rw [hBm, hA, Measure.sum_apply _ hE, Measure.add_apply, Measure.sum_apply _ hE]
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    calc ∑ n ∈ Finset.range N, s2 n E ≤ μs N E + ∑ n ∈ Finset.range N, s2 n E := le_add_self
      _ = μs 0 E + ∑ n ∈ Finset.range N, s1 n E := partialE N E hE
      _ ≤ _ := add_le_add_right (ENNReal.sum_le_tsum _) _
  have hBfin : IsFiniteMeasure Bm := by
    constructor
    rw [hBm, Measure.sum_apply _ MeasurableSet.univ]
    have := mt2 0
    simp only [add_zero, pow_zero, one_mul] at this
    exact lt_of_le_of_lt this (lt_top_iff_ne_top.2 hDt)
  set μ := A - Bm with hμdef
  have hμ : μ + Bm = A := Measure.sub_add_cancel_of_le hBA
  have tailE : ∀ N E, MeasurableSet E →
      μs N E + ∑' n, s1 (n+N) E = μ E + ∑' n, s2 (n+N) E := by
    intro N E hE
    have h0 := congrArg (fun m : Measure S => m E) hμ
    simp only [Measure.add_apply, hBm, hA, Measure.sum_apply _ hE] at h0
    have sp1 := ENNReal.summable.sum_add_tsum_nat_add' (f := fun n => s1 n E) (k := N)
    have sp2 := ENNReal.summable.sum_add_tsum_nat_add' (f := fun n => s2 n E) (k := N)
    rw [← sp1, ← sp2] at h0
    have hS2 : ∑ n ∈ Finset.range N, s2 n E ≠ ⊤ := by
      refine ne_top_of_le_ne_top (measure_ne_top Bm E) ?_
      rw [hBm, Measure.sum_apply _ hE]; exact ENNReal.sum_le_tsum _
    apply (ENNReal.add_left_inj hS2).1
    calc μs N E + ∑' n, s1 (n+N) E + ∑ n ∈ Finset.range N, s2 n E
        = (μs N E + ∑ n ∈ Finset.range N, s2 n E) + ∑' n, s1 (n+N) E := by ring
      _ = μs 0 E + (∑ n ∈ Finset.range N, s1 n E + ∑' n, s1 (n+N) E) := by
          rw [partialE N E hE]; ring
      _ = μ E + (∑ n ∈ Finset.range N, s2 n E + ∑' n, s2 (n+N) E) := h0.symm
      _ = _ := by ring
  have hμuniv : μ univ = 1 := by
    have h := tailE 0 univ MeasurableSet.univ
    simp only [add_zero] at h
    rw [μs_univ] at h
    have eqm : ∑' n, s1 n univ = ∑' n, s2 n univ :=
      tsum_congr fun n => (good n).1
    rw [eqm] at h
    have hfin : ∑' n, s2 n univ ≠ ⊤ := by
      have := mt2 0; simp only [add_zero, pow_zero, one_mul] at this
      exact ne_top_of_le_ne_top hDt this
    exact ((ENNReal.add_left_inj hfin).1 h).symm
  have hprob : IsProbabilityMeasure μ := ⟨hμuniv⟩
  refine ⟨μ, hprob, ?_, ?_⟩
  · intro E hE
    have tailM : ∀ N, μs N + Measure.sum (fun n => s1 (n+N)) = μ + Measure.sum (fun n => s2 (n+N)) := by
      intro N; ext E' hE'
      simp only [Measure.add_apply, Measure.sum_apply _ hE']
      exact tailE N E' hE'
    set f := fun x => G x E with hf
    have fm : Measurable f := (Measure.measurable_coe hE).comp hGm
    have f1 : ∀ x, f x ≤ 1 := fun x => prob_le_one
    have intT : ∀ (ν : ℕ → Measure S), ∫⁻ x, f x ∂(Measure.sum ν) ≤ ∑' n, ν n univ := by
      intro ν
      calc ∫⁻ x, f x ∂(Measure.sum ν) ≤ ∫⁻ x, 1 ∂(Measure.sum ν) := lintegral_mono f1
        _ = _ := by rw [lintegral_one, Measure.sum_apply _ MeasurableSet.univ]
    have intμs : ∀ N, ∫⁻ x, f x ∂(μs N) = μs (N+1) E := fun N => by
      rw [μs_succ, Measure.bind_apply hE hGm.aemeasurable]
    have hN : ∀ N, μs (N+1) E + ∫⁻ x, f x ∂(Measure.sum (fun n => s1 (n+N))) =
        ∫⁻ x, f x ∂μ + ∫⁻ x, f x ∂(Measure.sum (fun n => s2 (n+N))) := by
      intro N
      have := congrArg (fun m : Measure S => ∫⁻ x, f x ∂m) (tailM N)
      simp only [lintegral_add_measure] at this
      rwa [intμs] at this
    have mono : ∀ N, ab^(N+1) * D ≤ ab^N * D := fun N => by
      exact mul_le_mul_left (pow_le_pow_right_of_le_one' hab.le (Nat.le_succ N)) D
    apply eq_of_close _ _ (2*D) ab hab (ENNReal.mul_ne_top (by simp) hDt)
    · intro N
      have a1 := tailE (N+1) E hE
      have a2 := hN N
      calc μ E ≤ μ E + ∑' n, s2 (n+(N+1)) E := le_self_add
        _ = μs (N+1) E + ∑' n, s1 (n+(N+1)) E := a1.symm
        _ ≤ μs (N+1) E + ab^N * D := by
            gcongr
            exact (ENNReal.tsum_le_tsum fun n => measure_mono (subset_univ _)).trans
              ((mt1 (N+1)).trans (mono N))
        _ ≤ (μs (N+1) E + ∫⁻ x, f x ∂(Measure.sum (fun n => s1 (n+N)))) + ab^N * D := by
            gcongr; exact le_self_add
        _ = ∫⁻ x, f x ∂μ + ∫⁻ x, f x ∂(Measure.sum (fun n => s2 (n+N))) + ab^N * D := by rw [a2]
        _ ≤ ∫⁻ x, f x ∂μ + ab^N * D + ab^N * D := by
            gcongr; exact (intT _).trans (mt2 N)
        _ = ∫⁻ x, G x E ∂μ + ab^N * (2*D) := by ring
    · intro N
      have a1 := tailE (N+1) E hE
      have a2 := hN N
      calc ∫⁻ x, G x E ∂μ ≤ ∫⁻ x, f x ∂μ + ∫⁻ x, f x ∂(Measure.sum (fun n => s2 (n+N))) :=
            le_self_add
        _ = μs (N+1) E + ∫⁻ x, f x ∂(Measure.sum (fun n => s1 (n+N))) := a2.symm
        _ ≤ μs (N+1) E + ab^N * D := by gcongr; exact (intT _).trans (mt1 N)
        _ ≤ (μs (N+1) E + ∑' n, s1 (n+(N+1)) E) + ab^N * D := by gcongr; exact le_self_add
        _ = μ E + ∑' n, s2 (n+(N+1)) E + ab^N * D := by rw [a1]
        _ ≤ μ E + ab^N * D + ab^N * D := by
            gcongr
            exact (ENNReal.tsum_le_tsum fun n => measure_mono (subset_univ _)).trans
              ((mt2 (N+1)).trans (mono N))
        _ = μ E + ab^N * (2*D) := by ring
  · have hμA : μ ≤ A := by
      rw [Measure.le_iff]; intro E hE
      rw [← hμ, Measure.add_apply]; exact le_self_add
    refine ne_top_of_le_ne_top ?_ (lintegral_mono' hμA le_rfl)
    rw [hA, lintegral_add_measure, lintegral_sum_measure]
    refine ENNReal.add_ne_top.2 ⟨μs_fin 0, ne_top_of_le_ne_top hDt ?_⟩
    have := tail1 0
    simpa using this

theorem exists_inv_real (G : S → Measure S) (hGm : Measurable G) [∀ x, IsProbabilityMeasure (G x)]
    (V : S → ℝ) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (γ K R α : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 ≤ K) (hR : 2*K < (1-γ)*R)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂G x ≤ ENNReal.ofReal (γ * V x + K))
    (hover : ∀ x y, V x ≤ R → V y ≤ R → ∀ P, MeasurableSet P →
      G x P ≤ G y P + ENNReal.ofReal (1 - α)) (x0 : S) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ (∀ B, MeasurableSet B → μ B = ∫⁻ x, G x B ∂μ) ∧
      ∫⁻ x, ENNReal.ofReal (V x) ∂μ ≠ ⊤ := by
  obtain ⟨β, ab, hβ, hab0, hab1, hc1, hc2⟩ := consts γ K R α hγ0 hγ1 hK hR hα0 hα1
  have hGW : ∀ x, ∫⁻ z, W β V z ∂G x ≤ ENNReal.ofReal (1 + β*K) * W β V x := by
    intro x
    have e := setInt_W V hVm hV0 β hβ.le (G x) univ
    simp only [Measure.restrict_univ, measure_univ] at e
    rw [e]
    calc 1 + ENNReal.ofReal β * ∫⁻ z, ENNReal.ofReal (V z) ∂G x
        ≤ 1 + ENNReal.ofReal β * ENNReal.ofReal (γ * V x + K) := by gcongr; exact hdrift x
      _ = ENNReal.ofReal (1 + β * (γ * V x + K)) := by
          rw [ofR 1 _ _ zero_le_one (by have := hV0 x; positivity) hβ.le, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal ((1 + β*K) * (1 + β * V x)) := by
          apply ENNReal.ofReal_le_ofReal
          have := hV0 x
          have h1 : β * (γ * V x) ≤ β * V x := mul_le_mul_of_nonneg_left
            (by nlinarith) hβ.le
          nlinarith [mul_nonneg (mul_nonneg hβ.le hK) (mul_nonneg hβ.le this)]
      _ = _ := by
          unfold W
          rw [ENNReal.ofReal_mul (by positivity)]
  obtain ⟨μ, hμp, hμi, hμf⟩ := exists_inv_abs G hGm (W β V) (W_meas V hVm β)
    (one_le_W V β hβ.le hV0) (fun z => ENNReal.ofReal_ne_top) (ENNReal.ofReal ab)
    (ENNReal.ofReal (1 + β*K)) (ENNReal.ofReal_lt_one.2 hab1) ENNReal.ofReal_ne_top hGW
    (fun x y P hP => le_of_le_of_eq (pw G inferInstance V hVm hV0 γ K R α β ab hγ0 hK hα1 hβ hab0
      hc1 hc2 hdrift hover x y P hP) (by ring)) x0
  refine ⟨μ, hμp, hμi, ?_⟩
  have e := setInt_W V hVm hV0 β hβ.le μ univ
  simp only [Measure.restrict_univ] at e
  rw [e] at hμf
  intro htop
  rw [htop, ENNReal.mul_top (by simpa using hβ)] at hμf
  simp at hμf

end A
end BQ3_HI

namespace BQ3_HI
open MeasureTheory Set
open scoped ENNReal NNReal

lemma shift1 (f : ℝ → ℝ≥0∞) (t r : ℝ) :
    ∫⁻ s in Ico 0 t, f (s + r) = ∫⁻ s in Ico r (t + r), f s := by
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
  have : ∀ s, (Ico 0 t).indicator (fun s => f (s + r)) s = (Ico r (t+r)).indicator f (s + r) := by
    intro s
    by_cases h : s ∈ Ico 0 t
    · have h' : s + r ∈ Ico r (t + r) := by
        simp only [mem_Ico] at h ⊢; constructor <;> linarith
      rw [indicator_of_mem h, indicator_of_mem h']
    · have h' : s + r ∉ Ico r (t + r) := by
        simp only [mem_Ico, not_and_or, not_le, not_lt] at h ⊢
        rcases h with h | h
        · left; linarith
        · right; linarith
      rw [indicator_of_notMem h, indicator_of_notMem h']
  simp_rw [this]
  exact lintegral_add_right_eq_self (fun u => (Ico r (t+r)).indicator f u) r

lemma Ico_split (f : ℝ → ℝ≥0∞) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∫⁻ s in Ico a b, f s) + (∫⁻ s in Ico b c, f s) = ∫⁻ s in Ico a c, f s := by
  rw [← Ico_union_Ico_eq_Ico hab hbc, lintegral_union measurableSet_Ico Ico_disjoint_Ico_same]

lemma shift_id (f : ℝ → ℝ≥0∞) (t r : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (∫⁻ s in Ico 0 t, f (s + r)) + (∫⁻ s in Ico 0 r, f s) =
      (∫⁻ s in Ico 0 t, f s) + (∫⁻ s in Ico 0 r, f (s + t)) := by
  rw [shift1 f t r, shift1 f r t, add_comm, Ico_split f 0 r (t + r) hr (by linarith),
    Ico_split f 0 t (r + t) ht (by linarith), add_comm r t]

lemma meas_Ico_int (φ : ℝ → ℝ≥0∞) : Measurable (fun t : ℝ≥0 => ∫⁻ s in Ico 0 (t:ℝ), φ s) := by
  apply Monotone.measurable
  intro a b hab
  exact lintegral_mono_set (Ico_subset_Ico_right (by exact_mod_cast hab))

section C
variable {S : Type*} [MeasurableSpace S]

noncomputable def Lt (t : ℝ≥0) : Measure ℝ := volume.restrict (Ico 0 (t:ℝ))

lemma Lt_meas : Measurable Lt := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [Lt]
  simp_rw [Measure.restrict_apply hE]
  apply Monotone.measurable
  intro a b hab
  exact measure_mono (inter_subset_inter_right _ (Ico_subset_Ico_right (by exact_mod_cast hab)))

theorem cycle (P : ℝ≥0 → S → Measure S) [hPp : ∀ t x, IsProbabilityMeasure (P t x)]
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B))
    (hsg : ∀ s t x B, MeasurableSet B → P (s+t) x B = ∫⁻ y, P t y B ∂P s x)
    (bx : S → Measure ℝ≥0) (hbm : Measurable bx) [hbp : ∀ x, IsProbabilityMeasure (bx x)]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hinv : ∀ B, MeasurableSet B → μ B = ∫⁻ x, ((bx x).bind (fun t => P t x)) B ∂μ)
    (hM0 : ∫⁻ x, ∫⁻ t, (t : ℝ≥0∞) ∂bx x ∂μ ≠ 0) (hMt : ∫⁻ x, ∫⁻ t, (t:ℝ≥0∞) ∂bx x ∂μ ≠ ⊤) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧
      ∀ t B, MeasurableSet B → π B = ∫⁻ x, P t x B ∂π := by

  have hPx : ∀ x, Measurable (fun t : ℝ≥0 => P t x) := fun x =>
    Measure.measurable_of_measurable_coe _ fun B hB => (hPm B hB).comp (measurable_id.prodMk measurable_const)
  have hQx : ∀ x, Measurable (fun s : ℝ => P s.toNNReal x) := fun x =>
    (hPx x).comp measurable_real_toNNReal
  have hPm2 : ∀ B, MeasurableSet B → Measurable (fun z : ℝ × S => P z.1.toNNReal z.2 B) :=
    fun B hB => (hPm B hB).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  set G := fun x => (bx x).bind (fun t => P t x) with hG
  set Pi' := fun x => (bx x).bind (fun t => (Lt t).bind (fun s => P s.toNNReal x)) with hPi
  have hLb : ∀ x, Measurable (fun t => (Lt t).bind (fun s => P s.toNNReal x)) := fun x =>
    (Measure.measurable_bind' (hQx x)).comp Lt_meas
  have Pi_apply : ∀ x B, MeasurableSet B →
      Pi' x B = ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), P s.toNNReal x B) ∂bx x := by
    intro x B hB
    simp only [hPi]
    rw [Measure.bind_apply hB (hLb x).aemeasurable]
    congr 1; funext t
    rw [Measure.bind_apply hB (hQx x).aemeasurable]; rfl
  haveI : ProbabilityTheory.IsMarkovKernel (⟨bx, hbm⟩ : ProbabilityTheory.Kernel S ℝ≥0) :=
    ⟨fun x => hbp x⟩
  have hH : ∀ B, MeasurableSet B → Measurable (fun p : S × ℝ≥0 =>
      ∫⁻ s in Ico 0 (p.2:ℝ), P s.toNNReal p.1 B) := by
    intro B hB
    have e : (fun p : S × ℝ≥0 => ∫⁻ s in Ico 0 (p.2:ℝ), P s.toNNReal p.1 B) =
        fun p => ∫⁻ s, (if 0 ≤ s ∧ s < (p.2:ℝ) then P s.toNNReal p.1 B else 0) := by
      funext p
      rw [← lintegral_indicator measurableSet_Ico]
      congr 1; funext s
      simp only [indicator_apply, mem_Ico]
    rw [e]
    apply Measurable.lintegral_prod_right' (f := fun q : (S × ℝ≥0) × ℝ =>
      if 0 ≤ q.2 ∧ q.2 < (q.1.2:ℝ) then P q.2.toNNReal q.1.1 B else 0)
    apply Measurable.ite
    · exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp
          (measurable_snd.comp measurable_fst)))
    · exact (hPm2 B hB).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    · exact measurable_const
  have hPim : Measurable Pi' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp_rw [Pi_apply _ B hB]
    exact Measurable.lintegral_kernel_prod_right' (κ := (⟨bx, hbm⟩ : ProbabilityTheory.Kernel S ℝ≥0))
      (hH B hB)
  set π0 := μ.bind Pi' with hπ0

  have hmass : π0 univ = ∫⁻ x, ∫⁻ t, (t : ℝ≥0∞) ∂bx x ∂μ := by
    rw [hπ0, Measure.bind_apply MeasurableSet.univ hPim.aemeasurable]
    congr 1; funext x
    rw [Pi_apply x univ MeasurableSet.univ]
    congr 1; funext t
    simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]

  have hGm : Measurable G := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [hG]
    simp_rw [Measure.bind_apply hB (hPx _).aemeasurable]
    exact Measurable.lintegral_kernel_prod_right' (κ := (⟨bx, hbm⟩ : ProbabilityTheory.Kernel S ℝ≥0))
      ((hPm B hB).comp measurable_swap)
  have hGp : ∀ x, IsProbabilityMeasure (G x) := fun x => by
    constructor
    simp only [hG]
    rw [Measure.bind_apply MeasurableSet.univ (hPx x).aemeasurable]
    simp
  have hμG : μ.bind G = μ := by
    ext B hB
    rw [Measure.bind_apply hB hGm.aemeasurable, ← hinv B hB]
  have inv0 : ∀ (r : ℝ≥0) B, MeasurableSet B → π0 B = ∫⁻ z, P r z B ∂π0 := by
    intro r B hB
    have hf : Measurable (fun z => P r z B) := (hPm B hB).comp (measurable_const.prodMk measurable_id)
    set fx := fun x (s : ℝ) => P s.toNNReal x B with hfx
    have fxm : ∀ x, Measurable (fx x) := fun x =>
      (hPm B hB).comp (measurable_real_toNNReal.prodMk measurable_const)

    have eL : ∫⁻ z, P r z B ∂π0 =
        ∫⁻ x, ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x (s + r)) ∂bx x ∂μ := by
      rw [hπ0, Measure.lintegral_bind hPim.aemeasurable hf.aemeasurable]
      congr 1; funext x
      simp only [hPi]
      rw [Measure.lintegral_bind (hLb x).aemeasurable hf.aemeasurable]
      congr 1; funext t
      rw [Measure.lintegral_bind (hQx x).aemeasurable hf.aemeasurable]
      simp only [Lt]
      apply setLIntegral_congr_fun measurableSet_Ico
      intro s hs
      simp only [hfx]
      rw [← hsg _ _ _ _ hB, Real.toNNReal_add hs.1 (NNReal.coe_nonneg r), Real.toNNReal_coe]
    have eR : π0 B = ∫⁻ x, ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x s) ∂bx x ∂μ := by
      rw [hπ0, Measure.bind_apply hB hPim.aemeasurable]
      congr 1; funext x
      exact Pi_apply x B hB

    set Cx := fun x => ∫⁻ s in Ico 0 (r:ℝ), fx x s with hCx
    have hCm : Measurable Cx := by
      have := hH B hB
      exact this.comp (measurable_id.prodMk measurable_const)
    have Ctop : ∫⁻ x, Cx x ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal r) ENNReal.ofReal_ne_top ?_
      calc ∫⁻ x, Cx x ∂μ ≤ ∫⁻ _, ENNReal.ofReal r ∂μ := by
            apply lintegral_mono; intro x
            calc Cx x ≤ ∫⁻ s in Ico 0 (r:ℝ), 1 := lintegral_mono fun s => prob_le_one
              _ = ENNReal.ofReal r := by
                rw [setLIntegral_one, Real.volume_Ico, sub_zero]
        _ = ENNReal.ofReal r := by rw [lintegral_const, measure_univ, mul_one]
    have hD : ∀ x, ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (r:ℝ), fx x (s + t)) ∂bx x =
        ∫⁻ y, Cx y ∂G x := by
      intro x
      have j : Measurable (Function.uncurry fun (t : ℝ≥0) (s : ℝ) => fx x (s + t)) :=
        (fxm x).comp (measurable_snd.add (measurable_coe_nnreal_real.comp measurable_fst))
      rw [lintegral_lintegral_swap j.aemeasurable]
      have hGx : ∀ s : ℝ, 0 ≤ s → ∫⁻ t, fx x (s + t) ∂bx x =
          ∫⁻ y, P s.toNNReal y B ∂G x := by
        intro s hs
        simp only [hG]
        rw [Measure.lintegral_bind (f := fun y => P s.toNNReal y B) (hPx x).aemeasurable
          ((hPm B hB).comp (measurable_const.prodMk measurable_id)).aemeasurable]
        congr 1; funext t
        simp only [hfx]
        rw [← hsg _ _ _ _ hB, Real.toNNReal_add hs (NNReal.coe_nonneg t), Real.toNNReal_coe, add_comm]
      rw [setLIntegral_congr_fun measurableSet_Ico (fun s hs => hGx s hs.1)]
      have j2 : Measurable (Function.uncurry fun (y : S) (s : ℝ) => P s.toNNReal y B) :=
        (hPm2 B hB).comp measurable_swap
      rw [← lintegral_lintegral_swap j2.aemeasurable]
    have hInt : ∀ x, ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x (s + r)) ∂bx x + Cx x =
        ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x s) ∂bx x + ∫⁻ y, Cx y ∂G x := by
      intro x
      rw [← hD x]
      have m1 : Measurable (fun t : ℝ≥0 => ∫⁻ s in Ico 0 (t:ℝ), fx x (s + r)) :=
        meas_Ico_int _
      have m2 : Measurable (fun t : ℝ≥0 => ∫⁻ s in Ico 0 (r:ℝ), fx x (s + t)) := by
        have j : Measurable (fun q : ℝ≥0 × ℝ => (Ico 0 (r:ℝ)).indicator (fun s => fx x (s + q.1)) q.2) :=
          by
            apply Measurable.ite (measurableSet_Ico.preimage measurable_snd)
            · exact (fxm x).comp (measurable_snd.add (measurable_coe_nnreal_real.comp measurable_fst))
            · exact measurable_const
        have := j.lintegral_prod_right' (ν := volume)
        simp_rw [lintegral_indicator measurableSet_Ico] at this
        exact this
      calc ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x (s + r)) ∂bx x + Cx x
          = ∫⁻ t : ℝ≥0, ((∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x (s + r)) + Cx x) ∂bx x := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ = ∫⁻ t : ℝ≥0, ((∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x s) + (∫⁻ s : ℝ in Ico 0 (r:ℝ), fx x (s + t))) ∂bx x := by
            congr 1; funext t
            exact shift_id (fx x) t r t.2 r.2
        _ = _ := by rw [lintegral_add_right _ m2]
    have hsum : ∫⁻ x, ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x (s + r)) ∂bx x ∂μ + ∫⁻ x, Cx x ∂μ =
        ∫⁻ x, ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x s) ∂bx x ∂μ + ∫⁻ x, Cx x ∂μ := by
      have hmB : Measurable (fun x => ∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x s) ∂bx x) := by
        have := Measurable.lintegral_kernel_prod_right'
          (κ := (⟨bx, hbm⟩ : ProbabilityTheory.Kernel S ℝ≥0)) (hH B hB)
        exact this
      rw [← lintegral_add_right _ hCm]
      calc _ = ∫⁻ x, (∫⁻ t : ℝ≥0, (∫⁻ s : ℝ in Ico 0 (t:ℝ), fx x s) ∂bx x + ∫⁻ y, Cx y ∂G x) ∂μ := by
            congr 1; funext x; exact hInt x
        _ = _ := by
            rw [lintegral_add_left hmB, ← Measure.lintegral_bind hGm.aemeasurable hCm.aemeasurable,
              hμG]
    rw [eL, eR]
    exact ((ENNReal.add_left_inj Ctop).1 hsum).symm

  refine ⟨(π0 univ)⁻¹ • π0, ?_, ?_⟩
  · constructor
    rw [Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (by rw [hmass]; exact hM0) (by rw [hmass]; exact hMt)]
  · intro t B hB
    rw [Measure.smul_apply, smul_eq_mul, lintegral_smul_measure, inv0 t B hB, smul_eq_mul]

end C
end BQ3_HI

namespace BQ3_HI
open MeasureTheory Set
open scoped ENNReal NNReal
open BramsonQueueing.Fluid

lemma V_meas {S : Type*} [MeasurableSpace S] (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x)
    (hs : ∀ κ : ℝ, 0 < κ → MeasurableSet {x | V x ≤ κ}) : Measurable V := by
  apply measurable_of_Iio
  intro q
  by_cases hq : q ≤ 0
  · have : V ⁻¹' Iio q = ∅ := by
      ext x; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      linarith [hV0 x]
    rw [this]; exact MeasurableSet.empty
  · push Not at hq
    have : V ⁻¹' Iio q = ⋃ n : ℕ, {x | V x ≤ q * (1 - 1/((n:ℝ)+2))} := by
      ext x
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge (q / (q - V x))
        refine ⟨n, ?_⟩
        have h1 : 0 < q - V x := by linarith
        have h2 : q / (q - V x) ≤ (n:ℝ) + 2 := by linarith
        rw [div_le_iff₀ h1] at h2
        have h3 : 0 < (n:ℝ) + 2 := by positivity
        rw [mul_sub, mul_one, mul_one_div]
        have : q / ((n:ℝ)+2) ≤ q - V x := by
          rw [div_le_iff₀ h3]; linarith
        linarith
      · rintro ⟨n, hn⟩
        have h3 : 0 < (n:ℝ) + 2 := by positivity
        have : 0 < q * (1/((n:ℝ)+2)) := by positivity
        nlinarith
    rw [this]
    refine MeasurableSet.iUnion fun n => hs _ ?_
    have h3 : (1:ℝ)/((n:ℝ)+2) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith [n.cast_nonneg (α := ℝ)]
    have : 0 < 1 - 1/((n:ℝ)+2) := by linarith
    positivity

section B
variable {S : Type*} [MeasurableSpace S]

noncomputable def bxD (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0) (x : S) :
    Measure ℝ≥0 :=
  ENNReal.ofReal w • Measure.dirac (g x) + ENNReal.ofReal θ • a.restrict (Iic T)

lemma bxD_int (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0) (x : S)
    (φ : ℝ≥0 → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂bxD a T w θ g x =
      ENNReal.ofReal w * φ (g x) + ENNReal.ofReal θ * ∫⁻ t in Iic T, φ t ∂a := by
  simp only [bxD]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hφ, smul_eq_mul, smul_eq_mul]

lemma bxD_prob (a : Measure ℝ≥0) [IsProbabilityMeasure a] (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0)
    (hθ : 0 ≤ θ) (hw : w = 1 - θ * (a (Iic T)).toReal) (hw0 : 0 ≤ w) (x : S) :
    IsProbabilityMeasure (bxD a T w θ g x) := by
  constructor
  have := bxD_int a T w θ g x (fun _ => 1) measurable_const
  rw [lintegral_one] at this
  rw [this, setLIntegral_one, ← ENNReal.ofReal_toReal (measure_ne_top a (Iic T)), mul_one,
    ← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_add hw0 (by positivity), hw]
  simp

lemma bxD_meas (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0) (hgm : Measurable g) :
    Measurable (bxD a T w θ g) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [bxD, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp hgm)).const_mul _
    |>.add measurable_const

noncomputable def GD (P : ℝ≥0 → S → Measure S) (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ)
    (g : S → ℝ≥0) (x : S) : Measure S :=
  (bxD a T w θ g x).bind (fun t => P t x)

lemma hPx_of (P : ℝ≥0 → S → Measure S)
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B)) (x : S) :
    Measurable (fun t : ℝ≥0 => P t x) :=
  Measure.measurable_of_measurable_coe _ fun B hB =>
    (hPm B hB).comp (measurable_id.prodMk measurable_const)

lemma GD_int (P : ℝ≥0 → S → Measure S)
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B))
    (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0) (x : S)
    (f : S → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂GD P a T w θ g x = ENNReal.ofReal w * ∫⁻ y, f y ∂P (g x) x
        + ENNReal.ofReal θ * ∫⁻ t in Iic T, ∫⁻ y, f y ∂P t x ∂a := by
  simp only [GD]
  rw [Measure.lintegral_bind (hPx_of P hPm x).aemeasurable hf.aemeasurable]
  exact bxD_int a T w θ g x _ ((Measure.measurable_lintegral hf).comp (hPx_of P hPm x))

lemma GD_app (P : ℝ≥0 → S → Measure S)
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B))
    (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0) (x : S) (B : Set S)
    (hB : MeasurableSet B) :
    GD P a T w θ g x B = ENNReal.ofReal w * P (g x) x B
      + ENNReal.ofReal θ * ∫⁻ t in Iic T, P t x B ∂a := by
  simp only [GD]
  rw [Measure.bind_apply hB (hPx_of P hPm x).aemeasurable]
  exact bxD_int a T w θ g x _ ((hPm B hB).comp (measurable_id.prodMk measurable_const))

lemma GD_prob (P : ℝ≥0 → S → Measure S) [∀ t x, IsProbabilityMeasure (P t x)]
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B))
    (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0)
    [∀ x, IsProbabilityMeasure (bxD a T w θ g x)] (x : S) :
    IsProbabilityMeasure (GD P a T w θ g x) := by
  constructor
  simp only [GD]
  rw [Measure.bind_apply MeasurableSet.univ (hPx_of P hPm x).aemeasurable]
  simp

lemma GD_meas (P : ℝ≥0 → S → Measure S)
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B))
    (a : Measure ℝ≥0) [IsProbabilityMeasure a] (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0)
    (hgm : Measurable g) : Measurable (GD P a T w θ g) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [GD_app P hPm a T w θ g _ B hB]
  refine (((hPm B hB).comp (hgm.prodMk measurable_id)).const_mul _).add
    (Measurable.const_mul ?_ _)
  exact Measurable.lintegral_prod_left' (μ := a.restrict (Iic T)) (hPm B hB)

lemma drift_real (w ε θ mR V κ₀ bm T γ K : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hε1 : ε < 1)
    (hε : 0 < ε) (hθ : 0 ≤ θ) (hmR0 : 0 ≤ mR) (hmR1 : mR ≤ 1) (hV : 0 ≤ V) (hκ : 0 < κ₀)
    (hbT : 0 ≤ bm * (T+1)) (hγ : γ = w * (1 - ε) + θ * mR) (hK : K = κ₀ + θ * (bm * (T+1))) :
    w * ((1 - ε) * max V κ₀) + θ * ((V + bm * (T+1)) * mR) ≤ γ * V + K := by
  have e1 : max V κ₀ ≤ V + κ₀ := max_le (by linarith) (by linarith)
  have e2 : 0 ≤ w * (1 - ε) := mul_nonneg hw0 (by linarith)
  have e3 : w * (1 - ε) ≤ 1 := by nlinarith
  have e4 : w * ((1 - ε) * max V κ₀) ≤ w * (1 - ε) * V + κ₀ := by
    have := mul_le_mul_of_nonneg_left e1 e2
    nlinarith
  have e5 : θ * (bm * (T+1)) * mR ≤ θ * (bm * (T+1)) := by
    have : 0 ≤ θ * (bm * (T+1)) := mul_nonneg hθ hbT
    nlinarith
  rw [hγ, hK]
  nlinarith

lemma GD_drift (P : ℝ≥0 → S → Measure S)
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B))
    (a : Measure ℝ≥0) [IsProbabilityMeasure a] (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0)
    (V : S → ℝ) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) (bm c ε κ₀ : ℝ) (hbm0 : 0 ≤ bm)
    (hε : 0 < ε) (hε1 : ε < 1) (hκ₀ : 0 < κ₀)
    (hmom' : ∀ x (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (V y) ∂(P t x) ≤ ENNReal.ofReal (V x + bm * ((t : ℝ) + 1)))
    (hdr : ∀ x (t : ℝ≥0), c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(P t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀))
    (hgv : ∀ x, ((g x : ℝ≥0) : ℝ) = c * max (V x) κ₀) (hc : 0 < c)
    (hθ0 : 0 ≤ θ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : S) :
    ∫⁻ y, ENNReal.ofReal (V y) ∂GD P a T w θ g x ≤
      ENNReal.ofReal ((w * (1 - ε) + θ * (a (Iic T)).toReal) * V x
        + (κ₀ + θ * (bm * ((T:ℝ)+1)))) := by
  have hVm' : Measurable (fun y => ENNReal.ofReal (V y)) := hVm.ennreal_ofReal
  set mR := (a (Iic T)).toReal with hmR
  have hmTe : a (Iic T) = ENNReal.ofReal mR := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hmR0 : 0 ≤ mR := ENNReal.toReal_nonneg
  have hmR1 : mR ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := a) (s := Iic T))
    simpa using this
  rw [GD_int P hPm a T w θ g x _ hVm']
  have hmax0 : 0 ≤ max (V x) κ₀ := le_trans (hV0 x) (le_max_left _ _)
  have h1 : ∫⁻ y, ENNReal.ofReal (V y) ∂P (g x) x ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀) :=
    hdr x (g x) (by rw [hgv]) (by rw [hgv]; nlinarith)
  have h2 : ∫⁻ t in Iic T, ∫⁻ y, ENNReal.ofReal (V y) ∂P t x ∂a ≤
      ENNReal.ofReal (V x + bm * ((T:ℝ)+1)) * ENNReal.ofReal mR := by
    rw [← hmTe, ← setLIntegral_const]
    apply setLIntegral_mono measurable_const
    intro t ht
    refine (hmom' x t).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (t:ℝ) ≤ T := by exact_mod_cast ht
    nlinarith
  have hVx := hV0 x
  have n1e : 0 ≤ 1 - ε := by linarith
  have hbT : 0 ≤ bm * ((T:ℝ)+1) := by positivity
  calc ENNReal.ofReal w * ∫⁻ y, ENNReal.ofReal (V y) ∂P (g x) x
        + ENNReal.ofReal θ * ∫⁻ t in Iic T, ∫⁻ y, ENNReal.ofReal (V y) ∂P t x ∂a
      ≤ ENNReal.ofReal w * ENNReal.ofReal ((1 - ε) * max (V x) κ₀)
        + ENNReal.ofReal θ * (ENNReal.ofReal (V x + bm * ((T:ℝ)+1)) * ENNReal.ofReal mR) := by
        gcongr
    _ = ENNReal.ofReal (w * ((1 - ε) * max (V x) κ₀) + θ * ((V x + bm * ((T:ℝ)+1)) * mR)) := by
        conv_rhs => rw [ENNReal.ofReal_add (mul_nonneg hw0 (mul_nonneg n1e hmax0))
          (mul_nonneg hθ0 (mul_nonneg (add_nonneg hVx hbT) hmR0)), ENNReal.ofReal_mul hw0,
          ENNReal.ofReal_mul hθ0, ENNReal.ofReal_mul (add_nonneg hVx hbT)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (drift_real w ε θ mR (V x) κ₀ bm T _ _ hw0 hw1 hε1 hε hθ0
          hmR0 hmR1 hVx hκ₀ hbT rfl rfl)

lemma GD_lowb (P : ℝ≥0 → S → Measure S) [∀ t x, IsProbabilityMeasure (P t x)]
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B))
    (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0) (ν : Measure S) (η : ℝ≥0∞)
    (hT : a (Ioi T) ≤ η) (z : S) (hz : ∀ B, MeasurableSet B → ν B ≤ ∫⁻ t, P t z B ∂a)
    (Q : Set S) (hQ : MeasurableSet Q) :
    ENNReal.ofReal θ * ν Q ≤ GD P a T w θ g z Q + ENNReal.ofReal θ * η := by
  have k1 := hz Q hQ
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := T)), compl_Iic] at k1
  have k2 : ∫⁻ t in Ioi T, P t z Q ∂a ≤ η := by
    calc ∫⁻ t in Ioi T, P t z Q ∂a ≤ ∫⁻ t in Ioi T, 1 ∂a := lintegral_mono fun t => prob_le_one
      _ = a (Ioi T) := setLIntegral_one _
      _ ≤ _ := hT
  rw [GD_app P hPm a T w θ g z Q hQ]
  calc ENNReal.ofReal θ * ν Q
      ≤ ENNReal.ofReal θ * (∫⁻ t in Iic T, P t z Q ∂a + η) := by
        gcongr; exact k1.trans (add_le_add_right k2 _)
    _ = ENNReal.ofReal θ * ∫⁻ t in Iic T, P t z Q ∂a + ENNReal.ofReal θ * η := by ring
    _ ≤ _ := by gcongr; exact le_add_self

lemma over_real (gxQ gxQc gyQ nQ nQc θ βν : ℝ) (l1 : θ * nQc ≤ gxQc + θ * (βν/4))
    (l2 : θ * nQ ≤ gyQ + θ * (βν/4)) (hs : gxQ + gxQc = 1) (hn : nQ + nQc = βν) :
    gxQ ≤ gyQ + (1 - θ * βν / 2) := by
  have e : θ * nQ + θ * nQc = θ * βν := by rw [← mul_add, hn]
  linarith

lemma GD_over (P : ℝ≥0 → S → Measure S) [∀ t x, IsProbabilityMeasure (P t x)]
    (hPm : ∀ B, MeasurableSet B → Measurable (fun z : ℝ≥0 × S => P z.1 z.2 B))
    (a : Measure ℝ≥0) (T : ℝ≥0) (w θ : ℝ) (g : S → ℝ≥0)
    [∀ x, IsProbabilityMeasure (GD P a T w θ g x)] (ν : Measure S) [IsFiniteMeasure ν]
    (hθ0 : 0 < θ) (hT : a (Ioi T) ≤ ENNReal.ofReal ((ν univ).toReal / 4))
    (x y : S) (hx : ∀ B, MeasurableSet B → ν B ≤ ∫⁻ t, P t x B ∂a)
    (hy : ∀ B, MeasurableSet B → ν B ≤ ∫⁻ t, P t y B ∂a) (hα : θ * (ν univ).toReal / 2 ≤ 1)
    (Q : Set S) (hQ : MeasurableSet Q) :
    GD P a T w θ g x Q ≤ GD P a T w θ g y Q + ENNReal.ofReal (1 - θ * (ν univ).toReal / 2) := by
  set βν := (ν univ).toReal with hβν
  have hβ0 : 0 ≤ βν := ENNReal.toReal_nonneg
  have l1 := GD_lowb P hPm a T w θ g ν _ hT x hx Qᶜ hQ.compl
  have l2 := GD_lowb P hPm a T w θ g ν _ hT y hy Q hQ
  have hsum : GD P a T w θ g x Q + GD P a T w θ g x Qᶜ = 1 := by
    rw [measure_add_measure_compl hQ, measure_univ]
  have hνs : ν Q + ν Qᶜ = ν univ := measure_add_measure_compl hQ
  have fin : ∀ (m : Measure S) [IsFiniteMeasure m] (E : Set S), m E = ENNReal.ofReal (m E).toReal :=
    fun m _ E => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [fin (GD P a T w θ g x) Q, fin (GD P a T w θ g x) Qᶜ] at hsum
  rw [fin ν Q, fin ν Qᶜ, fin ν univ] at hνs
  rw [fin ν Qᶜ, fin (GD P a T w θ g x) Qᶜ, ← ENNReal.ofReal_mul hθ0.le,
    ← ENNReal.ofReal_mul hθ0.le,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at l1
  rw [fin ν Q, fin (GD P a T w θ g y) Q, ← ENNReal.ofReal_mul hθ0.le,
    ← ENNReal.ofReal_mul hθ0.le,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at l2
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at hsum
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) ENNReal.toReal_nonneg, ← hβν] at hνs
  rw [fin (GD P a T w θ g x) Q, fin (GD P a T w θ g y) Q,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
  exact ENNReal.ofReal_le_ofReal (over_real _ _ _ _ _ θ βν l1 l2 hsum hνs)

end B

lemma pick_T (a : Measure ℝ≥0) [IsProbabilityMeasure a] (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ≥0, a (Ioi T) ≤ ENNReal.ofReal η := by
  have h := tendsto_measure_iInter_atTop (μ := a) (s := fun n : ℕ => Ioi (n:ℝ≥0))
    (fun n => measurableSet_Ioi.nullMeasurableSet)
    (fun m n hmn => Ioi_subset_Ioi (by exact_mod_cast hmn)) ⟨0, measure_ne_top _ _⟩
  have : ⋂ n : ℕ, Ioi (n:ℝ≥0) = ∅ := by
    ext t
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge t
  rw [this, measure_empty] at h
  obtain ⟨n, hn⟩ := ((tendsto_order.1 h).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).exists
  exact ⟨n, hn.le⟩

lemma consts_B (bm T mR ε κ₀ βν : ℝ) (hbm : 0 ≤ bm) (hT : 0 ≤ T) (hmR0 : 0 ≤ mR) (hmR1 : mR ≤ 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hκ₀ : 0 < κ₀) (hβ0 : 0 < βν) (hβ1 : βν ≤ 1) :
    let θ := min (1/2) (1/(bm*(T+1)+1))
    let w := 1 - θ * mR
    0 < θ ∧ 1/2 ≤ w ∧ w ≤ 1 ∧ 0 ≤ w * (1 - ε) + θ * mR ∧ w * (1 - ε) + θ * mR < 1 ∧
      2 * (κ₀ + θ * (bm * (T+1))) < (1 - (w * (1 - ε) + θ * mR)) * (8*(κ₀+1)/ε) ∧
      0 < θ * βν / 2 ∧ θ * βν / 2 ≤ 1 := by
  intro θ w
  have hθ0 : 0 < θ := by
    simp only [θ, lt_min_iff]; constructor
    · norm_num
    · positivity
  have hθ1 : θ ≤ 1/2 := min_le_left _ _
  have hθb : θ * (bm*(T+1)) ≤ 1 := by
    have h1 : θ ≤ 1/(bm*(T+1)+1) := min_le_right _ _
    have h2 : 0 ≤ bm*(T+1) := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hθm : θ * mR ≤ 1/2 := by nlinarith
  have hw0 : 1/2 ≤ w := by simp only [w]; linarith
  have hw1 : w ≤ 1 := by simp only [w]; nlinarith
  have e1 : 1 - (w * (1 - ε) + θ * mR) = ε * w := by simp only [w]; ring
  have hβθ := mul_le_mul hθ1 hβ1 hβ0.le (by norm_num)
  refine ⟨hθ0, hw0, hw1, ?_, ?_, ?_, by positivity, by linarith⟩
  · have : 0 ≤ w * (1 - ε) := mul_nonneg (by linarith) (by linarith)
    positivity
  · nlinarith
  · rw [e1]
    have e2 : ε * w * (8 * (κ₀ + 1) / ε) = 8 * w * (κ₀ + 1) := by field_simp
    rw [e2]
    nlinarith

theorem main_HI {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (F : MarkovProcess S Ω) (V : S → ℝ)
    (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → Petite F {x | V x ≤ κ})
    (hmom : ∃ b : ℝ, 0 ≤ b ∧ ∀ x (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal (V x + b * ((t : ℝ) + 1)))
    (hdrift : ∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(F.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀)) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ Invariant F π := by
  obtain ⟨bm, hbm0, hmom'⟩ := hmom
  obtain ⟨c, ε, κ₀, hc, hε, hε1, hκ₀, hdr⟩ := hdrift
  haveI hPp : ∀ t x, IsProbabilityMeasure (F.transition t x) := F.transition_probability
  have hPm := F.transition_measurable
  have hVm : Measurable V := V_meas V hV0 (fun κ hκ => (hp κ hκ).2.1)
  have hR : 0 < 8*(κ₀+1)/ε := by positivity
  obtain ⟨⟨x1, hx1⟩, hCm, a, ha, ha0, ν, hν0, hνle⟩ := hp _ hR
  have hνu1 : ν univ ≤ 1 := by
    refine (hνle x1 hx1 univ MeasurableSet.univ).trans ?_
    simp [measure_univ]
  have hνt : ν univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hνu1
  haveI : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.2 hνt⟩
  have hβν0 : 0 < (ν univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.2 hν0).ne' hνt
  have hβν1 : (ν univ).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hνu1; simpa using this
  obtain ⟨T, hT⟩ := pick_T a ((ν univ).toReal / 4) (by positivity)
  have hmR0 : 0 ≤ (a (Iic T)).toReal := ENNReal.toReal_nonneg
  have hmR1 : (a (Iic T)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := a) (s := Iic T))
    simpa using this
  obtain ⟨hθ0, hw0, hw1, hγ0, hγ1, hRK, hα0, hα1⟩ := consts_B bm T (a (Iic T)).toReal ε κ₀
    (ν univ).toReal hbm0 T.2 hmR0 hmR1 hε hε1 hκ₀ hβν0 hβν1
  set θ := min (1/2) (1/(bm*((T:ℝ)+1)+1)) with hθ
  set w := 1 - θ * (a (Iic T)).toReal with hw
  set g : S → ℝ≥0 := fun x => Real.toNNReal (c * max (V x) κ₀) with hg
  have hgm : Measurable g := measurable_real_toNNReal.comp (by fun_prop)
  have hgv : ∀ x, ((g x : ℝ≥0) : ℝ) = c * max (V x) κ₀ := fun x =>
    Real.coe_toNNReal _ (by have := le_max_right (V x) κ₀; positivity)
  haveI hbp : ∀ x, IsProbabilityMeasure (bxD a T w θ g x) :=
    bxD_prob a T w θ g hθ0.le rfl (by linarith)
  haveI hGp : ∀ x, IsProbabilityMeasure (GD F.transition a T w θ g x) :=
    GD_prob F.transition hPm a T w θ g
  obtain ⟨μ, hμp, hμi, hμf⟩ := exists_inv_real (GD F.transition a T w θ g)
    (GD_meas F.transition hPm a T w θ g hgm) V hVm hV0 _ _ _ _ hγ0 hγ1 (by positivity) hRK hα0 hα1
    (GD_drift F.transition hPm a T w θ g V hVm hV0 bm c ε κ₀ hbm0 hε hε1 hκ₀ hmom' hdr hgv hc
      hθ0.le (by linarith) hw1)
    (fun x y hx hy Q hQ => GD_over F.transition hPm a T w θ g ν hθ0 hT x y (hνle x hx)
      (hνle y hy) hα1 Q hQ) x1
  have hmass : ∀ x, ∫⁻ t, (t : ℝ≥0∞) ∂bxD a T w θ g x =
      ENNReal.ofReal w * (g x : ℝ≥0∞) + ENNReal.ofReal θ * ∫⁻ t in Iic T, (t : ℝ≥0∞) ∂a :=
    fun x => bxD_int a T w θ g x _ measurable_coe_nnreal_ennreal
  have hM0 : ∫⁻ x, ∫⁻ t, (t : ℝ≥0∞) ∂bxD a T w θ g x ∂μ ≠ 0 := by
    apply ne_of_gt
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal w * ENNReal.ofReal (c * κ₀) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne'
        (ENNReal.ofReal_pos.2 (by positivity)).ne'
    calc (0 : ℝ≥0∞) < ENNReal.ofReal w * ENNReal.ofReal (c * κ₀) := hpos
      _ = ∫⁻ _, ENNReal.ofReal w * ENNReal.ofReal (c * κ₀) ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
          apply lintegral_mono; intro x
          dsimp only
          rw [hmass x]
          refine le_trans ?_ le_self_add
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal, hgv]
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  have hMt : ∫⁻ x, ∫⁻ t, (t : ℝ≥0∞) ∂bxD a T w θ g x ∂μ ≠ ⊤ := by
    have hVm' : Measurable (fun y => ENNReal.ofReal (V y)) := hVm.ennreal_ofReal
    have hb : ∀ x, ∫⁻ t, (t : ℝ≥0∞) ∂bxD a T w θ g x ≤
        ENNReal.ofReal c * ENNReal.ofReal (V x) + (ENNReal.ofReal (c * κ₀) + (T : ℝ≥0∞)) := by
      intro x
      rw [hmass x]
      have hw1' : ENNReal.ofReal w ≤ 1 := ENNReal.ofReal_le_one.2 hw1
      have hθ1' : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.2 (le_trans (min_le_left _ _)
        (by norm_num))
      have k1 : (g x : ℝ≥0∞) ≤ ENNReal.ofReal c * ENNReal.ofReal (V x) + ENNReal.ofReal (c * κ₀) := by
        rw [← ENNReal.ofReal_coe_nnreal, hgv, ← ENNReal.ofReal_mul hc.le,
          ← ENNReal.ofReal_add (by have := hV0 x; positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : max (V x) κ₀ ≤ V x + κ₀ := max_le (by linarith) (by linarith [hV0 x])
        nlinarith
      have k2 : ∫⁻ t in Iic T, (t : ℝ≥0∞) ∂a ≤ (T : ℝ≥0∞) := by
        calc ∫⁻ t in Iic T, (t : ℝ≥0∞) ∂a ≤ ∫⁻ t in Iic T, (T : ℝ≥0∞) ∂a :=
              setLIntegral_mono measurable_const (fun t ht => by exact_mod_cast ht)
          _ = (T : ℝ≥0∞) * a (Iic T) := setLIntegral_const _ _
          _ ≤ (T : ℝ≥0∞) * 1 := by gcongr; exact prob_le_one
          _ = _ := mul_one _
      calc ENNReal.ofReal w * (g x : ℝ≥0∞) + ENNReal.ofReal θ * ∫⁻ t in Iic T, (t : ℝ≥0∞) ∂a
          ≤ 1 * (ENNReal.ofReal c * ENNReal.ofReal (V x) + ENNReal.ofReal (c * κ₀))
            + 1 * (T : ℝ≥0∞) := by gcongr
        _ = _ := by ring
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hVm', lintegral_const,
      measure_univ, mul_one]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμf,
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩⟩
  exact cycle F.transition hPm (fun s t x B hB => F.semigroup s t x B hB) (bxD a T w θ g)
    (bxD_meas a T w θ g hgm) μ hμi hM0 hMt

end BQ3_HI

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open BramsonQueueing.Fluid

theorem solution {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (p : MarkovProcess S Ω) (μ : Measure Ω) (hμ : ∀ x, p.law x = μ)
    (V : S → ℝ) (hV0 : ∀ x, 0 ≤ V x)
    (hp : ∀ κ : ℝ, 0 < κ → Petite p {x | V x ≤ κ})
    (hmom : (∃ b : ℝ, 0 ≤ b ∧ ∀ x (t : ℝ≥0),
      ∫⁻ y, ENNReal.ofReal (V y) ∂(p.transition t x) ≤ ENNReal.ofReal (V x + b * ((t : ℝ) + 1))))
    (hdrift : (∃ c ε κ₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ 0 < κ₀ ∧ ∀ x (t : ℝ≥0),
      c * max (V x) κ₀ ≤ (t : ℝ) → (t : ℝ) ≤ 2 * (c * max (V x) κ₀) →
      ∫⁻ y, ENNReal.ofReal (V y) ∂(p.transition t x) ≤ ENNReal.ofReal ((1 - ε) * max (V x) κ₀))) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ Invariant p π :=
  BQ3_HI.main_HI p V hV0 hp hmom hdrift
