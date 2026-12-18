-- Prove2me | solution 1 for UnivCQCoding.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:39:01.275585+00:00
-- url     : https://prove2.me/submissions/4d5149a0-afd0-4e11-989a-e19c671eb8d5

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_22.hex_51.Def_UnivCQCoding_PhaseQubit

open Matrix
open scoped ComplexOrder

open UnivCQCoding

section PJsec
open Complex Metric Real InnerProductSpace
open scoped ComplexConjugate

namespace L4PJ

/-! ## Poisson–Jensen inequality for polynomials on the unit disk -/

lemma pk_nonneg {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ = 1) : 0 ≤ poissonKernel 0 w z := by
  rw [poissonKernel_def]
  simp only [sub_zero]
  apply div_nonneg _ (sq_nonneg _)
  rw [hz]
  nlinarith [norm_nonneg w]

lemma pk_le {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ = 1) :
    poissonKernel 0 w z ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
  have h := re_herglotzRieszKernel_le (R := 1) (c := 0) (z := z) (w := w)
    (by simpa using hz) (by simpa using hw)
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simpa [herglotzRieszKernel_def] using h

lemma pk_avg_one {w : ℂ} (hw : ‖w‖ < 1) : circleAverage (poissonKernel 0 w) 0 1 = 1 := by
  have h := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
    (f := fun _ : ℂ => (1 : ℝ)) (c := 0) (R := 1) (w := w)
    (fun x _ => harmonicAt_const 1) (by simpa using hw)
  have e : (poissonKernel 0 w • fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 w := by
    funext z; simp
  rw [e] at h
  exact h

lemma pk_continuousOn {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (poissonKernel 0 w) (sphere (0 : ℂ) |1|) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact Complex.continuous_re.comp_continuousOn
    (continuousOn_herglotzRieszKernel_sphere (by simpa using hw))

lemma norm_one_sub_conj_mul_eq {α z : ℂ} (hz : ‖z‖ = 1) : ‖1 - conj α * z‖ = ‖z - α‖ := by
  have hzz : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  calc ‖1 - conj α * z‖ = ‖(conj z - conj α) * z‖ := by rw [sub_mul, hzz]
    _ = ‖conj (z - α)‖ * ‖z‖ := by rw [norm_mul, map_sub]
    _ = ‖z - α‖ := by rw [Complex.norm_conj, hz, mul_one]

lemma norm_sub_le_norm_one_sub {α w : ℂ} (hα : ‖α‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖w - α‖ ≤ ‖1 - conj α * w‖ := by
  have h1 : ‖w - α‖ ^ 2 ≤ ‖1 - conj α * w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have ha : α.re ^ 2 + α.im ^ 2 ≤ 1 := by
      have := Complex.sq_norm α; rw [Complex.normSq_apply] at this; nlinarith [norm_nonneg α]
    have hw2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have := Complex.sq_norm w; rw [Complex.normSq_apply] at this; nlinarith [norm_nonneg w]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hw2)]
  nlinarith [h1, norm_nonneg (w - α), norm_nonneg (1 - conj α * w)]

lemma pj_root {w α : ℂ} (hw : ‖w‖ < 1) (hwα : w ≠ α) :
    Real.log ‖w - α‖ ≤ circleAverage (poissonKernel 0 w • fun z => Real.log ‖z - α‖) 0 1 := by
  rcases lt_trichotomy ‖α‖ 1 with hα | hα | hα
  · -- root inside: compare with the harmonic function `log ‖1 - conj α z‖`
    have hharm : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖1 - conj α * z‖)
        (closedBall (0 : ℂ) 1) := by
      intro z hz
      apply AnalyticAt.harmonicAt_log_norm (by fun_prop)
      intro h0
      have hz1 : ‖z‖ ≤ 1 := by simpa using hz
      have : ‖conj α * z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg z, norm_nonneg α]
      rw [sub_eq_zero] at h0
      rw [← h0] at this
      simp at this
    have hP := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hharm
      (w := w) (by simpa using hw)
    have hcongr : circleAverage (poissonKernel 0 w • fun z => Real.log ‖z - α‖) 0 1 =
        circleAverage (poissonKernel 0 w • fun z => Real.log ‖1 - conj α * z‖) 0 1 := by
      apply circleAverage_congr_sphere
      intro z hz
      have hz1 : ‖z‖ = 1 := by simpa using hz
      show poissonKernel 0 w z * Real.log ‖z - α‖ = poissonKernel 0 w z * Real.log ‖1 - conj α * z‖
      rw [norm_one_sub_conj_mul_eq hz1]
    rw [hcongr, hP]
    apply Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hwα))
    exact norm_sub_le_norm_one_sub hα.le hw.le
  · -- root on the circle: Mathlib's Poisson formula for `log ‖· - ρ‖`
    have h := circleAverage_re_herglotzRieszKernel_mul_log (c := 0) (R := 1) (w := w) (ρ := α)
      (by simpa using hα) (by simpa using hw)
    apply le_of_eq
    rw [← h]
    apply circleAverage_congr_sphere
    intro z _
    simp [poissonKernel_eq_re_herglotzRieszKernel]
  · -- root outside: `log ‖· - α‖` is harmonic near the closed disk
    have hharm : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖z - α‖)
        (closedBall (0 : ℂ) 1) := by
      intro z hz
      apply AnalyticAt.harmonicAt_log_norm (by fun_prop)
      intro h0
      rw [sub_eq_zero] at h0
      have hz1 : ‖z‖ ≤ 1 := by simpa using hz
      rw [h0] at hz1
      linarith
    have hP := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hharm
      (w := w) (by simpa using hw)
    rw [hP]

lemma circleIntegrable_pk_smul {w : ℂ} (hw : ‖w‖ < 1) {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1) :
    CircleIntegrable (poissonKernel 0 w • g) 0 1 :=
  hg.continuousOn_smul (pk_continuousOn hw)

lemma circleIntegrable_log_prod (a : ℂ) (s : Multiset ℂ) :
    CircleIntegrable (fun z => Real.log ‖a * (s.map fun α => z - α).prod‖) 0 1 := by
  apply MeromorphicOn.circleIntegrable_log_norm
  intro z _
  apply AnalyticAt.meromorphicAt
  apply analyticAt_const.mul
  induction s using Multiset.induction_on with
  | empty => simpa using analyticAt_const
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (analyticAt_id.sub analyticAt_const).mul ih

lemma pj_prod (a : ℂ) (ha : a ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) :
    ∀ s : Multiset ℂ, w ∉ s →
      Real.log ‖a * (s.map fun α => w - α).prod‖ ≤
        circleAverage (poissonKernel 0 w • fun z => Real.log ‖a * (s.map fun α => z - α).prod‖) 0 1 := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
    have e : (poissonKernel 0 w • fun _ : ℂ => Real.log ‖a‖) = Real.log ‖a‖ • poissonKernel 0 w := by
      funext z; simp [mul_comm]
    rw [e, circleAverage_smul, pk_avg_one hw, smul_eq_mul, mul_one]
  | cons α s ih =>
    intro hws
    have hwα : w ≠ α := fun h => hws (h ▸ Multiset.mem_cons_self _ _)
    have hws' : w ∉ s := fun h => hws (Multiset.mem_cons_of_mem h)
    have ih' := ih hws'
    have hroot := pj_root hw hwα
    have hfw : a * (s.map fun β => w - β).prod ≠ 0 := by
      apply mul_ne_zero ha
      apply Multiset.prod_ne_zero
      simp only [Multiset.mem_map, not_exists, not_and]
      intro β hβ h0
      rw [sub_eq_zero] at h0
      exact hws' (h0 ▸ hβ)
    have hsplit : ∀ z, a * ((α ::ₘ s).map fun β => z - β).prod =
        (z - α) * (a * (s.map fun β => z - β).prod) := by
      intro z; simp only [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [hsplit w, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwα))
      (norm_ne_zero_iff.mpr hfw)]
    -- the average splits off the finitely many roots
    have hcongr : circleAverage (poissonKernel 0 w • fun z =>
          Real.log ‖a * ((α ::ₘ s).map fun β => z - β).prod‖) 0 1 =
        circleAverage ((poissonKernel 0 w • fun z => Real.log ‖z - α‖) +
          (poissonKernel 0 w • fun z => Real.log ‖a * (s.map fun β => z - β).prod‖)) 0 1 := by
      apply circleAverage_congr_codiscreteWithin _ one_ne_zero
      apply Filter.mem_of_superset (compl_finite_mem_codiscreteWithin
        (s := sphere (0 : ℂ) |1|) ((α ::ₘ s).toFinset.finite_toSet))
      intro z hz
      simp only [Set.mem_compl_iff, Finset.mem_coe, Multiset.mem_toFinset] at hz
      have hzα : z ≠ α := fun h => hz (h ▸ Multiset.mem_cons_self _ _)
      have hfz : a * (s.map fun β => z - β).prod ≠ 0 := by
        apply mul_ne_zero ha
        apply Multiset.prod_ne_zero
        simp only [Multiset.mem_map, not_exists, not_and]
        intro β hβ h0
        rw [sub_eq_zero] at h0
        exact hz (h0 ▸ Multiset.mem_cons_of_mem hβ)
      show poissonKernel 0 w z * Real.log ‖a * ((α ::ₘ s).map fun β => z - β).prod‖ =
        poissonKernel 0 w z * Real.log ‖z - α‖ +
          poissonKernel 0 w z * Real.log ‖a * (s.map fun β => z - β).prod‖
      rw [hsplit z, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzα))
        (norm_ne_zero_iff.mpr hfz)]
      ring
    rw [hcongr, circleAverage_add (circleIntegrable_pk_smul hw (circleIntegrable_log_norm_sub_const 1))
      (circleIntegrable_pk_smul hw (circleIntegrable_log_prod a s))]
    linarith

/-- Poisson–Jensen inequality for a nonzero polynomial at a point of the open unit disk where it
does not vanish. -/
lemma pj_poly (Q : Polynomial ℂ) (hQ : Q ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) (hQw : Q.eval w ≠ 0) :
    Real.log ‖Q.eval w‖ ≤ circleAverage (poissonKernel 0 w • fun z => Real.log ‖Q.eval z‖) 0 1 := by
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := Q))
  have heval : ∀ z, Q.eval z = Q.leadingCoeff * (Q.roots.map fun α => z - α).prod := by
    intro z
    conv_lhs => rw [← hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
    simp [Multiset.map_map]
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hwr : w ∉ Q.roots := by
    intro h
    exact hQw ((Polynomial.mem_roots hQ).mp h)
  have h := pj_prod Q.leadingCoeff hlc hw Q.roots hwr
  simp only [← heval] at h
  exact h

/-! ## Smallness inside the disk from smallness on most of the circle -/

open MeasureTheory in
lemma small_interior (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (hQ1 : ∀ θ : ℝ, ‖Q.eval (circleMap 0 1 θ)‖ ≤ 1) (L : ℝ) (hL : 0 ≤ L)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hgood : ∀ θ, θ ∉ B → ‖Q.eval (circleMap 0 1 θ)‖ ≤ Real.exp (-L)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖Q.eval w‖ ≤ Real.exp (-L * (1 - (1 + ‖w‖) / (1 - ‖w‖) *
      (volume (B ∩ Set.Ioc 0 (2 * π))).toReal / (2 * π))) := by
  by_cases hQw : Q.eval w = 0
  · rw [hQw, norm_zero]; exact (Real.exp_pos _).le
  have hpj := pj_poly Q hQ hw hQw
  set κ := (1 + ‖w‖) / (1 - ‖w‖) with hκ
  set P : ℝ → ℝ := fun θ => poissonKernel 0 w (circleMap 0 1 θ) with hPdef
  have hP0 : ∀ θ, 0 ≤ P θ := fun θ => pk_nonneg hw (by simp)
  have hPle : ∀ θ, P θ ≤ κ := fun θ => pk_le hw (by simp)
  have hPcont : Continuous P := by
    have := pk_continuousOn hw
    exact this.comp_continuous (continuous_circleMap 0 1) (fun θ => by simp)
  -- the integrals
  have hF : IntervalIntegrable (fun θ => P θ * Real.log ‖Q.eval (circleMap 0 1 θ)‖) volume 0 (2 * π) := by
    have h := circleIntegrable_pk_smul hw
      ((analyticOnNhd_id.aeval_polynomial Q).meromorphicOn.circleIntegrable_log_norm (c := 0) (R := 1))
    simpa [CircleIntegrable, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h
  set G : ℝ → ℝ := fun θ => -L * P θ + L * B.indicator P θ with hGdef
  have hPint : IntervalIntegrable P volume 0 (2 * π) := hPcont.intervalIntegrable _ _
  have hIint : IntervalIntegrable (B.indicator P) volume 0 (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact (hPcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hB
  have hGint : IntervalIntegrable G volume 0 (2 * π) :=
    (hPint.const_mul (-L)).add (hIint.const_mul L)
  -- pointwise bound off the (countably many) zeros on the circle
  have hzeros : (circleMap 0 1 ⁻¹' {z | Q.eval z = 0}).Countable := by
    apply Set.Countable.preimage_circleMap _ 0 one_ne_zero
    apply Set.Finite.countable
    have : {z | Q.eval z = 0} = (Q.roots.toFinset : Set ℂ) := by
      ext z; simp [Polynomial.mem_roots hQ]
    rw [this]; exact Finset.finite_toSet _
  have hae : ∀ᵐ θ ∂volume, P θ * Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤ G θ := by
    filter_upwards [hzeros.measure_zero volume |> measure_eq_zero_iff_ae_notMem.mp] with θ hθ
    have hne : Q.eval (circleMap 0 1 θ) ≠ 0 := by simpa using hθ
    have hpos : 0 < ‖Q.eval (circleMap 0 1 θ)‖ := norm_pos_iff.mpr hne
    by_cases hθB : θ ∈ B
    · have : G θ = 0 := by simp [hGdef, Set.indicator_of_mem hθB]
      rw [this]
      apply mul_nonpos_of_nonneg_of_nonpos (hP0 θ)
      exact Real.log_nonpos hpos.le (hQ1 θ)
    · have : G θ = -L * P θ := by simp [hGdef, Set.indicator_of_notMem hθB]
      rw [this]
      have hlog : Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤ -L := by
        calc Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤ Real.log (Real.exp (-L)) :=
              Real.log_le_log hpos (hgood θ hθB)
          _ = -L := Real.log_exp _
      nlinarith [hP0 θ]
  have hmono : ∫ θ in (0 : ℝ)..2 * π, P θ * Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, G θ :=
    intervalIntegral.integral_mono_ae (by positivity) hF hGint hae
  have hPtot : ∫ θ in (0 : ℝ)..2 * π, P θ = 2 * π := by
    have h := pk_avg_one hw
    rw [circleAverage_def] at h
    have h2 : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P θ = 1 := by simpa [hPdef] using h
    field_simp at h2
    linarith
  have hBint : ∫ θ in (0 : ℝ)..2 * π, B.indicator P θ ≤ κ * (volume (B ∩ Set.Ioc 0 (2 * π))).toReal := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_indicator hB,
      Measure.restrict_restrict hB]
    have hfin : volume (B ∩ Set.Ioc 0 (2 * π)) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Ioc_lt_top
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := P) hfin
      (C := κ) (fun θ _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hP0 θ)]; exact hPle θ)
    calc ∫ θ in B ∩ Set.Ioc 0 (2 * π), P θ ≤ ‖∫ θ in B ∩ Set.Ioc 0 (2 * π), P θ‖ := le_norm_self _
      _ ≤ κ * (volume (B ∩ Set.Ioc 0 (2 * π))).toReal := this
  have hGval : ∫ θ in (0 : ℝ)..2 * π, G θ =
      -L * (2 * π) + L * ∫ θ in (0 : ℝ)..2 * π, B.indicator P θ := by
    rw [hGdef, intervalIntegral.integral_add (hPint.const_mul _) (hIint.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hPtot]
  have havg : circleAverage (poissonKernel 0 w • fun z => Real.log ‖Q.eval z‖) 0 1 ≤
      -L * (1 - κ * (volume (B ∩ Set.Ioc 0 (2 * π))).toReal / (2 * π)) := by
    rw [circleAverage_def]
    have hpi : 0 < 2 * π := by positivity
    have e : (∫ θ in (0 : ℝ)..2 * π, (poissonKernel 0 w • fun z => Real.log ‖Q.eval z‖)
        (circleMap 0 1 θ)) = ∫ θ in (0 : ℝ)..2 * π, P θ * Real.log ‖Q.eval (circleMap 0 1 θ)‖ := by
      rfl
    rw [smul_eq_mul, e]
    have h1 := hmono.trans_eq hGval
    have h2 : -L * (2 * π) + L * ∫ θ in (0 : ℝ)..2 * π, B.indicator P θ ≤
        -L * (2 * π) + L * (κ * (volume (B ∩ Set.Ioc 0 (2 * π))).toReal) :=
      by nlinarith [hBint]
    rw [inv_mul_le_iff₀ hpi]
    have e2 : 2 * π * (-L * (1 - κ * (volume (B ∩ Set.Ioc 0 (2 * π))).toReal / (2 * π))) =
        -L * (2 * π) + L * (κ * (volume (B ∩ Set.Ioc 0 (2 * π))).toReal) := by
      field_simp; ring
    rw [e2]
    linarith
  calc ‖Q.eval w‖ = Real.exp (Real.log ‖Q.eval w‖) := (Real.exp_log (norm_pos_iff.mpr hQw)).symm
    _ ≤ Real.exp (-L * (1 - κ * (volume (B ∩ Set.Ioc 0 (2 * π))).toReal / (2 * π))) :=
        Real.exp_le_exp.mpr (hpj.trans havg)

/-! ## From the circle of radius `r` back to the unit circle -/

lemma maxmod_reflect (Q : Polynomial ℂ) (N : ℕ) (hN : Q.natDegree ≤ N) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (C : ℝ) (hC : ∀ w : ℂ, ‖w‖ = r → ‖Q.eval w‖ ≤ C) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Q.eval z‖ ≤ C / r ^ N := by
  set R := Q.reflect N with hRdef
  have key : ∀ u : ℂ, u ≠ 0 → R.eval u = Q.eval u⁻¹ * u ^ N := by
    intro u hu
    have hu' : u⁻¹ ≠ 0 := inv_ne_zero hu
    let _ : Invertible u⁻¹ := invertibleOfNonzero hu'
    have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ N Q hN
    rw [invOf_eq_inv, inv_inv] at h
    simp only [Polynomial.eval₂_id] at h
    have : R.eval u * u⁻¹ ^ N * u ^ N = Q.eval u⁻¹ * u ^ N := by rw [h]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, mul_one] at this
    exact this
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hrinv : 0 < 1 / r := by positivity
  have hmax : ‖R.eval z⁻¹‖ ≤ C / r ^ N := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (1 / r))
      isBounded_ball (R.differentiable.diffContOnCl)
    · intro u hu
      rw [frontier_ball (0 : ℂ) hrinv.ne'] at hu
      have hu1 : ‖u‖ = 1 / r := by simpa using hu
      have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; linarith
      rw [key u hu0, norm_mul, norm_pow, hu1]
      have h1 : ‖u⁻¹‖ = r := by rw [norm_inv, hu1]; field_simp
      have h2 := hC u⁻¹ h1
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    · rw [closure_ball (0 : ℂ) hrinv.ne']
      simp only [mem_closedBall, dist_zero_right, norm_inv, hz]
      rw [inv_one]
      rw [le_div_iff₀ hr0]; linarith
  have := key z⁻¹ (inv_ne_zero hz0)
  rw [inv_inv] at this
  have hzN : ‖z⁻¹ ^ N‖ = 1 := by rw [norm_pow, norm_inv, hz]; simp
  calc ‖Q.eval z‖ = ‖Q.eval z * z⁻¹ ^ N‖ := by rw [norm_mul, hzN, mul_one]
    _ = ‖R.eval z⁻¹‖ := by rw [this]
    _ ≤ C / r ^ N := hmax

end L4PJ

end PJsec

section PBsec
open scoped ComplexConjugate

namespace L4B

/-- Number of ones of a binary string. -/
def wt {n : ℕ} (k : Fin n → Fin 2) : ℕ := ∑ i, (k i).val

lemma wt_le {n : ℕ} (k : Fin n → Fin 2) : wt k ≤ n := by
  unfold wt
  calc ∑ i, (k i).val ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum (fun i _ => Nat.lt_succ_iff.mp (k i).isLt)
    _ = n := by simp

lemma phaseVec_eq (p θ : ℝ) (b : Bool) (a : Fin 2) :
    phaseVec p θ b a = Complex.exp (θ * Complex.I) ^ a.val * phaseVec p 0 b a := by
  fin_cases a <;> simp [phaseVec] <;> ring

lemma phaseChannel_eq (p θ : ℝ) (b : Bool) (a a' : Fin 2) :
    phaseChannel p θ b a a' = Complex.exp (θ * Complex.I) ^ a.val *
      conj (Complex.exp (θ * Complex.I)) ^ a'.val * phaseChannel p 0 b a a' := by
  simp only [phaseChannel, vecMulVec_apply, Pi.star_apply]
  rw [phaseVec_eq p θ b a, phaseVec_eq p θ b a']
  simp only [star_mul', star_pow, Complex.star_def]
  ring

lemma chanOut_eq (p θ : ℝ) {n : ℕ} (x : Fin n → Bool) (k j : Fin n → Fin 2) :
    chanOut (phaseChannel p θ) x k j = Complex.exp (θ * Complex.I) ^ wt k *
      conj (Complex.exp (θ * Complex.I)) ^ wt j * chanOut (phaseChannel p 0) x k j := by
  simp only [chanOut, prodOp]
  rw [Finset.prod_congr rfl (fun i _ => phaseChannel_eq p θ (x i) (k i) (j i))]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]
  rfl

lemma trace_eq (p θ : ℝ) {n : ℕ} (x : Fin n → Bool)
    (Λ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (Λ * chanOut (phaseChannel p θ) x).trace = ∑ k, ∑ j,
      Λ k j * chanOut (phaseChannel p 0) x j k *
        (Complex.exp (θ * Complex.I) ^ wt j * conj (Complex.exp (θ * Complex.I)) ^ wt k) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  rw [chanOut_eq p θ]
  ring

/-- The polynomial whose modulus on the unit circle is the error probability. -/
noncomputable def polyQ (p : ℝ) {n M : ℕ} (word : Fin M → Fin n → Bool)
    (dec : Fin M → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Polynomial ℂ :=
  Polynomial.X ^ n - Polynomial.C (1 / (2 * (M : ℂ))) * ∑ m, ∑ k, ∑ j,
    (Polynomial.C (dec m k j * chanOut (phaseChannel p 0) (word m) j k) *
        Polynomial.X ^ (n - wt k + wt j) +
      Polynomial.C (conj (dec m k j * chanOut (phaseChannel p 0) (word m) j k)) *
        Polynomial.X ^ (n - wt j + wt k))

lemma polyQ_natDegree (p : ℝ) {n M : ℕ} (word : Fin M → Fin n → Bool)
    (dec : Fin M → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (polyQ p word dec).natDegree ≤ 2 * n := by
  unfold polyQ
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · rw [Polynomial.natDegree_X_pow]; omega
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_sum_le_of_forall_le; intro m _
    apply Polynomial.natDegree_sum_le_of_forall_le; intro k _
    apply Polynomial.natDegree_sum_le_of_forall_le; intro j _
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      have := wt_le j; omega
    · apply (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      have := wt_le k; omega

lemma pow_conj_eq {z : ℂ} (hz : conj z * z = 1) {n a b : ℕ} (ha : a ≤ n) :
    z ^ n * (z ^ b * conj z ^ a) = z ^ (n - a + b) := by
  have h1 : z ^ n = z ^ (n - a) * z ^ a := by rw [← pow_add, Nat.sub_add_cancel ha]
  rw [h1, pow_add]
  have h2 : z ^ a * conj z ^ a = 1 := by rw [← mul_pow, mul_comm, hz, one_pow]
  calc z ^ (n - a) * z ^ a * (z ^ b * conj z ^ a) = z ^ (n - a) * z ^ b * (z ^ a * conj z ^ a) := by
        ring
    _ = z ^ (n - a) * z ^ b := by rw [h2, mul_one]

lemma polyQ_eval (p θ : ℝ) {n M : ℕ} (word : Fin M → Fin n → Bool)
    (dec : Fin M → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (polyQ p word dec).eval (Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) ^ n * (errProb (phaseChannel p θ) word dec : ℂ) := by
  set z := Complex.exp (θ * Complex.I) with hzdef
  have hz : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hzdef, Complex.norm_exp_ofReal_mul_I]
    simp
  unfold polyQ errProb
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_finset_sum, Polynomial.eval_add]
  push_cast
  simp only [Complex.re_eq_add_conj, trace_eq p θ]
  -- rewrite each monomial
  have hmon : ∀ (m : Fin M) (k j : Fin n → Fin 2),
      dec m k j * chanOut (phaseChannel p 0) (word m) j k * z ^ (n - wt k + wt j) +
        conj (dec m k j * chanOut (phaseChannel p 0) (word m) j k) * z ^ (n - wt j + wt k) =
      z ^ n * (dec m k j * chanOut (phaseChannel p 0) (word m) j k * (z ^ wt j * conj z ^ wt k) +
        conj (dec m k j * chanOut (phaseChannel p 0) (word m) j k * (z ^ wt j * conj z ^ wt k))) := by
    intro m k j
    rw [← pow_conj_eq hz (wt_le k), ← pow_conj_eq hz (wt_le j)]
    simp only [map_mul, map_pow, Complex.conj_conj]
    ring
  simp only [hmon]
  rw [← hzdef]
  have hE : ∀ m : Fin M, ∑ k, ∑ j, z ^ n *
      (dec m k j * chanOut (phaseChannel p 0) (word m) j k * (z ^ wt j * conj z ^ wt k) +
        conj (dec m k j * chanOut (phaseChannel p 0) (word m) j k * (z ^ wt j * conj z ^ wt k))) =
      z ^ n * ((∑ k, ∑ j, dec m k j * chanOut (phaseChannel p 0) (word m) j k *
          (z ^ wt j * conj z ^ wt k)) +
        conj (∑ k, ∑ j, dec m k j * chanOut (phaseChannel p 0) (word m) j k *
          (z ^ wt j * conj z ^ wt k))) := by
    intro m
    simp only [map_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hE' : ∀ m : Fin M, ∑ k, ∑ j,
      conj (dec m k j * chanOut (phaseChannel p 0) (word m) j k * (z ^ wt j * conj z ^ wt k)) =
      conj (∑ k, ∑ j, dec m k j * chanOut (phaseChannel p 0) (word m) j k *
          (z ^ wt j * conj z ^ wt k)) := by
    intro m
    simp only [map_sum]
  simp only [hE, hE']
  rw [← Finset.mul_sum, ← Finset.sum_div]
  ring

/-! ## The error probability lies in `[0, 1]` -/

/-- The product state vector `Ψ_x(k) = ∏ᵢ v_{xᵢ}(kᵢ)`. -/
noncomputable def psi (p θ : ℝ) {n : ℕ} (x : Fin n → Bool) : (Fin n → Fin 2) → ℂ :=
  fun k => ∏ i, phaseVec p θ (x i) (k i)

lemma chanOut_eq_vecMulVec (p θ : ℝ) {n : ℕ} (x : Fin n → Bool) :
    chanOut (phaseChannel p θ) x = vecMulVec (psi p θ x) (star (psi p θ x)) := by
  ext k j
  simp only [chanOut, prodOp, phaseChannel, vecMulVec_apply, Pi.star_apply, psi]
  rw [Finset.prod_mul_distrib, star_prod]

lemma trace_vecMulVec {N : Type*} [Fintype N] (Λ : Matrix N N ℂ) (v : N → ℂ) :
    (Λ * vecMulVec v (star v)).trace = star v ⬝ᵥ (Λ *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma phaseVec_normSq (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    ∑ a, star (phaseVec p θ b a) * phaseVec p θ b a = 1 := by
  rw [Fin.sum_univ_two]
  simp only [phaseVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h1 : star ((Real.sqrt (1 - p) : ℂ)) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by linarith)]
  have h2 : star ((if b then (1 : ℂ) else -1) * Complex.exp (θ * Complex.I) * (Real.sqrt p : ℂ)) *
      ((if b then (1 : ℂ) else -1) * Complex.exp (θ * Complex.I) * (Real.sqrt p : ℂ)) =
      (p : ℂ) := by
    rw [Complex.star_def, map_mul, map_mul, Complex.conj_ofReal]
    have he : conj (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    have hs : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    have hb : conj (if b then (1 : ℂ) else -1) * (if b then (1 : ℂ) else -1) = 1 := by
      split_ifs <;> simp
    calc conj (if b then (1 : ℂ) else -1) * conj (Complex.exp (θ * Complex.I)) * (Real.sqrt p : ℂ) *
          ((if b then (1 : ℂ) else -1) * Complex.exp (θ * Complex.I) * (Real.sqrt p : ℂ))
        = (conj (if b then (1 : ℂ) else -1) * (if b then (1 : ℂ) else -1)) *
            (conj (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I)) *
            ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) := by ring
      _ = (p : ℂ) := by rw [hb, he, hs]; ring
  rw [h1, h2]; push_cast; ring

lemma psi_normSq (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (x : Fin n → Bool) :
    star (psi p θ x) ⬝ᵥ psi p θ x = 1 := by
  simp only [dotProduct, Pi.star_apply, psi, star_prod]
  rw [show (∑ k : Fin n → Fin 2, (∏ i, star (phaseVec p θ (x i) (k i))) *
      ∏ i, phaseVec p θ (x i) (k i)) =
      ∑ k : Fin n → Fin 2, ∏ i, (star (phaseVec p θ (x i) (k i)) * phaseVec p θ (x i) (k i)) by
    apply Finset.sum_congr rfl; intro k _; rw [Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum (fun i a => star (phaseVec p θ (x i) a) * phaseVec p θ (x i) a)]
  rw [Finset.prod_congr rfl (fun i _ => phaseVec_normSq p θ hp0 hp1 (x i))]
  simp

lemma errProb_bounds (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n M : ℕ}
    (word : Fin M → Fin n → Bool) (dec : Fin M → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hdec : IsPOVM dec) :
    0 ≤ errProb (phaseChannel p θ) word dec ∧ errProb (phaseChannel p θ) word dec ≤ 1 := by
  obtain ⟨hpsd, hsum⟩ := hdec
  have hval : ∀ m m', ((dec m' * chanOut (phaseChannel p θ) (word m)).trace).re =
      (star (psi p θ (word m)) ⬝ᵥ (dec m' *ᵥ psi p θ (word m))).re := by
    intro m m'; rw [chanOut_eq_vecMulVec, trace_vecMulVec]
  have hnn : ∀ m m', 0 ≤ ((dec m' * chanOut (phaseChannel p θ) (word m)).trace).re := by
    intro m m'
    rw [hval]
    have := (hpsd m').dotProduct_mulVec_nonneg (psi p θ (word m))
    exact (Complex.nonneg_iff.mp this).1
  have hle : ∀ m, ((dec m * chanOut (phaseChannel p θ) (word m)).trace).re ≤ 1 := by
    intro m
    have htot : ∑ m', ((dec m' * chanOut (phaseChannel p θ) (word m)).trace).re = 1 := by
      simp only [hval]
      rw [← Complex.re_sum]
      simp only [← dotProduct_sum, ← Matrix.sum_mulVec]
      rw [hsum, Matrix.one_mulVec, psi_normSq p θ hp0 hp1]
      simp
    rw [← htot]
    exact Finset.single_le_sum (f := fun m' => ((dec m' * chanOut (phaseChannel p θ) (word m)).trace).re)
      (fun m' _ => hnn m m') (Finset.mem_univ m)
  unfold errProb
  have hS0 : 0 ≤ ∑ m, ((dec m * chanOut (phaseChannel p θ) (word m)).trace).re :=
    Finset.sum_nonneg (fun m _ => hnn m m)
  have hS1 : ∑ m, ((dec m * chanOut (phaseChannel p θ) (word m)).trace).re ≤ M := by
    calc ∑ m, ((dec m * chanOut (phaseChannel p θ) (word m)).trace).re ≤ ∑ _m : Fin M, (1 : ℝ) :=
          Finset.sum_le_sum (fun m _ => hle m)
      _ = M := by simp
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    constructor
    · rw [sub_nonneg, one_div, inv_mul_le_iff₀ hMpos]; linarith
    · have : 0 ≤ 1 / (M : ℝ) * ∑ m, ((dec m * chanOut (phaseChannel p θ) (word m)).trace).re :=
        mul_nonneg (by positivity) hS0
      linarith

end L4B

end PBsec

namespace L4Main

open MeasureTheory Filter Topology

lemma errExp_anti {n : ℕ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : errExp n ε₂ ≤ errExp n ε₁ := by
  unfold errExp
  by_cases h2 : ε₂ ≤ 0
  · have h1 : ε₁ ≤ 0 := h.trans h2
    simp [h1, h2]
  · by_cases h1 : ε₁ ≤ 0
    · simp [h1]
    · simp only [h1, h2, if_false]
      apply EReal.coe_le_coe_iff.mpr
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have := Real.log_le_log (lt_of_not_ge h1) h
      linarith

lemma errExp_nonneg {n : ℕ} {ε : ℝ} (h : ε ≤ 1) : 0 ≤ errExp n ε := by
  unfold errExp
  split_ifs with h0
  · exact le_top
  · apply EReal.coe_nonneg.mpr
    apply div_nonneg _ (Nat.cast_nonneg n)
    linarith [Real.log_nonpos (le_of_not_ge h0) h]

lemma errExp_lower {n : ℕ} {ε U : ℝ} (h : ε ≤ U) :
    ((-Real.log U / n : ℝ) : EReal) ≤ errExp n ε := by
  unfold errExp
  split_ifs with h0
  · exact le_top
  · apply EReal.coe_le_coe_iff.mpr
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have := Real.log_le_log (lt_of_not_ge h0) h
    linarith

lemma errExp_upper {n : ℕ} {ε γ : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (h : (γ : EReal) < errExp n ε) :
    ε ≤ Real.exp (-(n * γ)) := by
  unfold errExp at h
  split_ifs at h with h0
  · have : ε = 0 := le_antisymm h0 hε
    rw [this]; exact (Real.exp_pos _).le
  · have h' : γ < -Real.log ε / n := EReal.coe_lt_coe_iff.mp h
    have hεpos : 0 < ε := lt_of_not_ge h0
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp at h'; linarith
    · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [lt_div_iff₀ hnpos] at h'
      have : Real.log ε < -(n * γ) := by linarith
      calc ε = Real.exp (Real.log ε) := (Real.exp_log hεpos).symm
        _ ≤ Real.exp (-(n * γ)) := Real.exp_le_exp.mpr this.le

theorem main (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (M : ℕ → ℕ) (word : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (dec : (n : ℕ) → Fin (M n) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hdec : ∀ n, IsPOVM (dec n)) :
    (⨅ θ : Set.Icc (0 : ℝ) (2 * Real.pi),
        Filter.liminf (fun n => errExp n (errProb (phaseChannel p θ) (word n) (dec n)))
          Filter.atTop) =
      Filter.liminf (fun n => errExp n
        (⨆ θ : Set.Icc (0 : ℝ) (2 * Real.pi),
          errProb (phaseChannel p θ) (word n) (dec n))) Filter.atTop := by
  set f : ℕ → ℝ → ℝ := fun n θ => errProb (phaseChannel p θ) (word n) (dec n) with hfdef
  have hp0' : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := by linarith
  have hf01 : ∀ n θ, 0 ≤ f n θ ∧ f n θ ≤ 1 :=
    fun n θ => L4B.errProb_bounds p θ hp0' hp1' (word n) (dec n) (hdec n)
  set Q : ℕ → Polynomial ℂ := fun n => L4B.polyQ p (word n) (dec n) with hQdef
  have hQf : ∀ n θ, ‖(Q n).eval (circleMap 0 1 θ)‖ = f n θ := by
    intro n θ
    have hcm : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
    rw [hcm, hQdef]
    dsimp only
    rw [L4B.polyQ_eval, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf01 n θ).1]
  have hfcont : ∀ n, Continuous (f n) := by
    intro n
    have : f n = fun θ => ‖(Q n).eval (circleMap 0 1 θ)‖ := by funext θ; rw [hQf]
    rw [this]
    exact ((Q n).continuous.comp (continuous_circleMap 0 1)).norm
  have hbdd : ∀ n, BddAbove (Set.range fun θ : Set.Icc (0 : ℝ) (2 * Real.pi) => f n θ) := by
    intro n; refine ⟨1, ?_⟩; rintro _ ⟨θ, rfl⟩; exact (hf01 n θ).2
  have hne : Nonempty (Set.Icc (0 : ℝ) (2 * Real.pi)) := ⟨⟨0, le_refl 0, by positivity⟩⟩
  have hsup1 : ∀ n, (⨆ θ : Set.Icc (0 : ℝ) (2 * Real.pi), f n θ) ≤ 1 :=
    fun n => ciSup_le (fun θ => (hf01 n θ).2)
  apply le_antisymm
  · apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    by_cases hcbot : c = ⊥
    · rw [hcbot]; exact bot_le
    have hctop : c ≠ ⊤ := ne_top_of_lt hc
    obtain ⟨γ, rfl⟩ : ∃ γ : ℝ, (γ : EReal) = c := ⟨c.toReal, EReal.coe_toReal hctop hcbot⟩
    rcases le_or_gt γ 0 with hγ0 | hγ0
    · apply le_trans (EReal.coe_le_coe_iff.mpr hγ0)
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards with n
      exact errExp_nonneg (hsup1 n)
    · have key : ∀ η : ℝ, 0 < η → ((γ - η : ℝ) : EReal) ≤ Filter.liminf (fun n => errExp n
          (⨆ θ : Set.Icc (0 : ℝ) (2 * Real.pi), f n θ)) Filter.atTop := by
        intro η hη
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            ∀ᶠ n in atTop, f n θ ≤ Real.exp (-(n * γ)) := by
          intro θ hθ
          have h1 : (γ : EReal) < Filter.liminf (fun n => errExp n (f n θ)) atTop :=
            lt_of_lt_of_le hc (iInf_le (fun θ : Set.Icc (0 : ℝ) (2 * Real.pi) =>
              Filter.liminf (fun n => errExp n (f n θ)) atTop) ⟨θ, hθ⟩)
          filter_upwards [Filter.eventually_lt_of_lt_liminf h1] with n hn
          exact errExp_upper hγ0 (hf01 n θ).1 hn
        set B : ℕ → Set ℝ := fun N => ⋃ m ≥ N, {θ | Real.exp (-(m * γ)) < f m θ} with hBdef
        have hBmeas : ∀ N, MeasurableSet (B N) := by
          intro N
          refine MeasurableSet.iUnion (fun m => MeasurableSet.iUnion (fun _ => ?_))
          exact (isOpen_lt continuous_const (hfcont m)).measurableSet
        have hBanti : Antitone B := by
          intro N N' hNN' θ hθ
          simp only [hBdef, Set.mem_iUnion, Set.mem_setOf_eq] at hθ ⊢
          obtain ⟨m, hm, h⟩ := hθ
          exact ⟨m, le_trans hNN' hm, h⟩
        have hvol : Tendsto (fun N => volume (B N ∩ Set.Ioc 0 (2 * Real.pi))) atTop (𝓝 0) := by
          have h := tendsto_measure_iInter_atTop (μ := volume)
            (s := fun N => B N ∩ Set.Ioc 0 (2 * Real.pi))
            (fun N => ((hBmeas N).inter measurableSet_Ioc).nullMeasurableSet)
            (fun N N' h => Set.inter_subset_inter_left _ (hBanti h))
            ⟨0, ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Ioc_lt_top)⟩
          have hempty : (⋂ N, (B N ∩ Set.Ioc 0 (2 * Real.pi))) = ∅ := by
            ext θ
            simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
              not_forall]
            by_cases hθ : θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)
            · obtain ⟨N, hN⟩ := (hpt θ (Set.Ioc_subset_Icc_self hθ)).exists_forall_of_atTop
              refine ⟨N, fun h => ?_⟩
              obtain ⟨hB, -⟩ := h
              simp only [hBdef, Set.mem_iUnion, Set.mem_setOf_eq] at hB
              obtain ⟨m, hm, hlt⟩ := hB
              exact absurd (hN m hm) (not_le.mpr hlt)
            · exact ⟨0, fun h => hθ h.2⟩
          rw [hempty, measure_empty] at h
          exact h
        set r : ℝ := Real.exp (-(η / 4)) with hrdef
        have hr0 : 0 < r := Real.exp_pos _
        have hr1 : r < 1 := by
          rw [hrdef]
          calc Real.exp (-(η / 4)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
            _ = 1 := Real.exp_zero
        set κ : ℝ := (1 + r) / (1 - r) with hκ
        have h1r : 0 < 1 - r := by linarith
        have hκ0 : 0 < κ := by positivity
        have hpos : 0 < η / 2 * (2 * Real.pi) / (γ * κ) := by positivity
        have hsmall : ∀ᶠ N in atTop,
            (volume (B N ∩ Set.Ioc 0 (2 * Real.pi))).toReal ≤ η / 2 * (2 * Real.pi) / (γ * κ) := by
          have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvol
          rw [ENNReal.toReal_zero] at h2
          exact h2.eventually (ge_mem_nhds hpos)
        obtain ⟨N, hN⟩ := hsmall.exists_forall_of_atTop
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
        have hnN : N ≤ n := le_trans (le_max_left _ _) hn
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
        set v : ℝ := (volume (B N ∩ Set.Ioc 0 (2 * Real.pi))).toReal with hv
        have hvN : v ≤ η / 2 * (2 * Real.pi) / (γ * κ) := hN N le_rfl
        have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
        set E : ℝ := Real.exp (-(n * γ) * (1 - κ * v / (2 * Real.pi))) with hE
        by_cases hQ0 : Q n = 0
        · have hf0 : ∀ θ, f n θ = 0 := by
            intro θ; rw [← hQf, hQ0]; simp
          have hs0 : (⨆ θ : Set.Icc (0 : ℝ) (2 * Real.pi), f n θ) = 0 := by simp [hf0]
          rw [hs0]
          simp [errExp]
        · have hint : ∀ w : ℂ, ‖w‖ = r → ‖(Q n).eval w‖ ≤ E := by
            intro w hw
            have h3 := L4PJ.small_interior (Q n) hQ0 (fun θ => by rw [hQf]; exact (hf01 n θ).2)
              (n * γ) (by positivity) (B N) (hBmeas N)
              (fun θ hθ => by
                rw [hQf]
                simp only [hBdef, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hθ
                exact hθ n hnN) (w := w) (by rw [hw]; exact hr1)
            rw [hw] at h3
            exact h3
          have hsup : (⨆ θ : Set.Icc (0 : ℝ) (2 * Real.pi), f n θ) ≤ E / r ^ (2 * n) := by
            apply ciSup_le; intro θ
            rw [← hQf]
            exact L4PJ.maxmod_reflect (Q n) (2 * n) (L4B.polyQ_natDegree p (word n) (dec n)) hr0
              hr1.le E hint (by simp)
          refine le_trans ?_ (errExp_lower hsup)
          apply EReal.coe_le_coe_iff.mpr
          have hlogU : Real.log (E / r ^ (2 * n)) =
              -(n * γ) * (1 - κ * v / (2 * Real.pi)) + 2 * n * (η / 4) := by
            rw [Real.log_div (Real.exp_pos _).ne' (pow_pos hr0 _).ne', Real.log_exp,
              Real.log_pow, hrdef, Real.log_exp]
            push_cast; ring
          rw [hlogU, le_div_iff₀ hnpos]
          have hk : γ * κ * v / (2 * Real.pi) ≤ η / 2 := by
            have hγκ : 0 < γ * κ := by positivity
            rw [le_div_iff₀ hγκ] at hvN
            rw [div_le_iff₀ (by positivity)]
            nlinarith [hvN]
          have : -(-(↑n * γ) * (1 - κ * v / (2 * Real.pi)) + 2 * ↑n * (η / 4)) =
              n * (γ - γ * κ * v / (2 * Real.pi) - η / 2) := by ring
          rw [this]
          nlinarith [hk, hnpos]
      apply le_of_forall_lt_imp_le_of_dense
      intro c' hc'
      by_cases hc'bot : c' = ⊥
      · rw [hc'bot]; exact bot_le
      have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'
      obtain ⟨γ', rfl⟩ : ∃ γ' : ℝ, (γ' : EReal) = c' := ⟨c'.toReal, EReal.coe_toReal hc'top hc'bot⟩
      have hlt : γ' < γ := EReal.coe_lt_coe_iff.mp hc'
      have := key (γ - γ') (by linarith)
      simpa using this
  · apply le_iInf
    intro θ
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards with n
    apply errExp_anti
    exact le_ciSup (hbdd n) θ

end L4Main

theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (M : ℕ → ℕ) (word : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (dec : (n : ℕ) → Fin (M n) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hdec : ∀ n, IsPOVM (dec n)) :
    (⨅ θ : Set.Icc (0 : ℝ) (2 * Real.pi),
        Filter.liminf (fun n => errExp n (errProb (phaseChannel p θ) (word n) (dec n)))
          Filter.atTop) =
      Filter.liminf (fun n => errExp n
        (⨆ θ : Set.Icc (0 : ℝ) (2 * Real.pi),
          errProb (phaseChannel p θ) (word n) (dec n))) Filter.atTop :=
  L4Main.main p hp0 hp1 M word dec hdec
