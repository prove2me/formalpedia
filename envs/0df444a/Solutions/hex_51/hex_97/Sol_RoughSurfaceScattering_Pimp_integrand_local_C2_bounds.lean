-- Prove2me | solution 1 for RoughSurfaceScattering.Pimp_integrand_local_C2_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T10:08:27.308238+00:00
-- url     : https://prove2.me/submissions/9ff99b3d-d34c-464f-909b-764bc259a672

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set Complex
open RoughSurfaceScattering
open scoped Nat

namespace PLB

/-- `f` is `C²` on `B` with all derivatives of order `≤ 2` bounded by `C`. -/
def Good (f : R2 → ℂ) (B : Set R2) (C : ℝ) : Prop :=
  ContDiffOn ℝ 2 f B ∧ ∀ y ∈ B, ∀ n ≤ 2, ‖iteratedFDerivWithin ℝ n f B y‖ ≤ C

lemma Good.mono {f : R2 → ℂ} {B : Set R2} {C C' : ℝ} (h : Good f B C) (hC : C ≤ C') :
    Good f B C' := ⟨h.1, fun y hy n hn => (h.2 y hy n hn).trans hC⟩

lemma Good.nonneg {f : R2 → ℂ} {B : Set R2} {C : ℝ} (h : Good f B C) {y : R2} (hy : y ∈ B) :
    0 ≤ C := (norm_nonneg _).trans (h.2 y hy 0 (by norm_num))

lemma Good.mul {f g : R2 → ℂ} {B : Set R2} (hB : IsOpen B) {C1 C2 : ℝ} (hf : Good f B C1)
    (hg : Good g B C2) : Good (fun y => f y * g y) B (4 * C1 * C2) := by
  refine ⟨hf.1.mul hg.1, fun y hy n hn => ?_⟩
  have h0 := hf.nonneg hy
  have h0' := hg.nonneg hy
  have key := norm_iteratedFDerivWithin_mul_le hf.1 hg.1 hB.uniqueDiffOn hy
    (n := n) (by exact_mod_cast hn)
  refine key.trans ?_
  have b : ∀ i ≤ n, (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f B y‖ *
      ‖iteratedFDerivWithin ℝ (n - i) g B y‖ ≤ (n.choose i : ℝ) * (C1 * C2) := by
    intro i hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (hf.2 y hy i (hi.trans hn)) (hg.2 y hy _ ((Nat.sub_le _ _).trans hn))
      (norm_nonneg _) h0
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C1 * C2) :=
        Finset.sum_le_sum fun i hi => b i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    _ = (2 : ℝ) ^ n * (C1 * C2) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n
    _ ≤ 4 * C1 * C2 := by
        have : (2 : ℝ) ^ n ≤ 4 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
            _ = 4 := by norm_num
        nlinarith [mul_nonneg h0 h0']

lemma Good.add {f g : R2 → ℂ} {B : Set R2} (hB : IsOpen B) {C1 C2 : ℝ} (hf : Good f B C1)
    (hg : Good g B C2) : Good (fun y => f y + g y) B (C1 + C2) := by
  refine ⟨hf.1.add hg.1, fun y hy n hn => ?_⟩
  have e := iteratedFDerivWithin_add_apply (i := n) ((hf.1 y hy).of_le (by exact_mod_cast hn))
    ((hg.1 y hy).of_le (by exact_mod_cast hn)) hB.uniqueDiffOn hy
  rw [show (fun y => f y + g y) = f + g from rfl, e]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 y hy n hn) (hg.2 y hy n hn))

lemma Good.const (c : ℂ) (B : Set R2) : Good (fun _ => c) B ‖c‖ := by
  refine ⟨contDiffOn_const, fun y hy n hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [norm_iteratedFDerivWithin_zero]
  · rw [iteratedFDerivWithin_const_of_ne h.ne' c B]; simp

/-- compactness: smooth on an open neighbourhood of the closed ball ⇒ bounded derivatives. -/
lemma Good.compact {f : R2 → ℂ} {V : Set R2} (hV : IsOpen V) (x : R2) (ε : ℝ)
    (hsub : Metric.closedBall x ε ⊆ V) (hf : ContDiffOn ℝ 2 f V) :
    ∃ C, Good f (Metric.ball x ε) C := by
  have hc : ∀ n ≤ 2, ∃ C, ∀ y ∈ Metric.closedBall x ε, ‖iteratedFDerivWithin ℝ n f V y‖ ≤ C := by
    intro n hn
    have := (hf.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast hn)
      hV.uniqueDiffOn).mono hsub
    obtain ⟨C, hC⟩ := (isCompact_closedBall x ε).exists_bound_of_continuousOn this
    exact ⟨C, hC⟩
  obtain ⟨C0, h0⟩ := hc 0 (by norm_num)
  obtain ⟨C1, h1⟩ := hc 1 (by norm_num)
  obtain ⟨C2, h2⟩ := hc 2 le_rfl
  have hBV : Metric.ball x ε ⊆ V := Metric.ball_subset_closedBall.trans hsub
  refine ⟨max C0 (max C1 C2), hf.mono hBV, fun y hy n hn => ?_⟩
  have eB := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) n Metric.isOpen_ball hy
  have eV := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) n hV (hBV hy)
  rw [eB, ← eV]
  have hy' := Metric.ball_subset_closedBall hy
  interval_cases n
  · exact (h0 y hy').trans (le_max_left _ _)
  · exact (h1 y hy').trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 y hy').trans ((le_max_right _ _).trans (le_max_right _ _))

lemma contDiffOn_two_of_derivs {g g1 g2 : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S)
    (hg : ∀ s ∈ S, HasDerivAt g (g1 s) s) (hg1 : ∀ s ∈ S, HasDerivAt g1 (g2 s) s)
    (hg2 : ContinuousOn g2 S) : ContDiffOn ℝ 2 g S := by
  have e1 : EqOn (deriv g) g1 S := fun s hs => (hg s hs).deriv
  have e2 : EqOn (deriv g1) g2 S := fun s hs => (hg1 s hs).deriv
  have c1 : ContDiffOn ℝ 1 g1 S := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hS]
    refine ⟨fun s hs => (hg1 s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero.2 hg2).congr e2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hS]
  exact ⟨fun s hs => (hg s hs).differentiableAt.differentiableWithinAt, by simp, c1.congr e1⟩

lemma Good.comp1 {g g1 g2 : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S) {f : R2 → ℝ} {B : Set R2}
    (hB : IsOpen B)
    (hg : ∀ s ∈ S, HasDerivAt g (g1 s) s) (hg1 : ∀ s ∈ S, HasDerivAt g1 (g2 s) s)
    (hg2 : ContinuousOn g2 S) {Cg : ℝ}
    (hCg : ∀ s ∈ S, ‖g s‖ ≤ Cg ∧ ‖g1 s‖ ≤ Cg ∧ ‖g2 s‖ ≤ Cg)
    (hf : ContDiffOn ℝ 2 f B) (hmaps : MapsTo f B S) {D : ℝ} (hD1 : 1 ≤ D)
    (hfD : ∀ y ∈ B, ∀ n, 1 ≤ n → n ≤ 2 → ‖iteratedFDerivWithin ℝ n f B y‖ ≤ D) :
    Good (fun y => g (f y)) B (2 * Cg * D ^ 2) := by
  have hgc := contDiffOn_two_of_derivs hS hg hg1 hg2
  refine ⟨hgc.comp hf hmaps, fun y hy n hn => ?_⟩
  have hfy := hmaps hy
  have hC : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i g S (f y)‖ ≤ Cg := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hS hfy, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hi2 : i ≤ 2 := hi.trans hn
    interval_cases i
    · simpa using (hCg _ hfy).1
    · rw [iteratedDeriv_one, (hg _ hfy).deriv]; exact (hCg _ hfy).2.1
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      have ev : deriv g =ᶠ[𝓝 (f y)] g1 := by
        filter_upwards [hS.mem_nhds hfy] with s hs using (hg s hs).deriv
      rw [ev.deriv_eq, (hg1 _ hfy).deriv]; exact (hCg _ hfy).2.2
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f B y‖ ≤ D ^ i := by
    intro i h1 h2
    refine (hfD y hy i h1 (h2.trans hn)).trans ?_
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ i := pow_le_pow_right₀ hD1 h1
  have key := norm_iteratedFDerivWithin_comp_le hgc hf (by exact_mod_cast hn) hS.uniqueDiffOn
    hB.uniqueDiffOn hmaps hy hC hD
  refine key.trans ?_
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg _ hfy).1
  have hfac : (n ! : ℝ) ≤ 2 := by
    interval_cases n <;> norm_num [Nat.factorial]
  have hDn : D ^ n ≤ D ^ 2 := pow_le_pow_right₀ hD1 hn
  have hD0 : 0 ≤ D ^ n := by positivity
  calc (n ! : ℝ) * Cg * D ^ n ≤ 2 * Cg * D ^ n := by gcongr
    _ ≤ 2 * Cg * D ^ 2 := by gcongr

noncomputable def cc (k : ℝ) (r y : R2) : ℂ :=
  Complex.exp (I * k * ((‖y - r‖ : ℝ) : ℂ)) / ((Real.pi : ℂ) * ((‖y - r‖ : ℝ) : ℂ))
noncomputable def WW (t : ℝ) : ℂ := ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ))
noncomputable def gE (k t s : ℝ) : ℂ := ((Real.exp (-k * s * t) : ℝ) : ℂ)
noncomputable def NN (r : R2) (t : ℝ) (y : R2) : ℂ :=
  ((‖y - r‖ + (y - r) 1 : ℝ) : ℂ) + (I * t) * (((y - r) 1 : ℝ) : ℂ)
noncomputable def aa (r y : R2) : ℝ := (‖y - r‖ + (y - r) 1) / ‖y - r‖
noncomputable def gG (t s : ℝ) : ℂ := (((t : ℂ) - I * s)⁻¹) ^ 2

lemma factor (k t : ℝ) (r y : R2) (hρ : 0 < ‖y - r‖) (hz : 0 < (y - r) 1) :
    (((‖y - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y - r) 1 * (1 + Complex.I * (t))) /
          ((((t : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖y - r‖ + ((1 : ℝ) : ℂ) * (y - r) 1)) ^ 2))) =
      cc k r y * (WW t * (gE k t ‖y - r‖ * (NN r t y * gG t (aa r y)))) := by
  have ha : 0 < aa r y := div_pos (by linarith) hρ
  have h1 : (t : ℂ) - I * (aa r y : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; intro h; have := congrArg Complex.im h.1; simp at this
  have hr' : ((‖y - r‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : (‖y - r‖ : ℂ) * (t : ℝ) - Complex.I * (‖y - r‖ + ((1 : ℝ) : ℂ) * (y - r) 1) =
      (‖y - r‖ : ℂ) * ((t : ℂ) - I * (aa r y : ℂ)) := by
    unfold aa; push_cast; field_simp
  rw [h3]
  unfold cc WW gE NN gG
  push_cast
  field_simp
  ring

lemma compactBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R2 → E}
    {V : Set R2} (hV : IsOpen V) (x : R2) (ε : ℝ)
    (hsub : Metric.closedBall x ε ⊆ V) (hf : ContDiffOn ℝ 2 f V) :
    ∃ C, 1 ≤ C ∧ ∀ y ∈ Metric.ball x ε, ∀ n ≤ 2,
      ‖iteratedFDerivWithin ℝ n f (Metric.ball x ε) y‖ ≤ C := by
  have hc : ∀ n ≤ 2, ∃ C, ∀ y ∈ Metric.closedBall x ε, ‖iteratedFDerivWithin ℝ n f V y‖ ≤ C := by
    intro n hn
    have := (hf.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast hn)
      hV.uniqueDiffOn).mono hsub
    obtain ⟨C, hC⟩ := (isCompact_closedBall x ε).exists_bound_of_continuousOn this
    exact ⟨C, hC⟩
  obtain ⟨C0, h0⟩ := hc 0 (by norm_num)
  obtain ⟨C1, h1⟩ := hc 1 (by norm_num)
  obtain ⟨C2, h2⟩ := hc 2 le_rfl
  have hBV : Metric.ball x ε ⊆ V := Metric.ball_subset_closedBall.trans hsub
  refine ⟨max 1 (max C0 (max C1 C2)), le_max_left _ _, fun y hy n hn => ?_⟩
  have eB := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) n Metric.isOpen_ball hy
  have eV := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) n hV (hBV hy)
  rw [eB, ← eV]
  have hy' := Metric.ball_subset_closedBall hy
  refine le_trans ?_ (le_max_right _ _)
  interval_cases n
  · exact (h0 y hy').trans (le_max_left _ _)
  · exact (h1 y hy').trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 y hy').trans ((le_max_right _ _).trans (le_max_right _ _))

lemma norm_WW (t : ℝ) (ht : 0 < t) : ‖WW t‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
  unfold WW
  have hne : (t : ℂ) - 2 * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
    norm_cpow_of_ne_zero hne]
  have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [him, hre, mul_zero, Real.exp_zero, div_one]
  have h2 : (2 : ℝ) ≤ ‖(t : ℂ) - 2 * I‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) - 2 * I)
    simpa using this
  have h1 : (1 : ℝ) ≤ ‖(t : ℂ) - 2 * I‖ ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  have hp : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
  nlinarith

lemma Good.ofReal {f : R2 → ℝ} {B : Set R2} {C : ℝ} (hf : ContDiffOn ℝ 2 f B)
    (hb : ∀ y ∈ B, ∀ n ≤ 2, ‖iteratedFDerivWithin ℝ n f B y‖ ≤ C) (hB : IsOpen B) :
    Good (fun y => ((f y : ℝ) : ℂ)) B C := by
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hf, fun y hy n hn => ?_⟩
  have e := Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (f := f) (hf.contDiffWithinAt hy)
    hB.uniqueDiffOn hy (i := n) (by exact_mod_cast hn)
  have : (fun y => ((f y : ℝ) : ℂ)) = Complex.ofRealLI ∘ f := rfl
  rw [this, e]; exact hb y hy n hn

lemma GoodE (k t δ : ℝ) (hk : 0 < k) (ht : 0 < t) (hδ : 0 < δ) (r : R2) {B : Set R2}
    (hB : IsOpen B) (hρB : ∀ y ∈ B, δ < ‖y - r‖) (hρ : ContDiffOn ℝ 2 (fun y => ‖y - r‖) B)
    {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ y ∈ B, ∀ n ≤ 2, ‖iteratedFDerivWithin ℝ n (fun y => ‖y - r‖) B y‖ ≤ D) :
    Good (fun y => gE k t ‖y - r‖) B (2 * ((1 + k * t) ^ 2 * Real.exp (-(k * δ) * t)) * D ^ 2) := by
  have hkt : 0 ≤ k * t := by positivity
  have hd : ∀ s : ℝ, HasDerivAt (gE k t) (gE k t s * ((-k * t : ℝ) : ℂ)) s := by
    intro s
    have h : HasDerivAt (fun s : ℝ => Real.exp (-k * s * t)) (Real.exp (-k * s * t) * (-k * t)) s := by
      have := (((hasDerivAt_id' s).const_mul (-k)).mul_const t).exp
      simpa using this
    have := h.ofReal_comp
    unfold gE; simpa using this
  have hd2 : ∀ s : ℝ, HasDerivAt (fun s => gE k t s * ((-k * t : ℝ) : ℂ))
      (gE k t s * ((-k * t : ℝ) : ℂ) * ((-k * t : ℝ) : ℂ)) s := fun s => (hd s).mul_const _
  have hcont : ContinuousOn (fun s => gE k t s * ((-k * t : ℝ) : ℂ) * ((-k * t : ℝ) : ℂ)) (Ioi δ) := by
    unfold gE; fun_prop
  have hnE : ∀ s ∈ Ioi δ, ‖gE k t s‖ ≤ Real.exp (-(k * δ) * t) := by
    intro s hs
    unfold gE
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have : k * δ * t ≤ k * s * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact mul_le_mul_of_nonneg_left (le_of_lt hs) hk.le
    linarith
  have hnk : ‖((-k * t : ℝ) : ℂ)‖ = k * t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]; ring
  have hx0 : 0 ≤ Real.exp (-(k * δ) * t) := (Real.exp_pos _).le
  have q1 : 1 ≤ (1 + k * t) ^ 2 := by nlinarith
  have q2 : k * t ≤ (1 + k * t) ^ 2 := by nlinarith
  have q3 : (k * t) * (k * t) ≤ (1 + k * t) ^ 2 := by nlinarith
  refine Good.comp1 isOpen_Ioi hB (fun s _ => hd s) (fun s _ => hd2 s) hcont ?_ hρ
    (fun y hy => hρB y hy) hD1 (fun y hy n _ hn => hD y hy n hn)
  intro s hs
  have e0 := hnE s hs
  refine ⟨?_, ?_, ?_⟩
  · calc ‖gE k t s‖ ≤ 1 * Real.exp (-(k * δ) * t) := by linarith
      _ ≤ _ := by gcongr
  · rw [norm_mul, hnk]
    calc ‖gE k t s‖ * (k * t) ≤ Real.exp (-(k * δ) * t) * (k * t) := by gcongr
      _ ≤ Real.exp (-(k * δ) * t) * (1 + k * t) ^ 2 := by gcongr
      _ = _ := by ring
  · rw [norm_mul, norm_mul, hnk]
    calc ‖gE k t s‖ * (k * t) * (k * t) ≤ Real.exp (-(k * δ) * t) * ((k * t) * (k * t)) := by
          rw [mul_assoc]; gcongr
      _ ≤ Real.exp (-(k * δ) * t) * (1 + k * t) ^ 2 := by gcongr
      _ = _ := by ring

lemma hasDerivAt_inv_part (t s : ℝ) (hs : 0 < s) (m : ℕ) :
    HasDerivAt (fun s : ℝ => (((t : ℂ) - I * s)⁻¹) ^ m)
      (I * m * (((t : ℂ) - I * s)⁻¹) ^ (m + 1)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) - I * s) (-I) s := by
    have := ((hasDerivAt_id s).ofReal_comp).const_mul I
    simpa using this.const_sub (t : ℂ)
  have hne : (t : ℂ) - I * s ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : HasDerivAt (fun s : ℝ => ((t : ℂ) - I * s)⁻¹) (- -I / ((t : ℂ) - I * s) ^ 2) s :=
    h1.inv hne
  have h3 : HasDerivAt (fun s : ℝ => (((t : ℂ) - I * s)⁻¹) ^ m)
      (m * (((t : ℂ) - I * s)⁻¹) ^ (m - 1) * (- -I / ((t : ℂ) - I * s) ^ 2)) s := h2.pow m
  convert h3 using 1
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [div_eq_mul_inv, ← inv_pow]
    push_cast
    ring

lemma norm_inv_lt (t s : ℝ) (hs : 1 / 2 < s) : ‖((t : ℂ) - I * s)⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  have h := Complex.abs_im_le_norm ((t : ℂ) - I * s)
  simp at h
  rw [abs_of_pos (by linarith)] at h
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

lemma GoodG (t : ℝ) (r : R2) {B : Set R2} (hB : IsOpen B) (haB : ∀ y ∈ B, 1 / 2 < aa r y)
    (ha : ContDiffOn ℝ 2 (aa r) B) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ y ∈ B, ∀ n ≤ 2, ‖iteratedFDerivWithin ℝ n (aa r) B y‖ ≤ D) :
    Good (fun y => gG t (aa r y)) B (2 * 96 * D ^ 2) := by
  have hd : ∀ s ∈ Ioi (1 / 2 : ℝ), HasDerivAt (gG t) (I * (2 : ℕ) * (((t : ℂ) - I * s)⁻¹) ^ 3) s :=
    fun s hs => hasDerivAt_inv_part t s (by linarith [hs.out]) 2
  have hd2 : ∀ s ∈ Ioi (1 / 2 : ℝ), HasDerivAt (fun s : ℝ => I * (2 : ℕ) * (((t : ℂ) - I * s)⁻¹) ^ 3)
      (I * (2 : ℕ) * (I * (3 : ℕ) * (((t : ℂ) - I * s)⁻¹) ^ 4)) s :=
    fun s hs => (hasDerivAt_inv_part t s (by linarith [hs.out]) 3).const_mul _
  have hcont : ContinuousOn (fun s : ℝ => I * (2 : ℕ) * (I * (3 : ℕ) * (((t : ℂ) - I * s)⁻¹) ^ 4))
      (Ioi (1 / 2)) := by
    refine continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.pow ?_ 4))
    refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
    intro h; have := congrArg Complex.im h; simp at this; linarith [hs.out]
  refine Good.comp1 isOpen_Ioi hB hd hd2 hcont ?_ ha (fun y hy => haB y hy) hD1
    (fun y hy n _ hn => hD y hy n hn)
  intro s hs
  have hu := norm_inv_lt t s hs
  have hu0 := norm_nonneg ((t : ℂ) - I * s)⁻¹
  refine ⟨?_, ?_, ?_⟩
  · unfold gG; rw [norm_pow]
    calc ‖((t : ℂ) - I * s)⁻¹‖ ^ 2 ≤ 2 ^ 2 := by gcongr
      _ ≤ 96 := by norm_num
  · rw [norm_mul, norm_mul, norm_pow]; simp only [Complex.norm_I, Complex.norm_natCast]
    calc 1 * ((2 : ℕ) : ℝ) * ‖((t : ℂ) - I * s)⁻¹‖ ^ 3 ≤ 1 * 2 * 2 ^ 3 := by push_cast; gcongr
      _ ≤ 96 := by norm_num
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    simp only [Complex.norm_I, Complex.norm_natCast]
    calc 1 * ((2 : ℕ) : ℝ) * (1 * ((3 : ℕ) : ℝ) * ‖((t : ℂ) - I * s)⁻¹‖ ^ 4) ≤
        1 * 2 * (1 * 3 * 2 ^ 4) := by push_cast; gcongr
      _ = 96 := by norm_num

lemma joint (k : ℝ) (r : R2) (p : R2 × ℝ) (hρ : 0 < ‖p.1 - r‖) (hz : 0 < (p.1 - r) 1)
    (ht : 0 < p.2) :
    ContDiffAt ℝ 2 (fun p : R2 × ℝ => (((‖p.1 - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖p.1 - r‖) / Real.pi) *
        ((((p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖p.1 - r‖ * (p.2)) : ℝ) : ℂ) *
          ((‖p.1 - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (p.1 - r) 1 * (1 + Complex.I * (p.2))) /
          (((((p.2) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖p.1 - r‖ : ℂ) * ((p.2) : ℝ) - Complex.I * (‖p.1 - r‖ + ((1 : ℝ) : ℂ) * (p.1 - r) 1)) ^ 2)))) p := by
  have hsub : ContDiff ℝ 2 (fun p : R2 × ℝ => p.1 - r) := contDiff_fst.sub contDiff_const
  have hnr : ContDiffAt ℝ 2 (fun p : R2 × ℝ => ‖p.1 - r‖) p :=
    (contDiffAt_norm ℝ (norm_pos_iff.1 hρ)).comp p hsub.contDiffAt
  have hz1 : ContDiffAt ℝ 2 (fun p : R2 × ℝ => (p.1 - r) 1) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hsub).contDiffAt
  have htt : ContDiffAt ℝ 2 (fun p : R2 × ℝ => p.2) p := contDiff_snd.contDiffAt
  have hof : ∀ g : R2 × ℝ → ℝ, ContDiffAt ℝ 2 g p → ContDiffAt ℝ 2 (fun q => ((g q : ℝ) : ℂ)) p :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp p hg
  have A1 : ContDiffAt ℝ 2 (fun p : R2 × ℝ =>
      (‖p.1 - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖p.1 - r‖) / Real.pi) p :=
    ((hof _ hnr).mul (contDiffAt_const.mul (hof _ hnr)).cexp).div_const _
  have A2 : ContDiffAt ℝ 2 (fun p : R2 × ℝ =>
      (((p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖p.1 - r‖ * (p.2)) : ℝ) : ℂ)) p := by
    refine hof _ ?_
    refine ((Real.contDiffAt_rpow_const_of_ne ht.ne').comp p htt).mul ?_
    exact Real.contDiff_exp.contDiffAt.comp p ((contDiffAt_const.mul hnr).mul htt)
  have A3 : ContDiffAt ℝ 2 (fun p : R2 × ℝ =>
      ((‖p.1 - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (p.1 - r) 1 * (1 + Complex.I * (p.2)))) p :=
    (hof _ hnr).add ((contDiffAt_const.mul (hof _ hz1)).mul
      (contDiffAt_const.add (contDiffAt_const.mul (hof _ htt))))
  have hmem : (((p.2 : ℝ) : ℂ) - 2 * Complex.I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp
  have hsq : ContDiffAt ℝ 2 (fun z : ℂ => z ^ (1 / 2 : ℂ)) (((p.2 : ℝ) : ℂ) - 2 * Complex.I) :=
    ((analyticAt_id.cpow analyticAt_const hmem).contDiffAt).restrict_scalars ℝ
  have A4 : ContDiffAt ℝ 2 (fun p : R2 × ℝ => ((((p.2) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ)) p :=
    hsq.comp (f := fun p : R2 × ℝ => (((p.2) : ℝ) : ℂ) - 2 * Complex.I) p
      ((hof _ htt).sub contDiffAt_const)
  have A5 : ContDiffAt ℝ 2 (fun p : R2 × ℝ =>
      ((‖p.1 - r‖ : ℂ) * ((p.2) : ℝ) - Complex.I * (‖p.1 - r‖ + ((1 : ℝ) : ℂ) * (p.1 - r) 1)) ^ 2) p :=
    (((hof _ hnr).mul (hof _ htt)).sub (contDiffAt_const.mul
      ((hof _ hnr).add (contDiffAt_const.mul (hof _ hz1))))).pow 2
  have n4 : ((((p.2) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; intro h; have := congrArg Complex.im h.1; simp at this
  have n5 : ((‖p.1 - r‖ : ℂ) * ((p.2) : ℝ) - Complex.I * (‖p.1 - r‖ + ((1 : ℝ) : ℂ) * (p.1 - r) 1)) ^ 2
      ≠ 0 := by
    apply pow_ne_zero
    have hz' : 0 < p.1 1 - r 1 := by simpa using hz
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have key := A1.mul ((A2.mul A3).mul ((A4.mul A5).inv (mul_ne_zero n4 n5)))
  refine key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact congrArg _ (div_eq_mul_inv _ _)

lemma integrable_bound (n : ℕ) (b : ℝ) (hb : 0 < b) (c : ℝ) :
    Integrable (fun t : ℝ => c * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-b * t)))
      (volume.restrict (Set.Ioi 0)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ) - 1 / 2) (b := b)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) one_pos hb
  refine Integrable.const_mul ?_ c
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

lemma integrable_main (K c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => K * ((1 + t) ^ 3 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t))))
      (Set.Ioi 0) := by
  have h := (((integrable_bound 0 c hc 1).add (integrable_bound 1 c hc 3)).add
    (integrable_bound 2 c hc 3)).add (integrable_bound 3 c hc 1)
  refine (h.const_mul K).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  have e : ∀ n : ℕ, t ^ ((n : ℝ) - 1 / 2) = t ^ (-(1 / 2 : ℝ)) * t ^ n := by
    intro n
    rw [show (n : ℝ) - 1 / 2 = -(1 / 2) + n by ring, Real.rpow_add ht', Real.rpow_natCast]
  simp only [Pi.add_apply]
  rw [e 0, e 1, e 2, e 3]
  push_cast
  ring

lemma coord_le (z : R2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using this

end PLB

open PLB

theorem solution (k : ℝ) (hk : 0 < k) (r x : R2) (hx : r 1 < x 1) :
    ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ContDiffOn ℝ 2 (fun p : R2 × ℝ => (((‖p.1 - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖p.1 - r‖) / Real.pi) *
        ((((p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖p.1 - r‖ * (p.2)) : ℝ) : ℂ) *
          ((‖p.1 - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (p.1 - r) 1 * (1 + Complex.I * (p.2))) /
          (((((p.2) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖p.1 - r‖ : ℂ) * ((p.2) : ℝ) - Complex.I * (‖p.1 - r‖ + ((1 : ℝ) : ℂ) * (p.1 - r) 1)) ^ 2))))
        (Metric.ball x ε ×ˢ Set.Ioi 0) ∧
      ∀ t > (0 : ℝ), ∀ y ∈ Metric.ball x ε,
        ‖(((‖y - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y - r) 1 * (1 + Complex.I * (t))) /
          (((((t) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y - r‖ : ℂ) * ((t) : ℝ) - Complex.I * (‖y - r‖ + ((1 : ℝ) : ℂ) * (y - r) 1)) ^ 2)))‖ ≤ bound t ∧
        ‖fderiv ℝ (fun y' : R2 => (((‖y' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y' - r) 1 * (1 + Complex.I * (t))) /
          (((((t) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y' - r‖ : ℂ) * ((t) : ℝ) - Complex.I * (‖y' - r‖ + ((1 : ℝ) : ℂ) * (y' - r) 1)) ^ 2)))) y‖ ≤ bound t ∧
        ‖iteratedFDeriv ℝ 2 (fun y' : R2 => (((‖y' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y' - r) 1 * (1 + Complex.I * (t))) /
          (((((t) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y' - r‖ : ℂ) * ((t) : ℝ) - Complex.I * (‖y' - r‖ + ((1 : ℝ) : ℂ) * (y' - r) 1)) ^ 2)))) y‖ ≤ bound t := by
  set δ := (x 1 - r 1) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set B := Metric.ball x δ with hBdef
  have hBo : IsOpen B := Metric.isOpen_ball
  set V : Set R2 := {y | r 1 + δ / 2 < y 1} with hVdef
  have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  have hsub : Metric.closedBall x δ ⊆ V := by
    intro y hy
    have h1 := coord_le (y - x) 1
    have h2 : ‖y - x‖ ≤ δ := by simpa [dist_eq_norm] using hy
    have h3 : (y - x) 1 = y 1 - x 1 := by simp
    rw [h3] at h1
    show r 1 + δ / 2 < y 1
    have := neg_abs_le (y 1 - x 1)
    linarith
  have hBV : B ⊆ V := Metric.ball_subset_closedBall.trans hsub
  have zV : ∀ y ∈ V, δ / 2 < (y - r) 1 := by
    intro y hy
    have : (y - r) 1 = y 1 - r 1 := by simp
    rw [this]; have := hy.out; linarith
  have zB : ∀ y ∈ B, δ < (y - r) 1 := by
    intro y hy
    have h1 := coord_le (y - x) 1
    have h2 : ‖y - x‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hy
    have h3 : (y - x) 1 = y 1 - x 1 := by simp
    have h4 : (y - r) 1 = y 1 - r 1 := by simp
    rw [h3] at h1; rw [h4]
    have := neg_abs_le (y 1 - x 1)
    linarith
  have zle : ∀ y : R2, (y - r) 1 ≤ ‖y - r‖ := fun y => (le_abs_self _).trans (coord_le _ 1)
  have ρV : ∀ y ∈ V, 0 < ‖y - r‖ := fun y hy => by linarith [zV y hy, zle y]
  have ρB : ∀ y ∈ B, δ < ‖y - r‖ := fun y hy => by linarith [zB y hy, zle y]
  -- smoothness on V
  have hsubC : ContDiff ℝ 2 (fun y : R2 => y - r) := contDiff_id.sub contDiff_const
  have hρV : ContDiffOn ℝ 2 (fun y : R2 => ‖y - r‖) V := fun y hy =>
    ((contDiffAt_norm ℝ (norm_pos_iff.1 (ρV y hy))).comp y hsubC.contDiffAt).contDiffWithinAt
  have hzC : ContDiff ℝ 2 (fun y : R2 => (y - r) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hsubC
  have hzV : ContDiffOn ℝ 2 (fun y : R2 => (y - r) 1) V := hzC.contDiffOn
  have hN0V : ContDiffOn ℝ 2 (fun y : R2 => ‖y - r‖ + (y - r) 1) V := hρV.add hzV
  have haV : ContDiffOn ℝ 2 (aa r) V :=
    hN0V.div hρV fun y hy => (ρV y hy).ne'
  have hcV : ContDiffOn ℝ 2 (cc k r) V := by
    intro y hy
    have hof : ContDiffAt ℝ 2 (fun y : R2 => ((‖y - r‖ : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y ((hρV y hy).contDiffAt (hV.mem_nhds hy))
    have hne : (Real.pi : ℂ) * ((‖y - r‖ : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast (ρV y hy).ne')
    have key := (((contDiffAt_const (c := I * (k : ℂ))).mul hof).cexp).mul
      (((contDiffAt_const (c := (Real.pi : ℂ))).mul hof).inv hne)
    refine (key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).contDiffWithinAt
    exact div_eq_mul_inv _ _
  obtain ⟨Dρ, hDρ1, hDρ⟩ := compactBound hV x δ hsub hρV
  obtain ⟨Da, hDa1, hDa⟩ := compactBound hV x δ hsub haV
  obtain ⟨Cc, hCc1, hCc⟩ := compactBound hV x δ hsub hcV
  obtain ⟨CN0, hCN01, hCN0⟩ := compactBound hV x δ hsub hN0V
  obtain ⟨CN1, hCN11, hCN1⟩ := compactBound hV x δ hsub hzV
  have Gc : Good (cc k r) B Cc := ⟨hcV.mono hBV, hCc⟩
  set K : ℝ := 4 * Cc * 4 * 4 * 2 * (1 + k) ^ 2 * Dρ ^ 2 * 4 * (CN0 + 4 * CN1) * (2 * 96 * Da ^ 2)
    with hK
  refine ⟨δ, hδ, fun t => K * ((1 + t) ^ 3 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * δ) * t))),
    integrable_main K (k * δ) (by positivity), ?_, ?_⟩
  · intro p hp
    exact (joint k r p (by linarith [ρB p.1 hp.1]) (by linarith [zB p.1 hp.1]) hp.2).contDiffWithinAt
  intro t ht y hy
  have GW := Good.const (WW t) B
  have GE := GoodE k t δ hk ht hδ r hBo ρB (hρV.mono hBV) hDρ1 hDρ
  have GN := Good.add hBo (Good.ofReal (hN0V.mono hBV) hCN0 hBo)
    (Good.mul hBo (Good.const (I * t) B) (Good.ofReal (hzV.mono hBV) hCN1 hBo))
  have GG := GoodG t r hBo (fun y hy => by
      have h1 := ρB y hy; have h2 := zB y hy
      unfold aa; rw [lt_div_iff₀ (by linarith)]; linarith) (haV.mono hBV) hDa1 hDa
  have GP := Gc.mul hBo (GW.mul hBo (GE.mul hBo (GN.mul hBo GG)))
  -- the bound
  have hIt : ‖I * (t : ℂ)‖ = t := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hWt := norm_WW t ht
  have hcmp : 4 * Cc * (4 * ‖WW t‖ * (4 * (2 * ((1 + k * t) ^ 2 * Real.exp (-(k * δ) * t)) * Dρ ^ 2) *
      (4 * (CN0 + 4 * ‖I * (t : ℂ)‖ * CN1) * (2 * 96 * Da ^ 2)))) ≤
      K * ((1 + t) ^ 3 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * δ) * t))) := by
    rw [hIt]
    have e1 : (1 + k * t) ^ 2 ≤ (1 + k) ^ 2 * (1 + t) ^ 2 := by
      rw [← mul_pow]; gcongr; nlinarith
    have e2 : CN0 + 4 * t * CN1 ≤ (CN0 + 4 * CN1) * (1 + t) := by nlinarith
    have hx0 : 0 ≤ Real.exp (-(k * δ) * t) := (Real.exp_pos _).le
    calc _ ≤ 4 * Cc * (4 * t ^ (-(1 / 2 : ℝ)) * (4 * (2 * ((1 + k) ^ 2 * (1 + t) ^ 2 *
          Real.exp (-(k * δ) * t)) * Dρ ^ 2) * (4 * ((CN0 + 4 * CN1) * (1 + t)) * (2 * 96 * Da ^ 2)))) := by
          gcongr
      _ = _ := by rw [hK]; ring
  have GP' := GP.mono hcmp
  -- transfer
  set Fo := fun y' : R2 => (((‖y' - r‖ : ℂ) * Complex.exp (Complex.I * k * ‖y' - r‖) / Real.pi) *
        ((((t) ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖y' - r‖ * (t)) : ℝ) : ℂ) *
          ((‖y' - r‖ : ℂ) + ((1 : ℝ) : ℂ) * (y' - r) 1 * (1 + Complex.I * (t))) /
          (((((t) : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) *
            ((‖y' - r‖ : ℂ) * ((t) : ℝ) - Complex.I * (‖y' - r‖ + ((1 : ℝ) : ℂ) * (y' - r) 1)) ^ 2))) with hFo
  have hev : Fo =ᶠ[𝓝 y] fun y' => cc k r y' * (WW t * (gE k t ‖y' - r‖ * (NN r t y' * gG t (aa r y')))) := by
    filter_upwards [hBo.mem_nhds hy] with y' hy'
    exact factor k t r y' (by linarith [ρB y' hy']) (by linarith [zB y' hy'])
  have hn : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n Fo y‖ ≤
      K * ((1 + t) ^ 3 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * δ) * t))) := by
    intro n hn2
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen n hBo hy]
    exact GP'.2 y hy n hn2
  refine ⟨?_, ?_, hn 2 le_rfl⟩
  · have := hn 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  · have := hn 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
