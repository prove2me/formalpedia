-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.relaxed_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:58:00.197536+00:00
-- url     : https://prove2.me/submissions/4904e1c4-34bf-45aa-82d6-0aec7995b214
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_54.hex_f7.Thm_OfflineStochMatch_Attenuation_side_majorization
import Theorems.hex_0b.hex_6e.Thm_OfflineStochMatch_Attenuation_poisson_majorization
import Theorems.hex_0b.hex_0b.Thm_OfflineStochMatch_Attenuation_majorization_product
import Theorems.hex_64.hex_ea.Thm_OfflineStochMatch_Attenuation_eq_22
import Theorems.hex_c0.hex_ce.Thm_OfflineStochMatch_Attenuation_eq_23_tv3
import Theorems.hex_53.hex_ad.Thm_OfflineStochMatch_Attenuation_eq_12_t33
import Theorems.hex_f1.hex_69.Thm_OfflineStochMatch_Attenuation_sideProb_top_lower
import Theorems.hex_3f.hex_a0.Thm_OfflineStochMatch_Attenuation_sideProb_antitone
import Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum

namespace OfflineStochMatch.Attenuation.RelaxedAux

open OfflineStochMatch.Attenuation MeasureTheory intervalIntegral

/-- Abel summation on `[0, Z]`. -/
theorem abel_nonneg_Z (lam lam' phi : ℝ → ℝ) (Z : ℝ) (hZ : 0 ≤ Z)
    (hd : ∀ x, HasDerivAt lam (lam' x) x) (hd' : Continuous lam')
    (hdn : ∀ x ∈ Set.Icc (0 : ℝ) Z, lam' x ≤ 0) (h1 : 0 ≤ lam Z)
    (hphi : Continuous phi)
    (hcum : ∀ Z' ∈ Set.Icc (0 : ℝ) Z, 0 ≤ ∫ x in (0 : ℝ)..Z', phi x) :
    0 ≤ ∫ x in (0 : ℝ)..Z, lam x * phi x := by
  set Φ : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, phi x with hΦ
  have hΦd : ∀ x, HasDerivAt Φ (phi x) x := fun x =>
    integral_hasDerivAt_right (hphi.intervalIntegrable _ _)
      (hphi.stronglyMeasurableAtFilter _ _) hphi.continuousAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦd x).continuousAt
  have hlc : Continuous lam := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hip := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := Z)
    (u := lam) (v := Φ) (u' := lam') (v' := phi)
    hlc.continuousOn hΦc.continuousOn
    (by intro x _; exact hd x) (by intro x _; exact hΦd x) (hd'.intervalIntegrable _ _)
    (hphi.intervalIntegrable _ _)
  rw [hip]
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  rw [hΦ0, mul_zero, sub_zero]
  have hneg : ∫ x in (0 : ℝ)..Z, lam' x * Φ x ≤ 0 := by
    have : 0 ≤ ∫ x in (0 : ℝ)..Z, -(lam' x * Φ x) := by
      apply intervalIntegral.integral_nonneg hZ
      intro x hx
      have := mul_nonneg (neg_nonneg.2 (hdn x hx)) (hcum x hx)
      linarith
    rw [intervalIntegral.integral_neg] at this; linarith
  have := mul_nonneg h1 (hcum Z ⟨hZ, le_refl _⟩)
  linarith

/-- Cumulative dominance is preserved by the weight `e^{-cx}`, `c ≥ 0`. -/
theorem weight_maj (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B) (c : ℝ) (hc : 0 ≤ c)
    (hAB : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, A x ≤ ∫ x in (0 : ℝ)..Z, B x)
    (Z : ℝ) (hZ : Z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..Z, Real.exp (-(x * c)) * A x ≤ ∫ x in (0 : ℝ)..Z, Real.exp (-(x * c)) * B x := by
  have hder : ∀ x, HasDerivAt (fun x => Real.exp (-(x * c))) (Real.exp (-(x * c)) * (-c)) x := by
    intro x
    have := ((hasDerivAt_id x).mul_const c).neg.exp
    simpa using this
  have key := abel_nonneg_Z (fun x => Real.exp (-(x * c))) (fun x => Real.exp (-(x * c)) * (-c))
    (fun x => B x - A x) Z hZ.1 hder (by fun_prop)
    (by intro x _; have := Real.exp_pos (-(x * c)); nlinarith)
    (Real.exp_pos _).le (hB.sub hA)
    (by
      intro Z' hZ'
      rw [intervalIntegral.integral_sub (hB.intervalIntegrable _ _) (hA.intervalIntegrable _ _)]
      linarith [hAB Z' ⟨hZ'.1, hZ'.2.trans hZ.2⟩])
  have e : ∫ x in (0 : ℝ)..Z, Real.exp (-(x * c)) * (B x - A x) =
      (∫ x in (0 : ℝ)..Z, Real.exp (-(x * c)) * B x) - ∫ x in (0 : ℝ)..Z, Real.exp (-(x * c)) * A x := by
    rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; ext x; ring
  rw [e] at key; linarith

/-- The patience-2 envelope `g_w`. -/
noncomputable def gF (w x : ℝ) : ℝ := Real.exp (-(x * (2 - w))) + x * Real.exp (-(x * (2 - w)))

/-- The patience-3 envelope `h_{3,w}`. -/
noncomputable def h3F (w x : ℝ) : ℝ := Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2)

/-- Analytic properties needed of an envelope. -/
structure Env (A : ℝ → ℝ) : Prop where
  cont : Continuous A
  der : ∃ dA : ℝ → ℝ, (∀ x, HasDerivAt A (dA x) x) ∧ Continuous dA ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, dA x ≤ 0
  one : 0 ≤ A 1

theorem env_g (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) : Env (gF w) := by
  refine ⟨by unfold gF; fun_prop, ⟨fun x => Real.exp (-(x * (2 - w))) * (1 - (2 - w) * (1 + x)),
    ?_, by fun_prop, ?_⟩, by unfold gF; positivity⟩
  · intro x
    have h1 : HasDerivAt (fun x => Real.exp (-(x * (2 - w)))) (Real.exp (-(x * (2 - w))) * (-(2 - w))) x := by
      have := ((hasDerivAt_id x).mul_const (2 - w)).neg.exp
      simpa using this
    have := h1.add ((hasDerivAt_id x).mul h1)
    unfold gF
    exact this.congr_deriv (by simp; ring)
  · intro x hx
    have := Real.exp_pos (-(x * (2 - w)))
    have : 1 - (2 - w) * (1 + x) ≤ 0 := by nlinarith [hw.2, hx.1]
    nlinarith

theorem env_h3 (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) : Env (h3F w) := by
  refine ⟨by unfold h3F; fun_prop, ⟨fun x => Real.exp (-(x * (3 - w))) *
      ((2 + 4 * x) - (3 - w) * (1 + 2 * x + 2 * x ^ 2)), ?_, by fun_prop, ?_⟩,
    by unfold h3F; positivity⟩
  · intro x
    have h1 : HasDerivAt (fun x => Real.exp (-(x * (3 - w)))) (Real.exp (-(x * (3 - w))) * (-(3 - w))) x := by
      have := ((hasDerivAt_id x).mul_const (3 - w)).neg.exp
      simpa using this
    have hp : HasDerivAt (fun x : ℝ => 1 + 2 * x + 2 * x ^ 2) (2 + 4 * x) x := by
      have := ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).const_mul 2)).add
        ((hasDerivAt_pow 2 x).const_mul 2)
      exact this.congr_deriv (by simp; ring)
    have := h1.mul hp
    unfold h3F
    exact this.congr_deriv (by ring)
  · intro x hx
    have := Real.exp_pos (-(x * (3 - w)))
    have : (2 + 4 * x) - (3 - w) * (1 + 2 * x + 2 * x ^ 2) ≤ 0 := by
      nlinarith [hw.2, hx.1, sq_nonneg x]
    nlinarith

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem attProb_mem (p y : E → ℝ) (aT : ℝ → ℝ) (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1)
    (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (f : E) :
    0 ≤ attProb aT p y f ∧ attProb aT p y f ≤ 1 := by
  have hz0 : 0 ≤ p f * y f := mul_nonneg (hp f).1 (hy f).1
  have hz1 : p f * y f ≤ 1 := by nlinarith [hp f, hy f]
  unfold attProb
  rcases haT with h | h <;> subst h
  · unfold expAtt
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith)⟩
  · unfold linAtt; constructor <;> nlinarith

/-- Analytic properties of the one-sided probability. -/
theorem side_props (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞)
    (aT : ℝ → ℝ) (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V) :
    Continuous (fun x => sideProb G p t y aT e r x) ∧
    (∀ x, HasDerivAt (fun x => sideProb G p t y aT e r x)
      (deriv (fun x => sideProb G p t y aT e r x) x) x) ∧
    Continuous (deriv (fun x => sideProb G p t y aT e r x)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, deriv (fun x => sideProb G p t y aT e r x) x ≤ 0) ∧
    0 ≤ sideProb G p t y aT e r 1 := by
  have heq : (fun x => sideProb G p t y aT e r x) = fun x =>
      ∑ F ∈ (otherIncident G e r).powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r),
        (∏ f ∈ F, x * y f * attProb aT p y f * (1 - p f)) *
          ∏ f ∈ otherIncident G e r \ F, (1 - x * y f * attProb aT p y f) := by
    funext x; exact sideProb_eq_sum G p t y aT e r x
  have hcd : ContDiff ℝ 1 (fun x => sideProb G p t y aT e r x) := by
    rw [heq]; fun_prop
  have hdiff : Differentiable ℝ (fun x => sideProb G p t y aT e r x) :=
    hcd.differentiable (by norm_num)
  have ha := attProb_mem p y aT hp hy haT
  refine ⟨hcd.continuous, fun x => (hdiff x).hasDerivAt, hcd.continuous_deriv (by norm_num), ?_, ?_⟩
  · intro x hx
    have hanti : AntitoneOn (fun x => sideProb G p t y aT e r x) (Set.Icc (0 : ℝ) 1) := by
      intro a ha' b hb hab
      exact (sideProb_antitone G p y t aT hp hy ha e r a b ha'.1 hab hb.2).2.1
    have h1 := hanti.derivWithin_nonpos (x := x)
    rwa [(hdiff x).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)] at h1
  · exact (sideProb_antitone G p y t aT hp hy ha e r 1 1 zero_le_one le_rfl le_rfl).1

/-- Combination of two one-sided cumulative envelopes. -/
theorem combine (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞)
    (aT : ℝ → ℝ) (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (u v : V)
    (Au Av : ℝ → ℝ) (hAu : Env Au) (hAv : Env Av)
    (hmu : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, Au x ≤ ∫ x in (0 : ℝ)..Z, sideProb G p t y aT e u x)
    (hmv : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, Av x ≤ ∫ x in (0 : ℝ)..Z, sideProb G p t y aT e v x) :
    ∫ x in (0 : ℝ)..1, Au x * Av x ≤
      ∫ x in (0 : ℝ)..1, sideProb G p t y aT e u x * sideProb G p t y aT e v x := by
  obtain ⟨cu, hdu, hdcu, hdnu, h1u⟩ := side_props G p y t aT hp hy haT e u
  obtain ⟨cv, -, -, -, -⟩ := side_props G p y t aT hp hy haT e v
  obtain ⟨dAv, hdAv, hdAvc, hdAvn⟩ := hAv.der
  exact majorization_product (fun x => sideProb G p t y aT e u x) Au
    (fun x => sideProb G p t y aT e v x) Av
    (deriv (fun x => sideProb G p t y aT e u x)) dAv
    cu (fun x _ => hdu x) (hdcu.intervalIntegrable _ _) hdnu h1u
    hAv.cont (fun x _ => hdAv x) (hdAvc.intervalIntegrable _ _) hdAvn hAv.one
    hAu.cont cv hmu hmv

theorem exp_mul_exp (a b x : ℝ) :
    Real.exp (-(x * a)) * Real.exp (-(x * b)) = Real.exp (-(x * (a + b))) := by
  rw [← Real.exp_add]; congr 1; ring

/-- One-sided envelope: either `g_w` or `h_{3,w}` is cumulatively dominated by the side
probability at an endpoint `r` of `e`. -/
theorem side_env (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞)
    (aT : ℝ → ℝ) (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : LPFeasible G p t y)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V) (hr : r ∈ G.ends e)
    (ht : 2 ≤ t r) :
    (∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, gF (p e * y e) x ≤
        ∫ x in (0 : ℝ)..Z, sideProb G p t y aT e r x) ∨
    (∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, h3F (p e * y e) x ≤
        ∫ x in (0 : ℝ)..Z, sideProb G p t y aT e r x) := by
  set w := p e * y e with hw
  have hy01 : ∀ f, 0 ≤ y f ∧ y f ≤ 1 := hy.1
  obtain ⟨cS, -, -, -, -⟩ := side_props G p y t aT hp hy01 haT e r
  have hw0 : 0 ≤ w := mul_nonneg (hp e).1 (hy01 e).1
  have hw1 : w ≤ 1 := by nlinarith [hp e, hy01 e]
  -- e^{-x(1-w)} P_3 = h3
  have hP3 : ∀ x : ℝ, Real.exp (-(x * (1 - w))) * ∑ k ∈ Finset.range 3,
      Real.exp (-(x * 2)) * (x * 2) ^ k / (k.factorial : ℝ) = h3F w x := by
    intro x
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    unfold h3F
    have := exp_mul_exp (1 - w) 2 x
    have e3 : (1 - w) + 2 = 3 - w := by ring
    rw [e3] at this
    rw [← this]; push_cast; ring
  by_cases hcase : t r = ⊤
  · -- t r = ⊤
    right
    intro Z hZ
    apply intervalIntegral.integral_mono_on hZ.1
    · apply Continuous.intervalIntegrable; unfold h3F; fun_prop
    · exact cS.intervalIntegrable _ _
    intro x hx
    have hx1 : x ≤ 1 := hx.2.trans hZ.2
    have htop := sideProb_top_lower G p y t aT hp hy01 haT e r hcase x hx.1 hx1
    -- budget: ∑_{E(r)} p y ≤ 1 - w
    have hsum : ∑ f ∈ otherIncident G e r, p f * y f ≤ 1 - w := by
      have hLP := hy.2.1 r
      have hmem : e ∈ incident G r := by simp [incident, hr]
      have : ∑ f ∈ incident G r, y f * p f =
          y e * p e + ∑ f ∈ otherIncident G e r, p f * y f := by
        unfold otherIncident
        rw [← Finset.add_sum_erase _ _ hmem]
        congr 1; apply Finset.sum_congr rfl; intro f _; ring
      rw [this] at hLP; rw [hw]; linarith
    have hS : 0 ≤ ∑ f ∈ otherIncident G e r, p f * y f :=
      Finset.sum_nonneg fun f _ => mul_nonneg (hp f).1 (hy01 f).1
    have h1 : Real.exp (-(x * (1 - w))) ≤ Real.exp (-(x * ∑ f ∈ otherIncident G e r, p f * y f)) := by
      apply Real.exp_le_exp.2; nlinarith [hx.1]
    have h2 : h3F w x ≤ Real.exp (-(x * (1 - w))) := by
      rw [← hP3 x]
      have hP : ∑ k ∈ Finset.range 3, Real.exp (-(x * 2)) * (x * 2) ^ k / (k.factorial : ℝ) ≤ 1 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        have hex := Real.sum_le_exp_of_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x * 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hex
        have hpos := Real.exp_pos (-(x * 2))
        have hinv : Real.exp (-(x * 2)) * Real.exp (x * 2) = 1 := by
          rw [← Real.exp_add]; simp
        push_cast
        nlinarith
      have := Real.exp_pos (-(x * (1 - w)))
      nlinarith
    linarith
  · -- t r = n
    obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.1 hcase
    have hcase : t r = n := hn'.symm
    have hn : 2 ≤ n := by
      have : (2 : ℕ∞) ≤ (n : ℕ∞) := by rw [← hcase]; exact ht
      exact_mod_cast this
    have hK1 : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, Real.exp (-(x * (1 - w))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(x * ((n : ℝ) - 1))) * (x * ((n : ℝ) - 1)) ^ k / (k.factorial : ℝ)
        ≤ ∫ x in (0 : ℝ)..Z, sideProb G p t y aT e r x := fun Z hZ =>
      side_majorization G p y t aT hp hy haT e r hr n hn hcase Z hZ.1 hZ.2
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · -- n = 2
      have hn2 : n = 2 := by omega
      subst hn2
      left
      intro Z hZ
      refine le_trans (le_of_eq ?_) (hK1 Z hZ)
      apply intervalIntegral.integral_congr
      intro x _
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      unfold gF
      have := exp_mul_exp (1 - w) ((2 : ℕ) - 1 : ℝ) x
      have e2 : (1 - w) + ((2 : ℕ) - 1 : ℝ) = 2 - w := by push_cast; ring
      rw [e2] at this
      rw [← this]; push_cast; ring
    · right
      intro Z hZ
      have hK5 := fun Z' (hZ' : Z' ∈ Set.Icc (0 : ℝ) 1) =>
        poisson_majorization n h3 Z' hZ'.1 hZ'.2
      have hW := weight_maj
        (fun x => ∑ k ∈ Finset.range 3, Real.exp (-(x * 2)) * (x * 2) ^ k / (k.factorial : ℝ))
        (fun x => ∑ k ∈ Finset.range n,
          Real.exp (-(x * ((n : ℝ) - 1))) * (x * ((n : ℝ) - 1)) ^ k / (k.factorial : ℝ))
        (by fun_prop) (by fun_prop) (1 - w) (by linarith) hK5 Z hZ
      refine le_trans (le_of_eq ?_) (le_trans hW (hK1 Z hZ))
      apply intervalIntegral.integral_congr
      intro x _
      exact (hP3 x).symm

end OfflineStochMatch.Attenuation.RelaxedAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.RelaxedAux in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (hG : Function.Injective G.ends)
    (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (ht : ∀ v, 2 ≤ t v) (hy : LPFeasible G p t y)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (u v : V)
    (huv : G.ends e = s(u, v)) :
    betaStar ≤ aT (p e * y e) *
      ∫ x in (0 : ℝ)..1, sideProb G p t y aT e u x * sideProb G p t y aT e v x := by
  set w := p e * y e with hw
  have hy01 : ∀ f, 0 ≤ y f ∧ y f ≤ 1 := hy.1
  have hw0 : 0 ≤ w := mul_nonneg (hp e).1 (hy01 e).1
  have hw1 : w ≤ 1 := by nlinarith [hp e, hy01 e]
  have hwI : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hw0, hw1⟩
  have hu : u ∈ G.ends e := by rw [huv]; exact Sym2.mem_mk_left u v
  have hv : v ∈ G.ends e := by rw [huv]; exact Sym2.mem_mk_right u v
  have haw : 0 ≤ aT w := by
    rcases haT with h | h <;> subst h
    · exact (Real.exp_pos _).le
    · unfold linAtt; linarith
  -- pair bound for envelopes
  have pair : ∀ Au Av : ℝ → ℝ, (Au = gF w ∨ Au = h3F w) → (Av = gF w ∨ Av = h3F w) →
      betaStar ≤ aT w * ∫ x in (0 : ℝ)..1, Au x * Av x := by
    intro Au Av hAu hAv
    rcases hAu with rfl | rfl <;> rcases hAv with rfl | rfl
    · have := (eq_22 aT haT).1 w hwI
      refine this.trans (le_of_eq ?_)
      congr 1; apply intervalIntegral.integral_congr; intro x _; unfold gF; ring
    · exact eq_23_tv3 aT haT w hwI
    · have := eq_23_tv3 aT haT w hwI
      refine this.trans (le_of_eq ?_)
      congr 1; apply intervalIntegral.integral_congr; intro x _; unfold gF h3F; ring
    · have := eq_12_t33 aT haT w hwI
      refine this.trans (le_of_eq ?_)
      congr 1; apply intervalIntegral.integral_congr; intro x _; unfold h3F; ring
  have envOf : ∀ A : ℝ → ℝ, (A = gF w ∨ A = h3F w) → Env A := by
    intro A hA; rcases hA with rfl | rfl
    · exact env_g w hwI
    · exact env_h3 w hwI
  have side : ∀ r, r ∈ G.ends e → ∃ A : ℝ → ℝ, (A = gF w ∨ A = h3F w) ∧
      ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, A x ≤ ∫ x in (0 : ℝ)..Z, sideProb G p t y aT e r x := by
    intro r hr
    rcases side_env G p y t aT hp hy haT e r hr (ht r) with h | h
    · exact ⟨gF w, Or.inl rfl, h⟩
    · exact ⟨h3F w, Or.inr rfl, h⟩
  obtain ⟨Au, hAu, hmu⟩ := side u hu
  obtain ⟨Av, hAv, hmv⟩ := side v hv
  have hc := combine G p y t aT hp hy01 haT e u v Au Av (envOf Au hAu) (envOf Av hAv) hmu hmv
  have := pair Au Av hAu hAv
  exact this.trans (mul_le_mul_of_nonneg_left hc haw)
