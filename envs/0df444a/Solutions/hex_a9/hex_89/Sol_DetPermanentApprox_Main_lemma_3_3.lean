-- Prove2me | solution 1 for DetPermanentApprox.Main.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:03:53.695213+00:00
-- url     : https://prove2.me/submissions/2750e3ae-a5f8-4844-9882-d4014072a2f9

import Mathlib
import Definitions.hex_97.hex_e7.Def_DetPermanentApprox_Main_Analysis
import Theorems.hex_db.hex_1c.Thm_DetPermanentApprox_Main_lemma_3_5_ratio_bounds

section Part_tc

open scoped BigOperators
open Nat

namespace TaylorWork

/-- Taylor coefficients at `0` of a function `ℂ → ℂ`, as a formal power series. -/
noncomputable def tc (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n ! : ℂ)

lemma coeff_tc (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (tc f) = iteratedDeriv n f 0 / (n ! : ℂ) := by
  simp [tc]

lemma tc_congr {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) : tc f = tc g := by
  ext n
  rw [coeff_tc, coeff_tc, (h.iteratedDeriv n).eq_of_nhds]

lemma tc_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tc (fun z => f z + g z) = tc f + tc g := by
  ext n
  simp only [coeff_tc, map_add]
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

lemma tc_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tc (fun z => f z - g z) = tc f - tc g := by
  ext n
  simp only [coeff_tc, map_sub]
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

lemma tc_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tc (fun z => f z * g z) = tc f * tc g := by
  ext n
  rw [coeff_tc, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [coeff_tc]
  have h1 : (n.choose i : ℂ) = (n ! : ℂ) / ((i ! : ℂ) * ((n - i) ! : ℂ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hi', Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hi')
      (by exact_mod_cast (Nat.mul_pos i.factorial_pos (n - i).factorial_pos).ne')]
    push_cast; ring
  rw [h1]
  have : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have : (i ! : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have : ((n - i) ! : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  field_simp

lemma tc_const (c : ℂ) : tc (fun _ => c) = PowerSeries.C c := by
  ext n
  rw [coeff_tc, iteratedDeriv_const, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

lemma tc_id : tc (fun z => z) = PowerSeries.X := by
  ext n
  rw [coeff_tc, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  split_ifs with h <;> simp [h]

end TaylorWork

namespace TaylorWork

/-- The series `ρ (X + X² + X³ + ⋯)`. -/
noncomputable def Tser {R : Type} [CommRing R] (ρ : R) : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 0 else ρ

lemma Tser_mul_one_sub {R : Type} [CommRing R] (ρ : R) :
    Tser ρ * (1 - PowerSeries.X) = PowerSeries.C ρ * PowerSeries.X := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases n with _ | n
  · simp [Tser]
  · rw [PowerSeries.coeff_succ_mul_X]
    rcases n with _ | n <;> simp [Tser]


lemma analyticAt_tauFun (ρ : ℂ) : AnalyticAt ℂ (fun z : ℂ => ρ * z / (1 - z)) 0 := by
  apply AnalyticAt.div (by fun_prop) (by fun_prop)
  simp

lemma tc_tauFun (ρ : ℂ) : tc (fun z : ℂ => ρ * z / (1 - z)) = Tser ρ := by
  have h1 : tc (fun z : ℂ => (ρ * z / (1 - z)) * (1 - z)) = tc (fun z : ℂ => ρ * z) := by
    apply tc_congr
    have : ∀ᶠ z in nhds (0:ℂ), z ≠ 1 := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [this] with z hz
    rw [div_mul_cancel₀]
    exact sub_ne_zero.mpr (Ne.symm hz)
  have h3 : tc (fun z : ℂ => 1 - z) = 1 - PowerSeries.X := by
    rw [tc_sub (f := fun _ => 1) (g := fun z => z) analyticAt_const (by fun_prop), tc_const, tc_id,
      map_one]
  rw [tc_mul (analyticAt_tauFun ρ) (by fun_prop), h3] at h1
  have h2 : tc (fun z : ℂ => ρ * z) = PowerSeries.C ρ * PowerSeries.X := by
    rw [tc_mul (f := fun _ => ρ) (g := fun z => z) analyticAt_const (by fun_prop), tc_const, tc_id]
  rw [h2, ← Tser_mul_one_sub] at h1
  have hne : (1 - PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff) h
    simp at this
  exact mul_right_cancel₀ hne h1

/-- Taylor series of a function holomorphic on the unit disc, evaluated inside. -/
lemma hasSum_tc {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z : ℂ}
    (hz : z ∈ Metric.ball (0:ℂ) r) :
    HasSum (fun n => PowerSeries.coeff n (tc f) * z ^ n) (f z) := by
  have := Complex.hasSum_taylorSeries_on_ball hf hz
  refine this.congr_fun ?_
  intro n
  rw [coeff_tc, sub_zero, smul_eq_mul, smul_eq_mul]
  field_simp

/-- Cauchy estimate for the Taylor coefficients. -/
lemma norm_coeff_tc_le {f : ℂ → ℂ} {r R C : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hR : 0 < R) (hRr : R < r) (hC : ∀ z ∈ Metric.sphere (0:ℂ) R, ‖f z‖ ≤ C) (n : ℕ) :
    ‖PowerSeries.coeff n (tc f)‖ ≤ C / R ^ n := by
  have hd : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (hf.mono (Metric.closedBall_subset_ball hRr)).diffContOnCl_ball le_rfl
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hd hC
  rw [coeff_tc, norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos)]
  calc ‖iteratedDeriv n f 0‖ ≤ n ! * C / R ^ n := this
    _ = C / R ^ n * n ! := by ring

/-- Tail estimate: the error of the degree-`m` Taylor polynomial at a real point `x`, `0 ≤ x < R`. -/
lemma norm_tail_le {f : ℂ → ℂ} {r R C x : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hR : 0 < R) (hRr : R < r) (hC : ∀ z ∈ Metric.sphere (0:ℂ) R, ‖f z‖ ≤ C)
    (hx0 : 0 ≤ x) (hxR : x < R) (m : ℕ) :
    ‖f x - ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff n (tc f) * (x : ℂ) ^ n‖ ≤
      C * (x / R) ^ (m + 1) / (1 - x / R) := by
  have hxr : (x : ℂ) ∈ Metric.ball (0:ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx0]
    linarith
  have hs := hasSum_tc hf hxr
  have htail := (hasSum_nat_add_iff' (m + 1)).mpr hs
  have hq0 : 0 ≤ x / R := div_nonneg hx0 hR.le
  have hq1 : x / R < 1 := (div_lt_one hR).mpr hxR
  have hgeom : HasSum (fun n => C * (x / R) ^ (m + 1) * (x / R) ^ n)
      (C * (x / R) ^ (m + 1) * (1 - x / R)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have := htail.norm_le_of_bounded hgeom (fun n => ?_)
  · simpa [div_eq_mul_inv] using this
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
    have hc := norm_coeff_tc_le hf hR hRr hC (n + (m + 1))
    calc ‖PowerSeries.coeff (n + (m + 1)) (tc f)‖ * x ^ (n + (m + 1))
        ≤ C / R ^ (n + (m + 1)) * x ^ (n + (m + 1)) := by gcongr
      _ = C * (x / R) ^ (m + 1) * (x / R) ^ n := by
        rw [div_pow, div_pow, pow_add, pow_add]
        field_simp
        ring

end TaylorWork

end Part_tc

section Part_formal

open scoped BigOperators

namespace TaylorWork

open PowerSeries

set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- Apply a derivation coefficientwise to a power series. -/
noncomputable def Dhat (D : Derivation ℚ A A) (F : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => D (coeff n F)

/-- The Euler operator `X d/dX`. -/
noncomputable def theta (F : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => (n : A) * coeff n F

@[simp] lemma coeff_Dhat (D : Derivation ℚ A A) (F : PowerSeries A) (n : ℕ) :
    coeff n (Dhat D F) = D (coeff n F) := by simp [Dhat]

@[simp] lemma coeff_theta (F : PowerSeries A) (n : ℕ) :
    coeff n (theta F) = (n : A) * coeff n F := by simp [theta]

lemma Dhat_add (D : Derivation ℚ A A) (F G : PowerSeries A) :
    Dhat D (F + G) = Dhat D F + Dhat D G := by ext n; simp

lemma Dhat_sub (D : Derivation ℚ A A) (F G : PowerSeries A) :
    Dhat D (F - G) = Dhat D F - Dhat D G := by ext n; simp

lemma Dhat_mul (D : Derivation ℚ A A) (F G : PowerSeries A) :
    Dhat D (F * G) = Dhat D F * G + F * Dhat D G := by
  ext n
  simp only [coeff_Dhat, coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma theta_add (F G : PowerSeries A) : theta (F + G) = theta F + theta G := by
  ext n; simp [mul_add]

lemma theta_sub (F G : PowerSeries A) : theta (F - G) = theta F - theta G := by
  ext n; simp [mul_sub]

lemma theta_mul (F G : PowerSeries A) : theta (F * G) = theta F * G + F * theta G := by
  ext n
  simp only [coeff_theta, coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]; push_cast; ring

lemma theta_Dhat (D : Derivation ℚ A A) (F : PowerSeries A) :
    theta (Dhat D F) = Dhat D (theta F) := by
  ext n
  simp only [coeff_theta, coeff_Dhat]
  rw [show (n : A) * coeff n F = (n : ℚ) • coeff n F by rw [Algebra.smul_def]; simp,
    D.map_smul, Algebra.smul_def]
  simp

lemma eq_zero_of_theta_eq_mul {L Y : PowerSeries A} (hL : constantCoeff L = 0)
    (hY : constantCoeff Y = 0) (h : theta Y = theta L * Y) : Y = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using hY
    · have hc := congrArg (coeff (n + 1)) h
      rw [coeff_theta, coeff_mul, Finset.sum_eq_zero] at hc
      · simp only [map_zero]
        have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have : ((n + 1 : ℕ) : ℚ) • coeff (n + 1) Y = 0 := by
          rw [Algebra.smul_def]; simpa using hc
        exact (smul_eq_zero.mp this).resolve_left hn
      · intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rcases p with ⟨i, j⟩
        simp only at hp ⊢
        rcases i with _ | i
        · simp [hL]
        · rw [ih j (by omega)]; simp

/-- The formal-logarithm derivation identity: if `θL · S = θS` with `S(0) = 1` and `L(0) = 0`,
then `D̂L · S = D̂S` for every derivation `D` of the coefficient ring. -/
lemma Dhat_log_identity (D : Derivation ℚ A A) {S L : PowerSeries A}
    (hS : constantCoeff S = 1) (hL : constantCoeff L = 0) (h : theta L * S = theta S) :
    Dhat D L * S = Dhat D S := by
  have hY := eq_zero_of_theta_eq_mul (Y := Dhat D L * S - Dhat D S) hL ?_ ?_
  · exact sub_eq_zero.mp hY
  · have h0 : ∀ F : PowerSeries A, constantCoeff (Dhat D F) = D (constantCoeff F) := by
      intro F; rw [← coeff_zero_eq_constantCoeff_apply, coeff_Dhat, coeff_zero_eq_constantCoeff_apply]
    simp [h0, hS, hL]
  · have h1 := congrArg (Dhat D) h
    rw [Dhat_mul, ← theta_Dhat, ← theta_Dhat] at h1
    rw [theta_sub, theta_mul, ← h]
    linear_combination h1

end TaylorWork

end Part_formal

section Part_poly

open scoped BigOperators

namespace TaylorWork

open DetPermanentApprox.Main MvPolynomial

set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Euler derivation `X_f ∂/∂X_f`. -/
noncomputable def Dv (f : E) : Derivation ℚ (MvPolynomial E ℚ) (MvPolynomial E ℚ) :=
  (X f : MvPolynomial E ℚ) • pderiv f

/-- Signed Euler derivation `Σ σ_f X_f ∂/∂X_f`. -/
noncomputable def Ds (σ : E → ℚ) : Derivation ℚ (MvPolynomial E ℚ) (MvPolynomial E ℚ) :=
  ∑ f, σ f • Dv f

lemma Dv_apply (f : E) (P : MvPolynomial E ℚ) : Dv f P = X f * pderiv f P := by
  simp [Dv]

lemma Dv_monomial (f : E) (μ : E →₀ ℕ) (a : ℚ) :
    Dv f (monomial μ a : MvPolynomial E ℚ) = monomial μ ((μ f : ℚ) * a) := by
  rw [Dv_apply, pderiv_monomial]
  by_cases h : μ f = 0
  · simp [h]
  · rw [X, monomial_mul, one_mul, add_tsub_cancel_of_le, mul_comm]
    rw [Finsupp.single_le_iff]
    omega

lemma derivation_sum_apply (D : E → Derivation ℚ (MvPolynomial E ℚ) (MvPolynomial E ℚ))
    (P : MvPolynomial E ℚ) : (∑ f, D f) P = ∑ f, D f P := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

lemma Ds_eq_sum (σ : E → ℚ) (P : MvPolynomial E ℚ) : Ds σ P = ∑ f, σ f • Dv f P := by
  simp only [Ds, derivation_sum_apply, Derivation.smul_apply]

lemma Ds_monomial (σ : E → ℚ) (μ : E →₀ ℕ) (a : ℚ) :
    Ds σ (monomial μ a : MvPolynomial E ℚ) = monomial μ ((∑ f, σ f * μ f) * a) := by
  rw [Ds_eq_sum]
  simp only [Dv_monomial, smul_monomial, smul_eq_mul]
  rw [← map_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun f _ => by ring

/-- Two linear maps that act diagonally on monomials commute. -/
lemma Dv_comm (f g : E) (P : MvPolynomial E ℚ) : Dv f (Dv g P) = Dv g (Dv f P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ a => simp only [Dv_monomial]; congr 1; ring
  | add p q hp hq => simp only [map_add, hp, hq]

lemma Ds_Dv_comm (σ : E → ℚ) (f : E) (P : MvPolynomial E ℚ) : Ds σ (Dv f P) = Dv f (Ds σ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ a => simp only [Dv_monomial, Ds_monomial]; congr 1; ring
  | add p q hp hq => simp only [map_add, hp, hq]

lemma Dv_X (f g : E) : Dv f (X g : MvPolynomial E ℚ) = if f = g then X g else 0 := by
  rw [Dv_apply, pderiv_X]
  by_cases h : f = g
  · subst h; simp
  · simp [h]

lemma Ds_X (σ : E → ℚ) (g : E) : Ds σ (X g : MvPolynomial E ℚ) = C (σ g) * X g := by
  rw [Ds_eq_sum]
  simp only [Dv_X, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [smul_eq_C_mul]

lemma Dv_C (f : E) (q : ℚ) : Dv f (C q : MvPolynomial E ℚ) = 0 := by
  rw [Dv_apply]; simp


lemma Dv_prod (e : E) (M : Finset E) :
    Dv e (∏ f ∈ M, (X f : MvPolynomial E ℚ)) = if e ∈ M then ∏ f ∈ M, X f else 0 := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Dv_X, smul_eq_mul, smul_eq_mul]
    by_cases hea : e = a
    · subst hea
      simp [ha]
      ring
    · simp only [hea, if_false, mul_zero, add_zero, Finset.mem_insert, false_or]
      split_ifs <;> ring

lemma Ds_prod (σ : E → ℚ) (M : Finset E) :
    Ds σ (∏ f ∈ M, (X f : MvPolynomial E ℚ)) = C (∑ f ∈ M, σ f) * ∏ f ∈ M, X f := by
  rw [Ds_eq_sum]
  simp only [Dv_prod, smul_ite, smul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_eq_C_mul]

open Classical in
/-- Matching polynomial of the matchings all of whose vertices lie in `S`. -/
noncomputable def ZPS (G : DetPermanentApprox.Main.Graph V E) (S : Finset V) : MvPolynomial E ℚ :=
  ∑ M : Matching G, if ∀ e ∈ M.val, ∀ v ∈ G.ends e, v ∈ S then ∏ e ∈ M.val, X e else 0

lemma aeval_ZPS {B : Type} [CommRing B] [Algebra ℚ B] (G : DetPermanentApprox.Main.Graph V E)
    (S : Finset V) (w : E → B) :
    aeval w (ZPS G S) = ∑ M : Matching G,
      if ∀ e ∈ M.val, ∀ v ∈ G.ends e, v ∈ S then ∏ e ∈ M.val, w e else 0 := by
  classical
  rw [ZPS, map_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  split_ifs <;> simp [map_prod]

lemma complexZ_eq_aeval (G : DetPermanentApprox.Main.Graph V E) (S : Finset V) (w : E → ℂ) :
    complexZ G S w = aeval w (ZPS G S) := by
  rw [aeval_ZPS, complexZ]

lemma Z_eq_aeval (G : DetPermanentApprox.Main.Graph V E) (w : E → ℝ) :
    Z G w = aeval w (ZPS G Finset.univ) := by
  classical
  rw [aeval_ZPS]
  simp only [Finset.mem_univ, implies_true, if_true]
  show MaxEntOCRS.partitionFn G w = _
  rw [MaxEntOCRS.partitionFn]
  simp only [MaxEntOCRS.mdWeight]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun M => by simp) (fun M => ∏ e ∈ M, w e)

/-- Removing the vertices `u, v` of an edge `e`: `X_e ∂_e Z = X_e Z_{G - u - v}`. -/
lemma Dv_ZPS_univ (G : DetPermanentApprox.Main.Graph V E) (e : E) (u v : V)
    (huv : G.ends e = s(u, v)) :
    Dv e (ZPS G Finset.univ) = X e * ZPS G ((Finset.univ.erase u).erase v) := by
  classical
  have hne : u ≠ v := by
    intro h; have := G.loopless e; rw [huv, h] at this; exact this (Sym2.mk_isDiag_iff.mpr rfl)
  rw [ZPS, ZPS, map_sum, Finset.mul_sum]
  simp only [Finset.mem_univ, implies_true, if_true, Dv_prod, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hu : u ∈ G.ends e := by rw [huv]; exact Sym2.mem_mk_left u v
  have hv : v ∈ G.ends e := by rw [huv]; exact Sym2.mem_mk_right u v
  have hends : ∀ x, x ∈ G.ends e ↔ x = u ∨ x = v := by intro x; rw [huv, Sym2.mem_iff]
  refine Finset.sum_bij' (fun M hM => ⟨M.val.erase e, fun a ha b hb hab x hxa hxb =>
      M.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab x hxa hxb⟩)
    (fun M hM => ⟨insert e M.val, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · -- insert e M is a matching
    have hM' := (Finset.mem_filter.mp hM).2
    intro a ha b hb hab x hxa hxb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · have := hM' b hb x hxb
      rcases (hends x).mp hxa with rfl | rfl <;> simp at this
    · have := hM' a ha x hxa
      rcases (hends x).mp hxb with rfl | rfl <;> simp at this
    · exact M.2 a ha b hb hab x hxa hxb
  · intro M hM
    have heM := (Finset.mem_filter.mp hM).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro a ha x hx
    have hae : a ≠ e := Finset.ne_of_mem_erase ha
    have haM := Finset.mem_of_mem_erase ha
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, Finset.mem_univ _⟩
    · rintro rfl; exact M.2 e heM a haM (Ne.symm hae) x hv hx
    · rintro rfl; exact M.2 e heM a haM (Ne.symm hae) x hu hx
  · intro M hM
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
  · intro M hM
    have heM := (Finset.mem_filter.mp hM).2
    apply Subtype.ext
    exact Finset.insert_erase heM
  · intro M hM
    have hM' := (Finset.mem_filter.mp hM).2
    apply Subtype.ext
    apply Finset.erase_insert
    intro he
    have := hM' e he u hu
    simp at this
  · intro M hM
    have heM := (Finset.mem_filter.mp hM).2
    exact (Finset.mul_prod_erase _ _ heM).symm


/-! ### The Taylor coefficients `λ_ℓ` and `s_ℓ` as formal power series -/

lemma length_lambdaCoefficients (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) :
    (lambdaCoefficients G K m).length = m := by
  induction m with
  | zero => simp [lambdaCoefficients]
  | succ m ih => simp [lambdaCoefficients, ih]

/-- `λ_n` (with `λ_0 = 0`). -/
noncomputable def lam (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (n : ℕ) : MvPolynomial E ℚ :=
  if n = 0 then 0 else (lambdaCoefficients G K n).getD (n - 1) 0

lemma getD_lambdaCoefficients (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m j : ℕ)
    (hj : j < m) : (lambdaCoefficients G K m).getD j 0 = lam G K (j + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [← ih h]
      simp only [lambdaCoefficients]
      rw [List.getD_append _ _ _ _ (by rw [length_lambdaCoefficients]; exact h)]
    · subst h
      simp [lam]

lemma lam_succ (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (l : ℕ) :
    lam G K (l + 1) = sCoefficient G K (l + 1) -
      C (1 / ((l + 1 : ℕ) : ℚ)) * ∑ j ∈ Finset.range l,
        C ((j + 1 : ℕ) : ℚ) * lam G K (j + 1) * sCoefficient G K (l - j) := by
  rw [lam, if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel]
  simp only [lambdaCoefficients]
  rw [List.getD_append_right _ _ _ _ (by rw [length_lambdaCoefficients])]
  simp only [length_lambdaCoefficients, Nat.sub_self, List.getD_cons_zero]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [getD_lambdaCoefficients G K l j (Finset.mem_range.mp hj)]

noncomputable def sser (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) :
    PowerSeries (MvPolynomial E ℚ) :=
  PowerSeries.mk fun n => if n = 0 then 1 else sCoefficient G K n

noncomputable def Lser (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) :
    PowerSeries (MvPolynomial E ℚ) :=
  PowerSeries.mk (lam G K)

lemma recurrence (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) :
    theta (Lser G K) * sser G K = theta (sser G K) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_theta, Lser, sser, PowerSeries.coeff_mk]
  rcases n with _ | l
  · simp [lam]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, if_true, mul_one, Nat.cast_zero, zero_mul, add_zero,
      Nat.succ_ne_zero, if_false]
    have hmid : ∑ j ∈ Finset.range l,
        ((j + 1 : ℕ) : MvPolynomial E ℚ) * lam G K (j + 1) *
          (if l + 1 - (j + 1) = 0 then 1 else sCoefficient G K (l + 1 - (j + 1))) =
        ∑ j ∈ Finset.range l,
          C ((j + 1 : ℕ) : ℚ) * lam G K (j + 1) * sCoefficient G K (l - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl := Finset.mem_range.mp hj
      rw [if_neg (by omega), show l + 1 - (j + 1) = l - j by omega, map_natCast]
    rw [hmid, lam_succ]
    have hl : (C (1 / ((l + 1 : ℕ) : ℚ)) : MvPolynomial E ℚ) * ((l + 1 : ℕ) : MvPolynomial E ℚ) = 1 := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial E ℚ), ← map_mul]
      rw [one_div, inv_mul_cancel₀ (by positivity), map_one]
    generalize (∑ j ∈ Finset.range l,
          (C ((j + 1 : ℕ) : ℚ) : MvPolynomial E ℚ) * lam G K (j + 1) * sCoefficient G K (l - j)) = Ssum
    linear_combination (-Ssum) * hl

lemma constantCoeff_sser (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) :
    PowerSeries.constantCoeff (sser G K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sser, PowerSeries.coeff_mk]; simp

lemma constantCoeff_Lser (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) :
    PowerSeries.constantCoeff (Lser G K) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Lser, PowerSeries.coeff_mk]; simp [lam]


/-! ### The substitution `X_e ↦ X_e τ(z)` at the level of formal power series -/

lemma Tser_eq {R : Type} [CommRing R] (c : R) :
    Tser c = PowerSeries.C c * PowerSeries.X + Tser c * PowerSeries.X := by
  have := Tser_mul_one_sub c
  linear_combination this

lemma constantCoeff_Tser {R : Type} [CommRing R] (c : R) : PowerSeries.constantCoeff (Tser c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Tser, PowerSeries.coeff_mk]; simp

lemma coeff_succ_mul_Tser {R : Type} [CommRing R] (c : R) (F : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (F * Tser c) = c * PowerSeries.coeff n F +
      PowerSeries.coeff n (F * Tser c) := by
  conv_lhs => rw [Tser_eq c]
  rw [mul_add, ← mul_assoc, ← mul_assoc, map_add, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_succ_mul_X, mul_comm F, PowerSeries.coeff_C_mul]

lemma coeff_zero_mul_Tser {R : Type} [CommRing R] (c : R) (F : PowerSeries R) :
    PowerSeries.coeff 0 (F * Tser c) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_Tser, mul_zero]

lemma coeff_Tser_pow {R : Type} [CommRing R] (c : R) (k n : ℕ) :
    PowerSeries.coeff n (Tser c ^ (k + 1)) = if n = 0 then 0 else c ^ (k + 1) * ((n - 1).choose k : R) := by
  induction k generalizing n with
  | zero =>
    rw [zero_add, pow_one, Tser, PowerSeries.coeff_mk]
    split_ifs <;> simp
  | succ k ih =>
    induction n with
    | zero => rw [pow_succ, coeff_zero_mul_Tser]; simp
    | succ n ihn =>
      rw [pow_succ, coeff_succ_mul_Tser, ← pow_succ, ihn, ih]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rcases n with _ | n
      · simp
      · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ' n k]
        push_cast; ring

lemma coeff_Tser_pow' {R : Type} [CommRing R] (c : R) (k n : ℕ) :
    PowerSeries.coeff n (Tser c ^ k) =
      if k = 0 then (if n = 0 then 1 else 0) else
        if n = 0 then 0 else c ^ k * ((n - 1).choose (k - 1) : R) := by
  rcases k with _ | k
  · simp [PowerSeries.coeff_one]
  · rw [coeff_Tser_pow]; simp

/-- The substitution `X_e ↦ X_e · τ`, `τ = ρ(X + X² + ⋯)`. -/
noncomputable def Psi (K : ℚ) : MvPolynomial E ℚ →ₐ[ℚ] PowerSeries (MvPolynomial E ℚ) :=
  aeval fun i => PowerSeries.C (X i) * Tser (C (rho K))

lemma Psi_X (K : ℚ) (i : E) : Psi K (X i) = PowerSeries.C (X i) * Tser (C (rho K)) := by
  simp [Psi]

lemma Psi_prod (K : ℚ) (M : Finset E) :
    Psi K (∏ f ∈ M, X f) = PowerSeries.C (∏ f ∈ M, (X f : MvPolynomial E ℚ)) *
      Tser (C (rho K)) ^ M.card := by
  rw [map_prod, map_prod]
  simp only [Psi_X]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

lemma matching_empty (G : DetPermanentApprox.Main.Graph V E) :
    EdmondsMatching65.Polyhedron.IsMatching G (∅ : Finset E) := by
  intro a ha; simp at ha

lemma coeff_Psi_ZPS (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (n : ℕ) :
    PowerSeries.coeff n (Psi K (ZPS G Finset.univ)) = PowerSeries.coeff n (sser G K) := by
  classical
  rw [ZPS, map_sum, map_sum, sser, PowerSeries.coeff_mk]
  simp only [Finset.mem_univ, implies_true, if_true, Psi_prod, PowerSeries.coeff_C_mul,
    coeff_Tser_pow']
  rcases n with _ | l
  · simp only [if_true]
    rw [Finset.sum_eq_single (⟨∅, matching_empty G⟩ : Matching G)]
    · simp
    · intro M _ hM
      have : M.val.card ≠ 0 := by
        intro h; apply hM; apply Subtype.ext; simpa using h
      simp [this]
    · simp
  · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, mul_ite, mul_zero]
    rw [sCoefficient]
    simp only [matchingPolynomial, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => ?_
    rcases hk : M.val.card with _ | k
    · simp
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, add_left_inj]
      rw [Finset.sum_ite_eq]
      split_ifs with hkl
      · rw [map_mul, map_pow, map_natCast]; ring
      · rw [Nat.choose_eq_zero_of_lt (by simp at hkl; omega)]; simp

lemma Dhat_C_mul_Tser (K : ℚ) (D : Derivation ℚ (MvPolynomial E ℚ) (MvPolynomial E ℚ))
    (a : MvPolynomial E ℚ) :
    Dhat D (PowerSeries.C a * Tser (C (rho K))) = PowerSeries.C (D a) * Tser (C (rho K)) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_Dhat, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, Tser, PowerSeries.coeff_mk]
  split_ifs
  · simp
  · rw [Derivation.leibniz, show (C (rho K) : MvPolynomial E ℚ) = algebraMap ℚ _ (rho K) from rfl,
      Derivation.map_algebraMap, smul_zero, zero_add, smul_eq_mul]
    ring

lemma Psi_C (K : ℚ) (q : ℚ) : Psi K (C q) = PowerSeries.C (C q : MvPolynomial E ℚ) := by
  rw [show (C q : MvPolynomial E ℚ) = algebraMap ℚ _ q from rfl, AlgHom.commutes,
    PowerSeries.algebraMap_apply]

lemma Derivation_C (D : Derivation ℚ (MvPolynomial E ℚ) (MvPolynomial E ℚ)) (q : ℚ) :
    D (C q) = 0 := by
  rw [show (C q : MvPolynomial E ℚ) = algebraMap ℚ _ q from rfl]; exact D.map_algebraMap q

lemma Dhat_Psi (K : ℚ) (D : Derivation ℚ (MvPolynomial E ℚ) (MvPolynomial E ℚ)) (c : E → ℚ)
    (hD : ∀ i, D (X i) = C (c i) * X i) (P : MvPolynomial E ℚ) :
    Dhat D (Psi K P) = Psi K (D P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [Derivation_C, map_zero, Psi_C]
    refine PowerSeries.ext fun n => ?_
    rw [coeff_Dhat, PowerSeries.coeff_C]
    split_ifs
    · rw [Derivation_C]; simp
    · simp
  | add p q hp hq => rw [map_add, Dhat_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, Dhat_mul, hp, Psi_X, Dhat_C_mul_Tser, Derivation.leibniz, hD, map_add,
      smul_eq_mul, smul_eq_mul]
    simp only [map_mul, Psi_X, Psi_C]
    ring

lemma Dv_X' (f i : E) : Dv f (X i : MvPolynomial E ℚ) = C (if f = i then 1 else 0) * X i := by
  rw [Dv_X]; split_ifs <;> simp


lemma sser_eq (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) :
    sser G K = Psi K (ZPS G Finset.univ) :=
  PowerSeries.ext fun n => (coeff_Psi_ZPS G K n).symm

/-- First-order identity: `(∂_e L) · S = ∂_e S`. -/
lemma formal_first (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (e : E) :
    Dhat (Dv e) (Lser G K) * Psi K (ZPS G Finset.univ) =
      Psi K (Dv e (ZPS G Finset.univ)) := by
  rw [← Dhat_Psi K (Dv e) _ (Dv_X' e), ← sser_eq]
  exact Dhat_log_identity (Dv e) (constantCoeff_sser G K) (constantCoeff_Lser G K) (recurrence G K)

/-- Second-order identity, obtained by applying `D_σ` to the first one. -/
lemma formal_second (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (e : E) (σ : E → ℚ) :
    Dhat (Ds σ) (Dhat (Dv e) (Lser G K)) * Psi K (ZPS G Finset.univ) +
      Dhat (Dv e) (Lser G K) * Psi K (Ds σ (ZPS G Finset.univ)) =
      Psi K (Ds σ (Dv e (ZPS G Finset.univ))) := by
  have h := congrArg (Dhat (Ds σ)) (formal_first G K e)
  rw [Dhat_mul, Dhat_Psi K (Ds σ) σ (Ds_X σ), Dhat_Psi K (Ds σ) σ (Ds_X σ)] at h
  rw [← h]

end TaylorWork

end Part_poly

section Part_anal

open scoped BigOperators

namespace TaylorWork

open DetPermanentApprox.Main MvPolynomial

set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Complex evaluation at the weights `c · e^{y}`. -/
noncomputable def evc (c : ℂ) (y : E → ℝ) (P : MvPolynomial E ℚ) : ℂ :=
  aeval (fun f => c * (Real.exp (y f) : ℂ)) P

/-- Evaluation at the weights `e^{y}` as an algebra hom to `ℂ`. -/
noncomputable def evw (y : E → ℝ) : MvPolynomial E ℚ →ₐ[ℚ] ℂ :=
  aeval fun f => (Real.exp (y f) : ℂ)

lemma evc_one (y : E → ℝ) (P : MvPolynomial E ℚ) : evc 1 y P = evw y P := by
  simp [evc, evw]

lemma ofReal_aeval (w : E → ℝ) (P : MvPolynomial E ℚ) :
    ((aeval w P : ℝ) : ℂ) = aeval (fun f => (w f : ℂ)) P := by
  induction P using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma evw_eq_ofReal (y : E → ℝ) (P : MvPolynomial E ℚ) :
    evw y P = ((aeval (expWeights y) P : ℝ) : ℂ) := by
  rw [ofReal_aeval]; rfl

lemma differentiable_evc (y : E → ℝ) (P : MvPolynomial E ℚ) :
    Differentiable ℂ (fun c => evc c y P) := by
  induction P using MvPolynomial.induction_on with
  | C q => simp only [evc, aeval_C]; fun_prop
  | add p q hp hq => simp only [evc, map_add] at hp hq ⊢; exact hp.add hq
  | mul_X p i hp => simp only [evc, map_mul, aeval_X] at hp ⊢; exact hp.mul (by fun_prop)

lemma differentiableAt_evc_tau (K : ℚ) (y : E → ℝ) (P : MvPolynomial E ℚ) {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ (fun z => evc (tau K z) y P) z := by
  have ht : DifferentiableAt ℂ (tau K) z := by
    unfold tau
    apply DifferentiableAt.div (by fun_prop) (by fun_prop)
    exact sub_ne_zero.mpr (Ne.symm hz)
  exact (differentiable_evc y P _).comp z ht

lemma analyticAt_evc_tau (K : ℚ) (y : E → ℝ) (P : MvPolynomial E ℚ) :
    AnalyticAt ℂ (fun z => evc (tau K z) y P) 0 := by
  apply DifferentiableOn.analyticAt (s := {z : ℂ | z ≠ 1})
  · intro z hz; exact (differentiableAt_evc_tau K y P hz).differentiableWithinAt
  · exact isOpen_ne.mem_nhds (by norm_num)

lemma map_Tser {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) :
    PowerSeries.map φ (Tser c) = Tser (φ c) := by
  refine PowerSeries.ext fun n => ?_
  simp only [Tser, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

lemma tc_evc_tau (K : ℚ) (y : E → ℝ) (P : MvPolynomial E ℚ) :
    tc (fun z => evc (tau K z) y P) = PowerSeries.map (evw y).toRingHom (Psi K P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp only [evc, aeval_C, Psi_C, PowerSeries.map_C]
    rw [tc_const]
    simp [evw]
  | add p q hp hq =>
    have e : (fun z => evc (tau K z) y (p + q)) =
        fun z => evc (tau K z) y p + evc (tau K z) y q := by funext z; simp [evc]
    rw [e, tc_add (analyticAt_evc_tau K y p) (analyticAt_evc_tau K y q), hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have e1 : (fun z => evc (tau K z) y (p * X i)) =
        fun z => evc (tau K z) y p * ((Real.exp (y i) : ℂ) * ((rho K : ℂ) * z / (1 - z))) := by
      funext z; simp only [evc, map_mul, aeval_X, tau]; ring
    have ha : AnalyticAt ℂ (fun z : ℂ => (Real.exp (y i) : ℂ) * ((rho K : ℂ) * z / (1 - z))) 0 :=
      analyticAt_const.fun_mul (analyticAt_tauFun _)
    rw [e1, tc_mul (analyticAt_evc_tau K y p) ha, hp,
      tc_mul (f := fun _ => (Real.exp (y i) : ℂ)) analyticAt_const (analyticAt_tauFun _), tc_const,
      tc_tauFun, map_mul (Psi K), Psi_X, map_mul (PowerSeries.map _)]
    congr 1
    rw [map_mul, PowerSeries.map_C, map_Tser]
    simp [evw]


/-! ### The functions `g = ∂_e F_y` and `h = D_σ ∂_e F_y` and their Taylor coefficients -/

section Fixed

variable (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (y : E → ℝ) (e : E) (σ : E → ℚ)

noncomputable def Zf (z : ℂ) : ℂ := evc (tau K z) y (ZPS G Finset.univ)

noncomputable def gfun (z : ℂ) : ℂ := evc (tau K z) y (Dv e (ZPS G Finset.univ)) / Zf G K y z

noncomputable def hfun (z : ℂ) : ℂ :=
  (evc (tau K z) y (Ds σ (Dv e (ZPS G Finset.univ))) -
    gfun G K y e z * evc (tau K z) y (Ds σ (ZPS G Finset.univ))) / Zf G K y z

lemma coeff_zero_map_Psi_ZPS :
    PowerSeries.coeff 0 (PowerSeries.map (evw y).toRingHom (Psi K (ZPS G Finset.univ))) = 1 := by
  rw [PowerSeries.coeff_map, coeff_Psi_ZPS, sser, PowerSeries.coeff_mk]; simp

lemma map_Psi_ZPS_ne_zero :
    PowerSeries.map (evw y).toRingHom (Psi K (ZPS G Finset.univ)) ≠ 0 := by
  intro h
  have := coeff_zero_map_Psi_ZPS G K y
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma Zf_zero : Zf G K y 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (tc_evc_tau K y (ZPS G Finset.univ))
  rw [coeff_zero_map_Psi_ZPS, coeff_tc] at h
  simpa [Zf] using h

lemma Zf_eventually_ne : ∀ᶠ z in nhds (0:ℂ), Zf G K y z ≠ 0 := by
  have hc : ContinuousAt (Zf G K y) 0 := (analyticAt_evc_tau K y _).continuousAt
  exact hc.eventually_ne (by rw [Zf_zero]; exact one_ne_zero)

lemma analyticAt_Zf : AnalyticAt ℂ (Zf G K y) 0 := analyticAt_evc_tau K y _

lemma analyticAt_gfun : AnalyticAt ℂ (gfun G K y e) 0 :=
  (analyticAt_evc_tau K y _).div (analyticAt_Zf G K y)
    (by show Zf G K y 0 ≠ 0; rw [Zf_zero]; exact one_ne_zero)

lemma analyticAt_hfun : AnalyticAt ℂ (hfun G K y e σ) 0 :=
  ((analyticAt_evc_tau K y _).sub ((analyticAt_gfun G K y e).mul (analyticAt_evc_tau K y _))).div
    (analyticAt_Zf G K y) (by show Zf G K y 0 ≠ 0; rw [Zf_zero]; exact one_ne_zero)

lemma tc_gfun :
    tc (gfun G K y e) = PowerSeries.map (evw y).toRingHom (Dhat (Dv e) (Lser G K)) := by
  have h1 : tc (fun z => gfun G K y e z * Zf G K y z) =
      tc (fun z => evc (tau K z) y (Dv e (ZPS G Finset.univ))) := by
    apply tc_congr
    filter_upwards [Zf_eventually_ne G K y] with z hz
    rw [gfun, div_mul_cancel₀ _ hz]
  rw [tc_mul (analyticAt_gfun G K y e) (analyticAt_Zf G K y)] at h1
  have h2 : tc (Zf G K y) = PowerSeries.map (evw y).toRingHom (Psi K (ZPS G Finset.univ)) :=
    tc_evc_tau K y _
  rw [h2, tc_evc_tau, ← formal_first, map_mul] at h1
  exact mul_right_cancel₀ (map_Psi_ZPS_ne_zero G K y) h1

lemma tc_hfun :
    tc (hfun G K y e σ) =
      PowerSeries.map (evw y).toRingHom (Dhat (Ds σ) (Dhat (Dv e) (Lser G K))) := by
  have h1 : tc (fun z => hfun G K y e σ z * Zf G K y z +
        gfun G K y e z * evc (tau K z) y (Ds σ (ZPS G Finset.univ))) =
      tc (fun z => evc (tau K z) y (Ds σ (Dv e (ZPS G Finset.univ)))) := by
    apply tc_congr
    filter_upwards [Zf_eventually_ne G K y] with z hz
    rw [hfun, div_mul_cancel₀ _ hz]; ring
  rw [tc_add (f := fun z => hfun G K y e σ z * Zf G K y z)
    (g := fun z => gfun G K y e z * evc (tau K z) y (Ds σ (ZPS G Finset.univ)))
    ((analyticAt_hfun G K y e σ).fun_mul (analyticAt_Zf G K y))
    ((analyticAt_gfun G K y e).fun_mul (analyticAt_evc_tau K y _)),
    tc_mul (analyticAt_hfun G K y e σ) (analyticAt_Zf G K y),
    tc_mul (f := gfun G K y e) (g := fun z => evc (tau K z) y (Ds σ (ZPS G Finset.univ)))
      (analyticAt_gfun G K y e) (analyticAt_evc_tau K y _)] at h1
  have h2 : tc (Zf G K y) = PowerSeries.map (evw y).toRingHom (Psi K (ZPS G Finset.univ)) :=
    tc_evc_tau K y _
  rw [h2, tc_evc_tau, tc_evc_tau, tc_gfun, ← formal_second, map_add, map_mul, map_mul] at h1
  exact mul_right_cancel₀ (map_Psi_ZPS_ne_zero G K y) (add_right_cancel h1)

end Fixed


/-! ### Parameters -/

lemma zstar_real (K : ℚ) : ((zstar K : ℚ) : ℝ) = 4 * (K : ℝ) / (4 * K + 1) := by
  simp [zstar]

lemma params (K : ℚ) (hK : 1 ≤ K) :
    0 < radius K ∧ radius K < 1 ∧ 0 ≤ ((zstar K : ℚ) : ℝ) ∧ ((zstar K : ℚ) : ℝ) < radius K ∧
      ((zstar K : ℚ) : ℝ) / radius K = ((qratio K : ℚ) : ℝ) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (0 : ℝ) < 4 * K + 1 := by linarith
  have h2 : (0 : ℝ) < 8 * K + 1 := by linarith
  simp only [radius, zstar_real, qratio]
  push_cast
  refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
  · rw [div_lt_one (by norm_num), ← sub_pos]
    field_simp; ring_nf; linarith
  · rw [← sub_pos]; field_simp; ring_nf; linarith
  · field_simp; ring

lemma tau_zstar (K : ℚ) (hK : 1 ≤ K) : tau K (((zstar K : ℚ) : ℝ) : ℂ) = 1 := by
  have h0 : (K : ℂ) ≠ 0 := by
    have : (K : ℚ) ≠ 0 := by positivity
    exact_mod_cast this
  have h1 : (4 * (K : ℂ) + 1) ≠ 0 := by
    have : (4 * K + 1 : ℚ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [tau, rho, zstar_real]
  push_cast
  field_simp
  ring

lemma ev_linear_taylor (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (y : E → ℝ)
    (Lm : MvPolynomial E ℚ →ₗ[ℚ] MvPolynomial E ℚ) (m : ℕ) :
    evw y (Lm (taylorPolynomial G K m)) =
      ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff n
        (PowerSeries.map (evw y).toRingHom (PowerSeries.mk fun n => Lm (lam G K n))) *
          (((zstar K : ℚ) : ℝ) : ℂ) ^ n := by
  rw [taylorPolynomial, map_sum, map_sum, Finset.sum_range_succ']
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, lam, if_true, map_zero, zero_mul,
    add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [getD_lambdaCoefficients G K m j (Finset.mem_range.mp hj), C_mul', map_smul, map_smul, lam,
    if_neg (Nat.succ_ne_zero j)]
  simp only [Nat.add_sub_cancel, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [Rat.smul_def]
  push_cast
  ring

lemma Dhat_Lser (G : DetPermanentApprox.Main.Graph V E) (K : ℚ)
    (D : Derivation ℚ (MvPolynomial E ℚ) (MvPolynomial E ℚ)) :
    Dhat D (Lser G K) = PowerSeries.mk fun n => D (lam G K n) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_Dhat, Lser, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

lemma Dhat_Dhat_Lser (G : DetPermanentApprox.Main.Graph V E) (K : ℚ)
    (D D' : Derivation ℚ (MvPolynomial E ℚ) (MvPolynomial E ℚ)) :
    Dhat D' (Dhat D (Lser G K)) = PowerSeries.mk fun n => D' (D (lam G K n)) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_Dhat, Dhat_Lser, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- The gradient tail estimate (abstract form). -/
lemma tail_g (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (hK : 1 ≤ K) (y : E → ℝ) (e : E)
    (hZ : ∀ z : ℂ, ‖z‖ < 1 → Zf G K y z ≠ 0) (C1 : ℝ)
    (hC : ∀ z ∈ Metric.sphere (0:ℂ) (radius K), ‖gfun G K y e z‖ ≤ C1) (m : ℕ) :
    ‖evw y (Dv e (ZPS G Finset.univ)) / evw y (ZPS G Finset.univ) -
        evw y (Dv e (taylorPolynomial G K m))‖ ≤
      C1 * ((qratio K : ℚ) : ℝ) ^ (m + 1) / (1 - ((qratio K : ℚ) : ℝ)) := by
  obtain ⟨hR0, hR1, hx0, hxR, hq⟩ := params K hK
  have hd : DifferentiableOn ℂ (gfun G K y e) (Metric.ball 0 1) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hne : z ≠ 1 := by rintro rfl; simp at hz1
    exact ((differentiableAt_evc_tau K y _ hne).div (differentiableAt_evc_tau K y _ hne)
      (hZ z hz1)).differentiableWithinAt
  have := norm_tail_le hd hR0 hR1 hC hx0 hxR m
  rw [hq] at this
  have h1 : gfun G K y e (((zstar K : ℚ) : ℝ) : ℂ) =
      evw y (Dv e (ZPS G Finset.univ)) / evw y (ZPS G Finset.univ) := by
    simp only [gfun, Zf, tau_zstar K hK, evc_one]
  have h2 : evw y (Dv e (taylorPolynomial G K m)) = ∑ n ∈ Finset.range (m + 1),
      PowerSeries.coeff n (tc (gfun G K y e)) * (((zstar K : ℚ) : ℝ) : ℂ) ^ n := by
    have h3 := ev_linear_taylor G K y (Dv e).toLinearMap m
    simp only [Derivation.coeFn_coe] at h3
    rw [h3, tc_gfun, Dhat_Lser]
  rw [← h1, h2]
  exact this

/-- The second-order tail estimate (abstract form). -/
lemma tail_h (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (hK : 1 ≤ K) (y : E → ℝ) (e : E)
    (σ : E → ℚ) (hZ : ∀ z : ℂ, ‖z‖ < 1 → Zf G K y z ≠ 0) (C1 : ℝ)
    (hC : ∀ z ∈ Metric.sphere (0:ℂ) (radius K), ‖hfun G K y e σ z‖ ≤ C1) (m : ℕ) :
    ‖(evw y (Ds σ (Dv e (ZPS G Finset.univ))) -
        evw y (Dv e (ZPS G Finset.univ)) / evw y (ZPS G Finset.univ) *
          evw y (Ds σ (ZPS G Finset.univ))) / evw y (ZPS G Finset.univ) -
        evw y (Ds σ (Dv e (taylorPolynomial G K m)))‖ ≤
      C1 * ((qratio K : ℚ) : ℝ) ^ (m + 1) / (1 - ((qratio K : ℚ) : ℝ)) := by
  obtain ⟨hR0, hR1, hx0, hxR, hq⟩ := params K hK
  have hd : DifferentiableOn ℂ (hfun G K y e σ) (Metric.ball 0 1) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hne : z ≠ 1 := by rintro rfl; simp at hz1
    have hg := (differentiableAt_evc_tau K y (Dv e (ZPS G Finset.univ)) hne).div
      (differentiableAt_evc_tau K y _ hne) (hZ z hz1)
    exact (((differentiableAt_evc_tau K y _ hne).sub (hg.mul
      (differentiableAt_evc_tau K y _ hne))).div (differentiableAt_evc_tau K y _ hne)
      (hZ z hz1)).differentiableWithinAt
  have := norm_tail_le hd hR0 hR1 hC hx0 hxR m
  rw [hq] at this
  have h1 : hfun G K y e σ (((zstar K : ℚ) : ℝ) : ℂ) =
      (evw y (Ds σ (Dv e (ZPS G Finset.univ))) -
        evw y (Dv e (ZPS G Finset.univ)) / evw y (ZPS G Finset.univ) *
          evw y (Ds σ (ZPS G Finset.univ))) / evw y (ZPS G Finset.univ) := by
    simp only [hfun, gfun, Zf, tau_zstar K hK, evc_one]
  have h2 : evw y (Ds σ (Dv e (taylorPolynomial G K m))) = ∑ n ∈ Finset.range (m + 1),
      PowerSeries.coeff n (tc (hfun G K y e σ)) * (((zstar K : ℚ) : ℝ) : ℂ) ^ n := by
    have h3 := ev_linear_taylor G K y ((Ds σ).toLinearMap ∘ₗ (Dv e).toLinearMap) m
    simp only [Derivation.coeFn_coe, LinearMap.coe_comp,
      Function.comp_apply] at h3
    rw [h3, tc_hfun, Dhat_Dhat_Lser]
  rw [← h1, h2]
  exact this

end TaylorWork

end Part_anal

section Part_deriv

open scoped BigOperators

namespace TaylorWork

open DetPermanentApprox.Main MvPolynomial

set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Evaluation at the weights `c · e^{y}` in `𝕜 = ℝ` or `ℂ`. -/
noncomputable def evk {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) (y : E → ℝ) (P : MvPolynomial E ℚ) : 𝕜 :=
  aeval (fun f => c * ((Real.exp (y f) : ℝ) : 𝕜)) P

/-- The linear map `a ↦ Σ_f a_f v_f`. -/
noncomputable def sumCLM {𝕜 : Type} [RCLike 𝕜] (v : E → 𝕜) : (E → ℝ) →L[ℝ] 𝕜 :=
  ∑ f, (ContinuousLinearMap.proj f : (E → ℝ) →L[ℝ] ℝ).smulRight (v f)

@[simp] lemma sumCLM_apply {𝕜 : Type} [RCLike 𝕜] (v : E → 𝕜) (a : E → ℝ) :
    sumCLM v a = ∑ f, (a f : 𝕜) * v f := by
  simp [sumCLM, RCLike.real_smul_eq_coe_mul]

lemma hasFDerivAt_exp_coord {𝕜 : Type} [RCLike 𝕜] (i : E) (y : E → ℝ) :
    HasFDerivAt (fun y' : E → ℝ => ((Real.exp (y' i) : ℝ) : 𝕜))
      (sumCLM (fun f => if f = i then ((Real.exp (y i) : ℝ) : 𝕜) else 0)) y := by
  have h1 : HasFDerivAt (fun y' : E → ℝ => Real.exp (y' i))
      (Real.exp (y i) • (ContinuousLinearMap.proj i : (E → ℝ) →L[ℝ] ℝ)) y :=
    (hasFDerivAt_apply i y).exp
  have h2 := (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp y h1
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  simp [sumCLM_apply, RCLike.ofRealCLM_apply]
  ring

lemma hasFDerivAt_evk {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) (P : MvPolynomial E ℚ) (y : E → ℝ) :
    HasFDerivAt (fun y' => evk c y' P) (sumCLM fun f => evk c y (Dv f P)) y := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    have e : (fun y' => evk c y' (C q : MvPolynomial E ℚ)) = fun _ => (algebraMap ℚ 𝕜 q) := by
      funext y'; simp [evk]
    rw [e]
    refine (hasFDerivAt_const _ _).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp [evk]
  | add p q hp hq =>
    have e : (fun y' => evk c y' (p + q)) = fun y' => evk c y' p + evk c y' q := by
      funext y'; simp [evk]
    rw [e]
    refine (hp.add hq).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp [Finset.sum_add_distrib, mul_add, evk]
  | mul_X p i hp =>
    have e : (fun y' => evk c y' (p * X i)) =
        fun y' => evk c y' p * (c * ((Real.exp (y' i) : ℝ) : 𝕜)) := by
      funext y'; simp [evk]
    rw [e]
    refine (hp.mul ((hasFDerivAt_exp_coord (𝕜 := 𝕜) i y).const_mul c)).congr_fderiv
      (ContinuousLinearMap.ext fun a => ?_)
    simp only [sumCLM_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Derivation.leibniz, map_add, map_mul, Dv_X, evk, aeval_X]
    simp only [mul_zero, Finset.mul_sum, mul_add, Finset.sum_add_distrib, apply_ite,
      map_zero, aeval_X, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun f _ => by ring


lemma hasFDerivAt_div' {𝕜 : Type} [RCLike 𝕜] {N D : (E → ℝ) → 𝕜} {N' D' : (E → ℝ) →L[ℝ] 𝕜}
    {z : E → ℝ} (hN : HasFDerivAt N N' z) (hD : HasFDerivAt D D' z) (hz : D z ≠ 0) :
    HasFDerivAt (fun x => N x / D x) ((D z)⁻¹ • N' - (N z * (D z)⁻¹ ^ 2) • D') z := by
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hz).comp z hD
  have := hN.mul hinv
  simp only [div_eq_mul_inv]
  refine this.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul, Function.comp_apply]
  ring

/-! ### The real error function and its derivatives -/

lemma evaluate_eq (P : MvPolynomial E ℚ) (y : E → ℝ) :
    evaluate P (expWeights y) = evk (1 : ℝ) y P := by
  simp only [evaluate, evk, one_mul, expWeights, RCLike.ofReal_real_eq_id, id]
  rw [aeval_def]
  congr 1

lemma Z_expWeights (G : DetPermanentApprox.Main.Graph V E) (y : E → ℝ) :
    Z G (expWeights y) = evk (1 : ℝ) y (ZPS G Finset.univ) := by
  rw [Z_eq_aeval]
  simp only [evk, one_mul, RCLike.ofReal_real_eq_id, id]
  rfl

lemma evk_ZPS_pos (G : DetPermanentApprox.Main.Graph V E) (y : E → ℝ) :
    0 < evk (1 : ℝ) y (ZPS G Finset.univ) := by
  classical
  rw [evk, aeval_ZPS]
  simp only [Finset.mem_univ, implies_true, if_true, one_mul, RCLike.ofReal_real_eq_id, id]
  apply Finset.sum_pos
  · intro M _; exact Finset.prod_pos fun e _ => Real.exp_pos _
  · exact ⟨⟨∅, matching_empty G⟩, Finset.mem_univ _⟩

lemma errorFunction_eq (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) :
    errorFunction G K m = fun y => Real.log (evk (1 : ℝ) y (ZPS G Finset.univ)) -
      evk (1 : ℝ) y (taylorPolynomial G K m) := by
  funext y
  rw [errorFunction, Z_expWeights, evaluate_eq]

/-- Real gradient entries. -/
noncomputable def gradE (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) (y : E → ℝ)
    (f : E) : ℝ :=
  evk (1 : ℝ) y (Dv f (ZPS G Finset.univ)) / evk (1 : ℝ) y (ZPS G Finset.univ) -
    evk (1 : ℝ) y (Dv f (taylorPolynomial G K m))

lemma hasFDerivAt_errorFunction (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ)
    (y : E → ℝ) : HasFDerivAt (errorFunction G K m) (sumCLM (gradE G K m y)) y := by
  rw [errorFunction_eq]
  have h1 := (hasFDerivAt_evk (1 : ℝ) (ZPS G Finset.univ) y).log (evk_ZPS_pos G y).ne'
  have h2 := hasFDerivAt_evk (1 : ℝ) (taylorPolynomial G K m) y
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, sumCLM_apply,
    smul_eq_mul, gradE, RCLike.ofReal_real_eq_id, id, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

lemma fderiv_errorFunction_apply (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ)
    (y a : E → ℝ) : fderiv ℝ (errorFunction G K m) y a = ∑ f, a f * gradE G K m y f := by
  rw [(hasFDerivAt_errorFunction G K m y).fderiv, sumCLM_apply]
  simp

lemma partialR_errorFunction (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ)
    (y : E → ℝ) (e : E) : partialR (errorFunction G K m) y e = gradE G K m y e := by
  rw [partialR, fderiv_errorFunction_apply]
  simp [Pi.single_apply]

/-- Real Hessian entries. -/
noncomputable def hessE (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) (y : E → ℝ)
    (f g : E) : ℝ :=
  evk (1 : ℝ) y (Dv g (Dv f (ZPS G Finset.univ))) / evk (1 : ℝ) y (ZPS G Finset.univ) -
    evk (1 : ℝ) y (Dv f (ZPS G Finset.univ)) * evk (1 : ℝ) y (Dv g (ZPS G Finset.univ)) /
      evk (1 : ℝ) y (ZPS G Finset.univ) ^ 2 -
    evk (1 : ℝ) y (Dv g (Dv f (taylorPolynomial G K m)))

lemma hessE_symm (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) (y : E → ℝ) (f g : E) :
    hessE G K m y f g = hessE G K m y g f := by
  rw [hessE, hessE, Dv_comm g f, Dv_comm g f]
  ring

lemma hasFDerivAt_gradE (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) (y : E → ℝ)
    (f : E) : HasFDerivAt (fun z => gradE G K m z f) (sumCLM (hessE G K m y f)) y := by
  have h1 := hasFDerivAt_div' (hasFDerivAt_evk (1 : ℝ) (Dv f (ZPS G Finset.univ)) y)
    (hasFDerivAt_evk (1 : ℝ) (ZPS G Finset.univ) y) (evk_ZPS_pos G y).ne'
  have h2 := hasFDerivAt_evk (1 : ℝ) (Dv f (taylorPolynomial G K m)) y
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, sumCLM_apply,
    smul_eq_mul, hessE, RCLike.ofReal_real_eq_id, id, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := (evk_ZPS_pos G y).ne'
  field_simp

lemma hessian_errorFunction (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ)
    (y a : E → ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (errorFunction G K m) z a) y a =
      ∑ f, ∑ g, a f * a g * hessE G K m y f g := by
  have e : (fun z => fderiv ℝ (errorFunction G K m) z a) =
      fun z => ∑ f, a f * gradE G K m z f := by
    funext z; rw [fderiv_errorFunction_apply]
  rw [e]
  have h : HasFDerivAt (fun z => ∑ f, a f * gradE G K m z f)
      (∑ f, a f • sumCLM (hessE G K m y f)) y := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (fun f _ => (hasFDerivAt_gradE G K m y f).const_mul (a f))
    simpa using this
  rw [h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, sumCLM_apply,
    smul_eq_mul, RCLike.ofReal_real_eq_id, id, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  ring

end TaylorWork

end Part_deriv

section Part_bounds

open scoped BigOperators

namespace TaylorWork

open DetPermanentApprox.Main MvPolynomial

set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma complexZ_eq_evk (G : DetPermanentApprox.Main.Graph V E) (S : Finset V) (c : ℂ)
    (y : E → ℝ) :
    complexZ G S (fun e => c * (Real.exp (y e) : ℂ)) = evk c y (ZPS G S) := by
  rw [complexZ_eq_aeval]; rfl

lemma evk_Ds {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) (y : E → ℝ) (σ : E → ℚ) (P : MvPolynomial E ℚ) :
    evk c y (Ds σ P) = ∑ f, (σ f : 𝕜) * evk c y (Dv f P) := by
  rw [Ds_eq_sum, evk, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, Rat.smul_def]; rfl

lemma evk_X_mul {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) (y : E → ℝ) (e : E) (P : MvPolynomial E ℚ) :
    evk c y (X e * P) = c * ((Real.exp (y e) : ℝ) : 𝕜) * evk c y P := by
  simp [evk]

/-- `Σ_f σ_f ∂_f` of a ratio of two partition functions. -/
lemma sum_partialC_ratio (G : DetPermanentApprox.Main.Graph V E) (S1 S0 : Finset V) (c : ℂ)
    (y : E → ℝ) (σ : E → ℚ) (h0 : evk c y (ZPS G S0) ≠ 0) :
    ∑ f, ((σ f : ℝ) : ℂ) * partialC (fun y' => evk c y' (ZPS G S1) / evk c y' (ZPS G S0)) y f =
      (evk c y (Ds σ (ZPS G S1)) * evk c y (ZPS G S0) -
        evk c y (ZPS G S1) * evk c y (Ds σ (ZPS G S0))) / evk c y (ZPS G S0) ^ 2 := by
  have h := hasFDerivAt_div' (hasFDerivAt_evk c (ZPS G S1) y) (hasFDerivAt_evk c (ZPS G S0) y) h0
  simp only [partialC, h.fderiv, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    sumCLM_apply, smul_eq_mul, evk_Ds]
  have hs : ∀ (i : E) (v : E → ℂ),
      ∑ x, (RCLike.ofReal ((Pi.single i (1:ℝ) : E → ℝ) x) : ℂ) * v x = v i := by
    intro i v
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hs1 := fun i => hs i (fun x => evk c y (Dv x (ZPS G S1)))
  have hs0 := fun i => hs i (fun x => evk c y (Dv x (ZPS G S0)))
  beta_reduce at hs1 hs0
  simp only [hs1, hs0]
  rw [eq_div_iff (pow_ne_zero 2 h0), Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  push_cast
  field_simp


/-- The conclusions of Lemma 3.5 (ratio bounds), restated with polynomial evaluations. -/
def RatioBounds (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (y : E → ℝ) : Prop :=
  (∀ (S : Finset V) (z : ℂ), ‖z‖ < 1 → evk (tau K z) y (ZPS G S) ≠ 0) ∧
  (∀ (S : Finset V) (v : V), v ∈ S → ∀ z : ℂ, ‖z‖ ≤ radius K →
    ‖evk (tau K z) y (ZPS G (S.erase v)) / evk (tau K z) y (ZPS G S)‖ ≤ 2) ∧
  (∀ (S : Finset V) (v : V), v ∈ S → ∀ (σ : E → ℚ), (∀ f, σ f = -1 ∨ σ f = 1) →
    ∀ z : ℂ, ‖z‖ ≤ radius K →
    ‖(evk (tau K z) y (Ds σ (ZPS G (S.erase v))) * evk (tau K z) y (ZPS G S) -
        evk (tau K z) y (ZPS G (S.erase v)) * evk (tau K z) y (Ds σ (ZPS G S))) /
        evk (tau K z) y (ZPS G S) ^ 2‖ ≤ 36 * (K : ℝ))

lemma ratioBounds_of_lemma_3_5 (G : DetPermanentApprox.Main.Graph V E) (hG : IsSimple G)
    (hN : 2 ≤ Fintype.card V) (K : ℚ) (hK : 1 ≤ K) (y : E → ℝ)
    (hy : y ∈ degreeRegion G (K : ℝ)) : RatioBounds G K y := by
  obtain ⟨H1, H2, H3⟩ := lemma_3_5_ratio_bounds G hG hN K hK y hy
  have hR : radius K < 1 := (params K hK).2.1
  refine ⟨fun S z hz => ?_, fun S v hv z hz => ?_, fun S v hv σ hσ z hz => ?_⟩
  · rw [← complexZ_eq_evk]; exact H1 S z hz
  · rw [← complexZ_eq_evk, ← complexZ_eq_evk]; exact H2 S v hv z hz
  · have h0 : evk (tau K z) y (ZPS G S) ≠ 0 := by
      rw [← complexZ_eq_evk]; exact H1 S z (lt_of_le_of_lt hz hR)
    have := H3 S v hv (fun f => (σ f : ℝ)) (fun f => by rcases hσ f with h | h <;> simp [h]) z hz
    have e : (fun y' : E → ℝ =>
        complexZ G (S.erase v) (fun e => tau K z * (Real.exp (y' e) : ℂ)) /
          complexZ G S (fun e => tau K z * (Real.exp (y' e) : ℂ))) =
        fun y' => evk (tau K z) y' (ZPS G (S.erase v)) / evk (tau K z) y' (ZPS G S) := by
      funext y'; rw [complexZ_eq_evk, complexZ_eq_evk]
    rw [e, sum_partialC_ratio G _ _ _ y σ h0] at this
    exact this

lemma norm_tau_le (K : ℚ) (hK : 1 ≤ K) (z : ℂ) (hz : ‖z‖ ≤ radius K) : ‖tau K z‖ ≤ 9 / 4 := by
  obtain ⟨hR0, hR1, -, -, -⟩ := params K hK
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1z : 1 - radius K ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    simp at this
    linarith
  have hpos : 0 < 1 - radius K := by linarith
  rw [tau, norm_div, norm_mul, div_le_iff₀ (lt_of_lt_of_le hpos h1z)]
  have hrho : ‖((rho K : ℚ) : ℂ)‖ = 1 / (4 * K) := by
    rw [Complex.norm_ratCast, rho]; push_cast
    rw [abs_of_pos (by positivity)]
  rw [hrho]
  calc 1 / (4 * (K : ℝ)) * ‖z‖ ≤ 1 / (4 * K) * radius K := by gcongr
    _ ≤ 9 / 4 * (1 - radius K) := by
        simp only [radius, zstar_real]
        rw [← sub_nonneg]
        have h1 : (0 : ℝ) < 4 * K + 1 := by linarith
        field_simp
        ring_nf
        nlinarith
    _ ≤ 9 / 4 * ‖1 - z‖ := by gcongr

lemma ends_eq (G : DetPermanentApprox.Main.Graph V E) (e : E) :
    ∃ u v : V, G.ends e = s(u, v) ∧ u ≠ v := by
  induction h : G.ends e using Sym2.ind with
  | h u v =>
    refine ⟨u, v, rfl, fun huv => ?_⟩
    have := G.loopless e
    rw [h, huv] at this
    exact this (Sym2.mk_isDiag_iff.mpr rfl)

lemma gfun_bound (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (hK : 1 ≤ K) (y : E → ℝ)
    (hB : RatioBounds G K y) (e : E) (z : ℂ) (hz : ‖z‖ ≤ radius K) :
    ‖gfun G K y e z‖ ≤ 9 * Real.exp (y e) := by
  obtain ⟨H1, H2, -⟩ := hB
  obtain ⟨u, v, huv, hne⟩ := ends_eq G e
  have hR : radius K < 1 := (params K hK).2.1
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hR
  set Z0 := evk (tau K z) y (ZPS G Finset.univ)
  set Z1 := evk (tau K z) y (ZPS G (Finset.univ.erase u))
  set Z2 := evk (tau K z) y (ZPS G ((Finset.univ.erase u).erase v))
  have h0 : Z0 ≠ 0 := H1 _ z hz1
  have h1 : Z1 ≠ 0 := H1 _ z hz1
  have hR1 : ‖Z1 / Z0‖ ≤ 2 := H2 Finset.univ u (Finset.mem_univ _) z hz
  have hR2 : ‖Z2 / Z1‖ ≤ 2 :=
    H2 (Finset.univ.erase u) v (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩) z hz
  have hg : gfun G K y e z = tau K z * ((Real.exp (y e) : ℝ) : ℂ) * ((Z1 / Z0) * (Z2 / Z1)) := by
    rw [gfun, Zf, Dv_ZPS_univ G e u v huv]
    show evk (tau K z) y (X e * _) / Z0 = _
    rw [evk_X_mul]
    field_simp
    rfl
  rw [hg, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have ht := norm_tau_le K hK z hz
  have hw := Real.exp_pos (y e)
  calc ‖tau K z‖ * Real.exp (y e) * (‖Z1 / Z0‖ * ‖Z2 / Z1‖)
      ≤ 9 / 4 * Real.exp (y e) * (2 * 2) := by gcongr
    _ = 9 * Real.exp (y e) := by ring


lemma hfun_bound (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (hK : 1 ≤ K) (y : E → ℝ)
    (hB : RatioBounds G K y) (e : E) (σ : E → ℚ) (hσ : ∀ f, σ f = -1 ∨ σ f = 1) (z : ℂ)
    (hz : ‖z‖ ≤ radius K) :
    ‖hfun G K y e σ z‖ ≤ 400 * (K : ℝ) * Real.exp (y e) := by
  obtain ⟨H1, H2, H3⟩ := hB
  obtain ⟨u, v, huv, hne⟩ := ends_eq G e
  have hR : radius K < 1 := (params K hK).2.1
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hR
  have hvS : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
  set Z0 := evk (tau K z) y (ZPS G Finset.univ)
  set Z1 := evk (tau K z) y (ZPS G (Finset.univ.erase u))
  set Z2 := evk (tau K z) y (ZPS G ((Finset.univ.erase u).erase v))
  set D0 := evk (tau K z) y (Ds σ (ZPS G Finset.univ))
  set D1 := evk (tau K z) y (Ds σ (ZPS G (Finset.univ.erase u)))
  set D2 := evk (tau K z) y (Ds σ (ZPS G ((Finset.univ.erase u).erase v)))
  set w := ((Real.exp (y e) : ℝ) : ℂ)
  have h0 : Z0 ≠ 0 := H1 _ z hz1
  have h1 : Z1 ≠ 0 := H1 _ z hz1
  have hR1 : ‖Z1 / Z0‖ ≤ 2 := H2 Finset.univ u (Finset.mem_univ _) z hz
  have hR2 : ‖Z2 / Z1‖ ≤ 2 := H2 (Finset.univ.erase u) v hvS z hz
  have hD1 : ‖(D1 * Z0 - Z1 * D0) / Z0 ^ 2‖ ≤ 36 * (K : ℝ) :=
    H3 Finset.univ u (Finset.mem_univ _) σ hσ z hz
  have hD2 : ‖(D2 * Z1 - Z2 * D1) / Z1 ^ 2‖ ≤ 36 * (K : ℝ) := H3 _ v hvS σ hσ z hz
  have hN : evk (tau K z) y (Ds σ (Dv e (ZPS G Finset.univ))) =
      tau K z * w * D2 + (σ e : ℂ) * (tau K z * w) * Z2 := by
    rw [Dv_ZPS_univ G e u v huv, Derivation.leibniz, Ds_X, smul_eq_mul, smul_eq_mul]
    simp only [evk, map_add, map_mul, aeval_X, aeval_C]
    simp only [D2, Z2, evk, w]
    rw [eq_ratCast (algebraMap ℚ ℂ)]
    rw [← RCLike.ofReal_eq_complex_ofReal]
    ring
  have hg : gfun G K y e z = tau K z * w * Z2 / Z0 := by
    rw [gfun, Zf, Dv_ZPS_univ G e u v huv]
    show evk (tau K z) y (X e * _) / Z0 = _
    rw [evk_X_mul]
    rfl
  have hh : hfun G K y e σ z = tau K z * w *
      ((σ e : ℂ) * ((Z1 / Z0) * (Z2 / Z1)) + ((D1 * Z0 - Z1 * D0) / Z0 ^ 2) * (Z2 / Z1) +
        (Z1 / Z0) * ((D2 * Z1 - Z2 * D1) / Z1 ^ 2)) := by
    rw [hfun, hg]
    show (evk (tau K z) y (Ds σ (Dv e (ZPS G Finset.univ))) - tau K z * w * Z2 / Z0 * D0) / Z0 = _
    rw [hN]
    field_simp
    ring
  have hσe : ‖(σ e : ℂ)‖ = 1 := by rcases hσ e with h | h <;> simp [h]
  have ht := norm_tau_le K hK z hz
  have hwn : ‖w‖ = Real.exp (y e) := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hw := Real.exp_pos (y e)
  rw [hh, norm_mul, norm_mul, hwn]
  have hsum : ‖(σ e : ℂ) * ((Z1 / Z0) * (Z2 / Z1)) + ((D1 * Z0 - Z1 * D0) / Z0 ^ 2) * (Z2 / Z1) +
        (Z1 / Z0) * ((D2 * Z1 - Z2 * D1) / Z1 ^ 2)‖ ≤ 4 + 144 * K := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hσe]
    have := norm_nonneg (Z1 / Z0)
    have := norm_nonneg (Z2 / Z1)
    have := norm_nonneg ((D1 * Z0 - Z1 * D0) / Z0 ^ 2)
    nlinarith [mul_le_mul hR1 hR2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
      mul_le_mul hD1 hR2 (norm_nonneg _) (by linarith : (0:ℝ) ≤ 36 * K),
      mul_le_mul hR1 hD2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  calc ‖tau K z‖ * Real.exp (y e) * ‖(σ e : ℂ) * ((Z1 / Z0) * (Z2 / Z1)) +
        ((D1 * Z0 - Z1 * D0) / Z0 ^ 2) * (Z2 / Z1) + (Z1 / Z0) * ((D2 * Z1 - Z2 * D1) / Z1 ^ 2)‖
      ≤ 9 / 4 * Real.exp (y e) * (4 + 144 * K) := by gcongr
    _ ≤ 400 * K * Real.exp (y e) := by nlinarith

end TaylorWork

end Part_bounds

section Part_main

open scoped BigOperators

namespace TaylorWork

open DetPermanentApprox.Main MvPolynomial

set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma evk_one_eq (y : E → ℝ) (P : MvPolynomial E ℚ) :
    evk (1 : ℝ) y P = aeval (expWeights y) P := by
  simp only [evk, one_mul, RCLike.ofReal_real_eq_id, id]; rfl

lemma evw_eq_evk (y : E → ℝ) (P : MvPolynomial E ℚ) :
    evw y P = ((evk (1 : ℝ) y P : ℝ) : ℂ) := by
  rw [evw_eq_ofReal, evk_one_eq]

lemma beta_eq (K : ℚ) (m : ℕ) :
    ((beta K m : ℚ) : ℝ) = 400 * (K : ℝ) * (((qratio K : ℚ) : ℝ) ^ (m + 1) / (1 - ((qratio K : ℚ) : ℝ))) := by
  rw [beta]; push_cast; ring

lemma q_facts (K : ℚ) (hK : 1 ≤ K) :
    0 ≤ ((qratio K : ℚ) : ℝ) ∧ ((qratio K : ℚ) : ℝ) < 1 := by
  obtain ⟨hR0, hR1, hx0, hxR, hq⟩ := params K hK
  rw [← hq]
  exact ⟨div_nonneg hx0 hR0.le, (div_lt_one hR0).mpr hxR⟩

lemma tailfactor_nonneg (K : ℚ) (hK : 1 ≤ K) (m : ℕ) :
    0 ≤ ((qratio K : ℚ) : ℝ) ^ (m + 1) / (1 - ((qratio K : ℚ) : ℝ)) := by
  obtain ⟨h0, h1⟩ := q_facts K hK
  exact div_nonneg (pow_nonneg h0 _) (by linarith)

lemma Zf_ne (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (y : E → ℝ) (hB : RatioBounds G K y) :
    ∀ z : ℂ, ‖z‖ < 1 → Zf G K y z ≠ 0 := fun z hz => hB.1 _ z hz

lemma gradE_bound (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (hK : 1 ≤ K) (m : ℕ)
    (y : E → ℝ) (hB : RatioBounds G K y) (e : E) :
    |gradE G K m y e| ≤ (beta K m : ℝ) * Real.exp (y e) := by
  have hC : ∀ z ∈ Metric.sphere (0:ℂ) (radius K), ‖gfun G K y e z‖ ≤ 9 * Real.exp (y e) := by
    intro z hz
    exact gfun_bound G K hK y hB e z (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le)
  have h := tail_g G K hK y e (Zf_ne G K y hB) _ hC m
  rw [evw_eq_evk, evw_eq_evk, evw_eq_evk, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have ht := tailfactor_nonneg K hK m
  have hw := Real.exp_pos (y e)
  calc |gradE G K m y e| ≤ 9 * Real.exp (y e) * ((qratio K : ℚ) : ℝ) ^ (m + 1) /
        (1 - ((qratio K : ℚ) : ℝ)) := h
    _ = 9 * Real.exp (y e) * (((qratio K : ℚ) : ℝ) ^ (m + 1) / (1 - ((qratio K : ℚ) : ℝ))) := by
        ring
    _ ≤ (beta K m : ℝ) * Real.exp (y e) := by
        rw [beta_eq]
        nlinarith [mul_nonneg hw.le ht]

lemma rowsum_eq (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) (y : E → ℝ) (e : E)
    (σ : E → ℚ) :
    ∑ g, (σ g : ℝ) * hessE G K m y e g =
      (evk (1 : ℝ) y (Ds σ (Dv e (ZPS G Finset.univ))) -
        evk (1 : ℝ) y (Dv e (ZPS G Finset.univ)) / evk (1 : ℝ) y (ZPS G Finset.univ) *
          evk (1 : ℝ) y (Ds σ (ZPS G Finset.univ))) / evk (1 : ℝ) y (ZPS G Finset.univ) -
        evk (1 : ℝ) y (Ds σ (Dv e (taylorPolynomial G K m))) := by
  rw [evk_Ds, evk_Ds, evk_Ds]
  simp only [hessE]
  have := (evk_ZPS_pos G y).ne'
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  field_simp

lemma rowsum_bound (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (hK : 1 ≤ K) (m : ℕ)
    (y : E → ℝ) (hB : RatioBounds G K y) (e : E) (σ : E → ℚ) (hσ : ∀ f, σ f = -1 ∨ σ f = 1) :
    |∑ g, (σ g : ℝ) * hessE G K m y e g| ≤ (beta K m : ℝ) * Real.exp (y e) := by
  have hC : ∀ z ∈ Metric.sphere (0:ℂ) (radius K),
      ‖hfun G K y e σ z‖ ≤ 400 * (K : ℝ) * Real.exp (y e) := by
    intro z hz
    exact hfun_bound G K hK y hB e σ hσ z (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le)
  have h := tail_h G K hK y e σ (Zf_ne G K y hB) _ hC m
  simp only [evw_eq_evk] at h
  rw [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← rowsum_eq] at h
  rw [beta_eq]
  calc |∑ g, (σ g : ℝ) * hessE G K m y e g| ≤ _ := h
    _ = _ := by ring

lemma abs_rowsum_bound (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (hK : 1 ≤ K) (m : ℕ)
    (y : E → ℝ) (hB : RatioBounds G K y) (e : E) :
    ∑ g, |hessE G K m y e g| ≤ (beta K m : ℝ) * Real.exp (y e) := by
  let σ : E → ℚ := fun g => if 0 ≤ hessE G K m y e g then 1 else -1
  have hσ : ∀ f, σ f = -1 ∨ σ f = 1 := by
    intro f; simp only [σ]; split_ifs <;> simp
  have h := rowsum_bound G K hK m y hB e σ hσ
  have heq : ∑ g, (σ g : ℝ) * hessE G K m y e g = ∑ g, |hessE G K m y e g| := by
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [σ]
    split_ifs with hg
    · simp [abs_of_nonneg hg]
    · push Not at hg; simp [abs_of_neg hg]
  rw [heq, abs_of_nonneg (Finset.sum_nonneg fun g _ => abs_nonneg _)] at h
  exact h

lemma quadratic_bound (H : E → E → ℝ) (hsym : ∀ f g, H f g = H g f) (b : E → ℝ)
    (hrow : ∀ f, ∑ g, |H f g| ≤ b f) (a : E → ℝ) :
    |∑ f, ∑ g, a f * a g * H f g| ≤ ∑ f, b f * a f ^ 2 := by
  have h1 : |∑ f, ∑ g, a f * a g * H f g| ≤ ∑ f, ∑ g, (a f ^ 2 + a g ^ 2) / 2 * |H f g| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [abs_mul, abs_mul]
    have := abs_nonneg (H f g)
    have h2 : |a f| * |a g| ≤ (a f ^ 2 + a g ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a f| - |a g|), sq_abs (a f), sq_abs (a g)]
    nlinarith
  have h2 : ∑ f, ∑ g, (a f ^ 2 + a g ^ 2) / 2 * |H f g| = ∑ f, a f ^ 2 * ∑ g, |H f g| := by
    have hswap : ∑ f, ∑ g, a g ^ 2 * |H f g| = ∑ f, ∑ g, a f ^ 2 * |H f g| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      rw [hsym]
    simp only [Finset.mul_sum]
    have : ∑ f, ∑ g, (a f ^ 2 + a g ^ 2) / 2 * |H f g| =
        (∑ f, ∑ g, a f ^ 2 * |H f g| + ∑ f, ∑ g, a g ^ 2 * |H f g|) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [this, hswap]; ring
  rw [h2] at h1
  refine h1.trans (Finset.sum_le_sum fun f _ => ?_)
  have := hrow f
  have := sq_nonneg (a f)
  nlinarith


/-! ### The value bound -/

lemma constantCoeff_prod_X (M : Finset E) (hM : M.Nonempty) :
    constantCoeff (∏ f ∈ M, (X f : MvPolynomial E ℚ)) = 0 := by
  rw [map_prod]
  obtain ⟨f, hf⟩ := hM
  exact Finset.prod_eq_zero hf (by simp)

lemma constantCoeff_matchingPolynomial (G : DetPermanentApprox.Main.Graph V E) (j : ℕ) :
    constantCoeff (matchingPolynomial G (j + 1)) = 0 := by
  rw [matchingPolynomial, map_sum]
  refine Finset.sum_eq_zero fun M _ => ?_
  split_ifs with h
  · exact constantCoeff_prod_X _ (Finset.card_pos.mp (by omega))
  · simp

lemma constantCoeff_sCoefficient (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (l : ℕ) :
    constantCoeff (sCoefficient G K l) = 0 := by
  rw [sCoefficient, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul, constantCoeff_matchingPolynomial, mul_zero]

lemma constantCoeff_lam (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (n : ℕ) :
    constantCoeff (lam G K n) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | l
    · simp [lam]
    · rw [lam_succ, map_sub, constantCoeff_sCoefficient, map_mul, map_sum]
      rw [Finset.sum_eq_zero, mul_zero, sub_zero]
      intro j hj
      rw [map_mul, map_mul, ih (j + 1) (by have := Finset.mem_range.mp hj; omega)]
      simp

lemma constantCoeff_taylor (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) :
    constantCoeff (taylorPolynomial G K m) = 0 := by
  rw [taylorPolynomial, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [map_mul, getD_lambdaCoefficients G K m j (Finset.mem_range.mp hj), constantCoeff_lam,
    mul_zero]

lemma constantCoeff_ZPS (G : DetPermanentApprox.Main.Graph V E) :
    constantCoeff (ZPS G Finset.univ) = 1 := by
  classical
  rw [ZPS, map_sum]
  simp only [Finset.mem_univ, implies_true, if_true]
  rw [Finset.sum_eq_single (⟨∅, matching_empty G⟩ : Matching G)]
  · simp
  · intro M _ hM
    apply constantCoeff_prod_X
    rw [Finset.nonempty_iff_ne_empty]
    intro h; apply hM; exact Subtype.ext h
  · simp

lemma evk_zero (y : E → ℝ) (P : MvPolynomial E ℚ) :
    evk (0 : ℝ) y P = ((constantCoeff P : ℚ) : ℝ) := by
  simp only [evk, zero_mul]
  rw [aeval_zero']
  simp

lemma continuous_evk (y : E → ℝ) (P : MvPolynomial E ℚ) :
    Continuous (fun s : ℝ => evk s y P) := by
  induction P using MvPolynomial.induction_on with
  | C q => simp only [evk, aeval_C]; fun_prop
  | add p q hp hq => simp only [evk, map_add] at hp hq ⊢; exact hp.add hq
  | mul_X p i hp => simp only [evk, map_mul, aeval_X] at hp ⊢; exact hp.mul (by fun_prop)

lemma evk_shift (y : E → ℝ) (t : ℝ) (P : MvPolynomial E ℚ) :
    evk (1 : ℝ) (fun e => y e + t) P = evk (Real.exp t) y P := by
  have h : (fun f => Real.exp (y f + t)) = fun f => Real.exp t * Real.exp (y f) := by
    funext f; rw [Real.exp_add, mul_comm]
  simp only [evk, one_mul, RCLike.ofReal_real_eq_id, id]
  rw [h]

lemma tendsto_error_shift (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ) (y : E → ℝ) :
    Filter.Tendsto (fun t : ℝ => errorFunction G K m (fun e => y e + t)) Filter.atBot
      (nhds 0) := by
  rw [errorFunction_eq]
  simp only [evk_shift]
  have h1 : Filter.Tendsto (fun t : ℝ => evk (Real.exp t) y (ZPS G Finset.univ)) Filter.atBot
      (nhds 1) := by
    have := ((continuous_evk y (ZPS G Finset.univ)).tendsto 0).comp Real.tendsto_exp_atBot
    rw [evk_zero, constantCoeff_ZPS, Rat.cast_one] at this
    exact this
  have h2 : Filter.Tendsto (fun t : ℝ => evk (Real.exp t) y (taylorPolynomial G K m))
      Filter.atBot (nhds 0) := by
    have := ((continuous_evk y (taylorPolynomial G K m)).tendsto 0).comp Real.tendsto_exp_atBot
    rw [evk_zero, constantCoeff_taylor, Rat.cast_zero] at this
    exact this
  have h3 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1)
  rw [Real.log_one] at h3
  simpa using h3.sub h2

lemma shift_mem (G : DetPermanentApprox.Main.Graph V E) (K : ℝ) (y : E → ℝ)
    (hy : y ∈ degreeRegion G K) (t : ℝ) (ht : t ≤ 0) :
    (fun e => y e + t) ∈ degreeRegion G K := by
  classical
  intro v
  have hv := hy v
  have hexp : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
  have hnn : 0 ≤ ∑ e, (if Incident G v e then Real.exp (y e) else 0) :=
    Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
  have : (∑ e, if Incident G v e then Real.exp (y e + t) else 0) =
      Real.exp t * ∑ e, (if Incident G v e then Real.exp (y e) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp [Real.exp_add, mul_comm]
  show (∑ e, if Incident G v e then Real.exp (y e + t) else 0) ≤ K
  rw [this]
  exact (mul_le_of_le_one_left hnn hexp).trans hv

lemma hasDerivAt_error_shift (G : DetPermanentApprox.Main.Graph V E) (K : ℚ) (m : ℕ)
    (y : E → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => errorFunction G K m (fun e => y e + t))
      (∑ e, gradE G K m (fun e => y e + t) e) t := by
  have hp : HasDerivAt (fun t : ℝ => (fun e => y e + t : E → ℝ)) (fun _ => (1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    intro e
    exact (hasDerivAt_id t).const_add (y e)
  have := (hasFDerivAt_errorFunction G K m (fun e => y e + t)).comp_hasDerivAt t hp
  have e2 : (sumCLM (gradE G K m (fun e => y e + t))) (fun _ => (1:ℝ)) =
      ∑ e, gradE G K m (fun e => y e + t) e := by
    rw [sumCLM_apply]; simp
  rw [e2] at this
  exact this

lemma value_bound (G : DetPermanentApprox.Main.Graph V E) (hG : IsSimple G)
    (hN : 2 ≤ Fintype.card V) (K : ℚ) (hK : 1 ≤ K) (m : ℕ) (y : E → ℝ)
    (hy : y ∈ degreeRegion G (K : ℝ)) :
    |errorFunction G K m y| ≤ (beta K m : ℝ) * weightSum (expWeights y) := by
  set B := (beta K m : ℝ) * weightSum (expWeights y)
  set φ := fun t : ℝ => errorFunction G K m (fun e => y e + t)
  have hφ0 : φ 0 = errorFunction G K m y := by simp [φ]
  have hderiv : ∀ t, HasDerivAt φ (∑ e, gradE G K m (fun e => y e + t) e) t :=
    hasDerivAt_error_shift G K m y
  have hdb : ∀ t ≤ 0, |∑ e, gradE G K m (fun e => y e + t) e| ≤ B * Real.exp t := by
    intro t ht
    have hB := ratioBounds_of_lemma_3_5 G hG hN K hK _ (shift_mem G _ y hy t ht)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e, |gradE G K m (fun e => y e + t) e|
        ≤ ∑ e, (beta K m : ℝ) * Real.exp (y e + t) :=
          Finset.sum_le_sum fun e _ => gradE_bound G K hK m _ hB e
      _ = B * Real.exp t := by
          simp only [B, weightSum, expWeights, Real.exp_add, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => by ring
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hint : interior (Set.Iic (0 : ℝ)) = Set.Iio 0 := interior_Iic
  -- upper bound
  have hanti : AntitoneOn (fun t => φ t - B * Real.exp t) (Set.Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
    · exact (hcont.sub (continuous_const.mul Real.continuous_exp)).continuousOn
    · intro t _
      exact ((hderiv t).sub ((Real.hasDerivAt_exp t).const_mul B)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [hint] at ht
      have hd : HasDerivAt (fun t => φ t - B * Real.exp t)
          (∑ e, gradE G K m (fun e => y e + t) e - B * Real.exp t) t :=
        (hderiv t).sub ((Real.hasDerivAt_exp t).const_mul B)
      rw [hd.deriv]
      have := hdb t (le_of_lt ht)
      have := le_abs_self (∑ e, gradE G K m (fun e => y e + t) e)
      linarith
  have hmono : MonotoneOn (fun t => φ t + B * Real.exp t) (Set.Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
    · exact (hcont.add (continuous_const.mul Real.continuous_exp)).continuousOn
    · intro t _
      exact ((hderiv t).add ((Real.hasDerivAt_exp t).const_mul B)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [hint] at ht
      have hd : HasDerivAt (fun t => φ t + B * Real.exp t)
          (∑ e, gradE G K m (fun e => y e + t) e + B * Real.exp t) t :=
        (hderiv t).add ((Real.hasDerivAt_exp t).const_mul B)
      rw [hd.deriv]
      have := hdb t (le_of_lt ht)
      have := neg_abs_le (∑ e, gradE G K m (fun e => y e + t) e)
      linarith
  have hlim := tendsto_error_shift G K m y
  have hlim2 : Filter.Tendsto (fun t : ℝ => B * Real.exp t) Filter.atBot (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.const_mul B)
  have hup : φ 0 - B ≤ 0 := by
    have hev : ∀ᶠ t in Filter.atBot, φ 0 - B ≤ φ t - B * Real.exp t := by
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
      have := hanti (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
      simpa using this
    have := ge_of_tendsto (hlim.sub hlim2) hev
    simpa using this
  have hlo : 0 ≤ φ 0 + B := by
    have hev : ∀ᶠ t in Filter.atBot, φ t + B * Real.exp t ≤ φ 0 + B := by
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
      have := hmono (Set.mem_Iic.mpr ht) (Set.mem_Iic.mpr le_rfl) ht
      simpa using this
    have := le_of_tendsto (hlim.add hlim2) hev
    simpa using this
  rw [← hφ0, abs_le]
  constructor <;> linarith

end TaylorWork

end Part_main


open DetPermanentApprox.Main in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DetPermanentApprox.Main.Graph V E) (hG : IsSimple G) (hN : 2 ≤ Fintype.card V)
    (K : ℚ) (hK : 1 ≤ K) (m : ℕ) (y : E → ℝ) (hy : y ∈ degreeRegion G (K : ℝ)) :
    |errorFunction G K m y| ≤ (beta K m : ℝ) * weightSum (expWeights y) ∧
    (∀ a : E → ℝ,
      |fderiv ℝ (fun z => fderiv ℝ (errorFunction G K m) z a) y a| ≤
        (beta K m : ℝ) * ∑ e, Real.exp (y e) * a e ^ 2) ∧
    (∀ e, |partialR (errorFunction G K m) y e| ≤ (beta K m : ℝ) * Real.exp (y e)) := by
  have hB := TaylorWork.ratioBounds_of_lemma_3_5 G hG hN K hK y hy
  refine ⟨TaylorWork.value_bound G hG hN K hK m y hy, fun a => ?_, fun e => ?_⟩
  · rw [TaylorWork.hessian_errorFunction]
    have h := TaylorWork.quadratic_bound (TaylorWork.hessE G K m y) (TaylorWork.hessE_symm G K m y)
      (fun f => (beta K m : ℝ) * Real.exp (y f))
      (fun f => TaylorWork.abs_rowsum_bound G K hK m y hB f) a
    refine h.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => by ring
  · rw [TaylorWork.partialR_errorFunction]
    exact TaylorWork.gradE_bound G K hK m y hB e
