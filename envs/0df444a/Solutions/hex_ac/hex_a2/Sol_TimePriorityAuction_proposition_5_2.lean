-- Prove2me | solution 1 for TimePriorityAuction.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:58:27.692482+00:00
-- url     : https://prove2.me/submissions/3389b56e-1eb9-4077-9cb2-b75cb062f57e

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff
import Definitions.hex_e0.hex_7f.Def_TimePriorityAuction_IsTypeSymFOC

set_option autoImplicit false

namespace TimePriorityAuction.AuxMW

open Real Set Finset TimePriorityAuction


lemma sum_update_const {N : ℕ} (i : Fin N) (k y : ℝ) :
    ∑ j, Function.update (fun _ : Fin N => k) i y j = y + ((N : ℝ) - 1) * k := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
  rw [Nat.cast_sub this]; simp

lemma upd_inl_inl {n m : ℕ} (kl kw x : ℝ) (i i' : Fin n) :
    Function.update (tsProfile n m kl kw) (Sum.inl i) x (Sum.inl i') =
      Function.update (fun _ : Fin n => kw) i x i' := by
  by_cases h : i' = i
  · subst h; simp
  · rw [Function.update_of_ne (by simpa using h), Function.update_of_ne h]; rfl

lemma upd_inl_inr {n m : ℕ} (kl kw x : ℝ) (i : Fin n) (j : Fin m) :
    Function.update (tsProfile n m kl kw) (Sum.inl i) x (Sum.inr j) = kl := by
  rw [Function.update_of_ne (by simp)]; rfl

lemma upd_inr_inl {n m : ℕ} (kl kw y : ℝ) (j : Fin m) (i : Fin n) :
    Function.update (tsProfile n m kl kw) (Sum.inr j) y (Sum.inl i) = kw := by
  rw [Function.update_of_ne (by simp)]; rfl

lemma upd_inr_inr {n m : ℕ} (kl kw y : ℝ) (j j' : Fin m) :
    Function.update (tsProfile n m kl kw) (Sum.inr j) y (Sum.inr j') =
      Function.update (fun _ : Fin m => kl) j y j' := by
  by_cases h : j' = j
  · subst h; simp
  · rw [Function.update_of_ne (by simpa using h), Function.update_of_ne h]; rfl

lemma mw_winner_dev {n m : ℕ} (V C lam T kl kw x : ℝ) (i : Fin n) :
    mwPayoff n m V C lam T (Sum.inl i) (Function.update (tsProfile n m kl kw) (Sum.inl i) x) =
      V * (x / (x + ((n : ℝ) - 1) * kw) * (1 - ((m : ℝ) * kl) /
        ((x + ((n : ℝ) - 1) * kw) + (m : ℝ) * kl) *
          Real.exp (-(lam * T * (x + ((n : ℝ) - 1) * kw))))) - C * x := by
  simp only [mwPayoff, upd_inl_inl, upd_inl_inr, Function.update_self, sum_update_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma mw_loser_dev {n m : ℕ} (V C lam T kl kw y : ℝ) (j : Fin m) :
    mwPayoff n m V C lam T (Sum.inr j) (Function.update (tsProfile n m kl kw) (Sum.inr j) y) =
      V * (y / ((n : ℝ) * kw + (y + ((m : ℝ) - 1) * kl)) *
        Real.exp (-(lam * T * ((n : ℝ) * kw)))) - C * y := by
  simp only [mwPayoff, upd_inr_inl, upd_inr_inr, Function.update_self, sum_update_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma upd_inl_self {n m : ℕ} (kl kw : ℝ) (i : Fin n) :
    Function.update (tsProfile n m kl kw) (Sum.inl i) kw = tsProfile n m kl kw := by
  funext q; rcases q with i' | j
  · rw [upd_inl_inl]; by_cases h : i' = i
    · subst h; simp [tsProfile]
    · rw [Function.update_of_ne h]; rfl
  · rw [upd_inl_inr]; rfl

lemma upd_inr_self {n m : ℕ} (kl kw : ℝ) (j : Fin m) :
    Function.update (tsProfile n m kl kw) (Sum.inr j) kl = tsProfile n m kl kw := by
  funext q; rcases q with i | j'
  · rw [upd_inr_inl]; rfl
  · rw [upd_inr_inr]; by_cases h : j' = j
    · subst h; simp [tsProfile]
    · rw [Function.update_of_ne h]; rfl

lemma mw_winner_at {n m : ℕ} (V C lam T kl kw : ℝ) (i : Fin n) :
    mwPayoff n m V C lam T (Sum.inl i) (tsProfile n m kl kw) =
      V * (kw / (kw + ((n : ℝ) - 1) * kw) * (1 - ((m : ℝ) * kl) /
        ((kw + ((n : ℝ) - 1) * kw) + (m : ℝ) * kl) *
          Real.exp (-(lam * T * (kw + ((n : ℝ) - 1) * kw))))) - C * kw := by
  rw [← mw_winner_dev, upd_inl_self]

lemma mw_loser_at {n m : ℕ} (V C lam T kl kw : ℝ) (j : Fin m) :
    mwPayoff n m V C lam T (Sum.inr j) (tsProfile n m kl kw) =
      V * (kl / ((n : ℝ) * kw + (kl + ((m : ℝ) - 1) * kl)) *
        Real.exp (-(lam * T * ((n : ℝ) * kw)))) - C * kl := by
  rw [← mw_loser_dev, upd_inr_self]



/-- winner gross share as a function of own effort `x` (others' total `a`, losers' total `L`). -/
noncomputable def sw (a L τ x : ℝ) : ℝ :=
  x / (x + a) * (1 - L / ((x + a) + L) * Real.exp (-(τ * (x + a))))

noncomputable def phiW (a L τ x : ℝ) : ℝ := Real.exp (-(τ * (x + a))) / ((x + a) + L)
noncomputable def psiW (a L τ x : ℝ) : ℝ :=
  Real.exp (-(τ * (x + a))) * (τ / ((x + a) + L) + 1 / ((x + a) + L) ^ 2)
noncomputable def chiW (a L τ x : ℝ) : ℝ :=
  Real.exp (-(τ * (x + a))) * (τ ^ 2 / ((x + a) + L) + 2 * τ / ((x + a) + L) ^ 2 +
    2 / ((x + a) + L) ^ 3)

noncomputable def sw1 (a L τ x : ℝ) : ℝ :=
  a / (x + a) ^ 2 * (1 - L * phiW a L τ x) + x / (x + a) * (L * psiW a L τ x)

noncomputable def sw2 (a L τ x : ℝ) : ℝ :=
  -2 * a * (1 - L * phiW a L τ x) / (x + a) ^ 3 + 2 * a * L * psiW a L τ x / (x + a) ^ 2 -
    L * (x / (x + a)) * chiW a L τ x

lemma sw_eq (a L τ x : ℝ) : sw a L τ x = x / (x + a) * (1 - L * phiW a L τ x) := by
  unfold sw phiW; ring

section
variable {a L τ x : ℝ}

lemma hasDerivAt_expW : HasDerivAt (fun x => Real.exp (-(τ * (x + a))))
    (Real.exp (-(τ * (x + a))) * (-τ)) x := by
  have h1 : HasDerivAt (fun x => -(τ * (x + a))) (-τ) x := by
    have := (((hasDerivAt_id x).add_const a).const_mul τ).neg
    exact this.congr_deriv (by simp)
  exact h1.exp

lemma hasDerivAt_wL : HasDerivAt (fun x => (x + a) + L) 1 x := by
  simpa using ((hasDerivAt_id x).add_const a).add_const L

lemma hasDerivAt_phiW (h : 0 < (x + a) + L) :
    HasDerivAt (phiW a L τ) (-psiW a L τ x) x := by
  have h1 := (hasDerivAt_expW (a := a) (τ := τ) (x := x)).div
    (hasDerivAt_wL (a := a) (L := L) (x := x)) h.ne'
  refine h1.congr_deriv ?_
  unfold psiW
  field_simp; ring

lemma hasDerivAt_psiW (h : 0 < (x + a) + L) :
    HasDerivAt (psiW a L τ) (-chiW a L τ x) x := by
  have hd := hasDerivAt_wL (a := a) (L := L) (x := x)
  have hA := (hasDerivAt_const x τ).div hd h.ne'
  have hB := (hasDerivAt_const x (1 : ℝ)).div (hd.pow 2) (pow_ne_zero 2 h.ne')
  have := (hasDerivAt_expW (a := a) (τ := τ) (x := x)).mul (hA.add hB)
  refine this.congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  unfold chiW
  field_simp; ring

lemma hasDerivAt_xdiv (hw : 0 < x + a) :
    HasDerivAt (fun x => x / (x + a)) (a / (x + a) ^ 2) x := by
  have := (hasDerivAt_id x).div ((hasDerivAt_id x).add_const a) hw.ne'
  refine this.congr_deriv ?_
  simp

lemma hasDerivAt_sw (hw : 0 < x + a) (hL : 0 < L) :
    HasDerivAt (sw a L τ) (sw1 a L τ x) x := by
  have hwL : 0 < (x + a) + L := by linarith
  have h2 := ((hasDerivAt_phiW (τ := τ) hwL).const_mul L).const_sub 1
  have := (hasDerivAt_xdiv hw).mul h2
  have heq : sw a L τ = fun x => x / (x + a) * (1 - L * phiW a L τ x) := by
    funext y; exact sw_eq a L τ y
  rw [heq]
  refine this.congr_deriv ?_
  unfold sw1; ring

lemma hasDerivAt_sw1 (hw : 0 < x + a) (hL : 0 < L) :
    HasDerivAt (sw1 a L τ) (sw2 a L τ x) x := by
  have hwL : 0 < (x + a) + L := by linarith
  have hd : HasDerivAt (fun x => (x + a) ^ 2) (2 * (x + a) ^ 1 * 1) x :=
    ((hasDerivAt_id x).add_const a).pow 2
  have hA := (hasDerivAt_const x a).div hd (pow_ne_zero 2 hw.ne')
  have hP := ((hasDerivAt_phiW (τ := τ) hwL).const_mul L).const_sub 1
  have hQ := (hasDerivAt_psiW (τ := τ) hwL).const_mul L
  have := (hA.mul hP).add ((hasDerivAt_xdiv hw).mul hQ)
  refine this.congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  unfold sw2
  field_simp; ring

lemma sw2_nonpos (ha : 0 ≤ a) (hL : 0 < L) (hτ : 0 ≤ τ) (hx : 0 < x) :
    sw2 a L τ x ≤ 0 := by
  have hw : 0 < x + a := by linarith
  have hwL : 0 < (x + a) + L := by linarith
  set w := x + a with hwdef
  set E := Real.exp (-(τ * w)) with hE
  have hEp : 0 < E := Real.exp_pos _
  have hE1 : E * (1 + τ * w) ≤ 1 := by
    have h := Real.add_one_le_exp (τ * w)
    have : E * Real.exp (τ * w) = 1 := by rw [hE, ← Real.exp_add]; simp
    nlinarith
  have hE1' : E ≤ 1 := by
    have : 0 ≤ τ * w := by positivity
    nlinarith
  -- L (φ + w ψ) ≤ 1
  have key : L * (phiW a L τ x + w * psiW a L τ x) ≤ 1 := by
    unfold phiW psiW
    rw [← hwdef, ← hE]
    have e : L * (E / (w + L) + w * (E * (τ / (w + L) + 1 / (w + L) ^ 2))) =
        L * (E * (1 + τ * w)) / (w + L) + L * w * E / (w + L) ^ 2 := by
      field_simp; ring
    rw [e]
    have h1 : L * (E * (1 + τ * w)) / (w + L) ≤ L / (w + L) := by
      apply div_le_div_of_nonneg_right _ hwL.le
      nlinarith
    have h2 : L * w * E / (w + L) ^ 2 ≤ L * w / (w + L) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ L * w := by positivity
      nlinarith
    have h3 : L / (w + L) + L * w / (w + L) ^ 2 ≤ 1 := by
      rw [div_add_div _ _ hwL.ne' (by positivity), div_le_one (by positivity)]
      have : (w + L) * (w + L) ^ 2 - (L * (w + L) ^ 2 + (w + L) * (L * w)) = (w + L) * w ^ 2 := by
        ring
      nlinarith [mul_nonneg hwL.le (sq_nonneg w)]
    linarith
  have hchi : 0 ≤ chiW a L τ x := by unfold chiW; positivity
  unfold sw2
  rw [← hwdef]
  have e2 : -2 * a * (1 - L * phiW a L τ x) / w ^ 3 + 2 * a * L * psiW a L τ x / w ^ 2 =
      2 * a / w ^ 3 * (L * (phiW a L τ x + w * psiW a L τ x) - 1) := by
    field_simp; ring
  rw [e2]
  have t1 : 2 * a / w ^ 3 * (L * (phiW a L τ x + w * psiW a L τ x) - 1) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
  have t2 : 0 ≤ L * (x / w) * chiW a L τ x := by positivity
  linarith

lemma sw_nonneg (ha : 0 ≤ a) (hL : 0 < L) (hτ : 0 ≤ τ) (hx : 0 ≤ x) : 0 ≤ sw a L τ x := by
  unfold sw
  apply mul_nonneg (div_nonneg hx (by linarith))
  have hwL : 0 < (x + a) + L := by linarith
  have h1 : L / ((x + a) + L) ≤ 1 := by rw [div_le_one hwL]; linarith
  have h2 : Real.exp (-(τ * (x + a))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ τ * (x + a) := by
      apply mul_nonneg hτ; linarith
    linarith
  have h3 : 0 ≤ L / ((x + a) + L) := by positivity
  nlinarith [Real.exp_pos (-(τ * (x + a)))]

end

/-- Global optimality of a critical point of the winner's payoff. -/
lemma winner_global {V C a L τ x₀ : ℝ} (hV : 0 < V) (hC : 0 < C) (ha : 0 ≤ a) (hL : 0 < L)
    (hτ : 0 ≤ τ) (hx₀ : 0 < x₀) (hfoc : C = V * sw1 a L τ x₀) :
    ∀ x, 0 ≤ x → V * sw a L τ x - C * x ≤ V * sw a L τ x₀ - C * x₀ := by
  set f : ℝ → ℝ := fun x => V * sw a L τ x - C * x with hf
  have hderiv : ∀ x, 0 < x → HasDerivAt f (V * sw1 a L τ x - C) x := by
    intro x hx
    have := ((hasDerivAt_sw (τ := τ) (by linarith : 0 < x + a) hL).const_mul V).sub
      ((hasDerivAt_id x).const_mul C)
    exact this.congr_deriv (by simp)
  have hderiv2 : ∀ x, 0 < x → HasDerivAt (fun x => V * sw1 a L τ x - C)
      (V * sw2 a L τ x) x := by
    intro x hx
    have := ((hasDerivAt_sw1 (τ := τ) (by linarith : 0 < x + a) hL).const_mul V).sub_const C
    exact this
  have hconc : ConcaveOn ℝ (Ioi 0) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0)
      (f' := fun x => V * sw1 a L τ x - C) (f'' := fun x => V * sw2 a L τ x)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioi] at hx; exact (hderiv x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Ioi] at hx; exact (hderiv2 x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Ioi] at hx
      exact mul_nonpos_of_nonneg_of_nonpos hV.le (sw2_nonpos ha hL hτ hx)
  have h0 : V * sw1 a L τ x₀ - C = 0 := by rw [hfoc]; ring
  have hd0 : HasDerivAt f 0 x₀ := by rw [← h0]; exact hderiv x₀ hx₀
  have hpos : ∀ x, 0 < x → f x ≤ f x₀ := by
    intro x hx
    rcases lt_trichotomy x x₀ with hlt | heq | hgt
    · have := hconc.le_slope_of_hasDerivAt (mem_Ioi.mpr hx) (mem_Ioi.mpr hx₀) hlt hd0
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at this
      linarith
    · rw [heq]
    · have := hconc.slope_le_of_hasDerivAt (mem_Ioi.mpr hx₀) (mem_Ioi.mpr hx) hgt hd0
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at this
      linarith
  intro x hx
  rcases hx.lt_or_eq with hx' | hx'
  · exact hpos x hx'
  · subst hx'
    show f 0 ≤ f x₀
    have hf0 : f 0 = 0 := by simp [hf, sw]
    rw [hf0]
    by_contra hneg
    push Not at hneg
    set ε := -f x₀ / (2 * C) with hε
    have hεp : 0 < ε := by rw [hε]; apply div_pos (by linarith) (by positivity)
    have h1 := hpos ε hεp
    have h2 : -C * ε ≤ f ε := by
      show -C * ε ≤ V * sw a L τ ε - C * ε
      have := sw_nonneg (τ := τ) ha hL hτ hεp.le
      nlinarith
    have h3 : -C * ε = f x₀ / 2 := by rw [hε]; field_simp
    linarith

/-- Loser deviation inequality at a solution of the loser FOC (linear cost). -/
lemma loser_dev_le {V c E kl B y : ℝ} (hV : 0 < V) (hE : 0 < E) (hkl : 0 < kl) (hB : 0 < B)
    (hy : 0 ≤ y) (hfoc : c = V * (B / (kl + B) ^ 2 * E)) :
    V * (y / (y + B) * E) - c * y ≤ V * (kl / (kl + B) * E) - c * kl := by
  have h1 : 0 < kl + B := by linarith
  have h2 : 0 < y + B := by linarith
  have key : V * (kl / (kl + B) * E) - c * kl - (V * (y / (y + B) * E) - c * y) =
      V * E * B * (kl - y) ^ 2 / ((kl + B) ^ 2 * (y + B)) := by
    rw [hfoc]; field_simp; ring
  have : 0 ≤ V * E * B * (kl - y) ^ 2 / ((kl + B) ^ 2 * (y + B)) := by positivity
  linarith

/-- First-order condition at an interior global maximum on `[0, ∞)`. -/
lemma foc_of_max {f : ℝ → ℝ} {x f' : ℝ} (hx : 0 < x) (hmax : ∀ y, 0 ≤ y → f y ≤ f x)
    (hf : HasDerivAt f f' x) : f' = 0 := by
  apply IsLocalMax.hasDerivAt_eq_zero _ hf
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact hmax y (le_of_lt hy)



lemma winner_payoff_eq {n m : ℕ} (V C lam T kl kw x : ℝ) (i : Fin n) :
    mwPayoff n m V C lam T (Sum.inl i) (Function.update (tsProfile n m kl kw) (Sum.inl i) x) =
      V * sw (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) x - C * x := by
  rw [mw_winner_dev]; rfl

lemma winner_payoff_at_eq {n m : ℕ} (V C lam T kl kw : ℝ) (i : Fin n) :
    mwPayoff n m V C lam T (Sum.inl i) (tsProfile n m kl kw) =
      V * sw (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) kw - C * kw := by
  rw [mw_winner_at]; rfl

lemma loser_payoff_eq {n m : ℕ} (V C lam T kl kw y : ℝ) (j : Fin m) :
    mwPayoff n m V C lam T (Sum.inr j) (Function.update (tsProfile n m kl kw) (Sum.inr j) y) =
      V * (y / (y + ((n : ℝ) * kw + ((m : ℝ) - 1) * kl)) *
        Real.exp (-(lam * T * ((n : ℝ) * kw)))) - C * y := by
  rw [mw_loser_dev]; congr 3; ring

lemma loser_payoff_at_eq {n m : ℕ} (V C lam T kl kw : ℝ) (j : Fin m) :
    mwPayoff n m V C lam T (Sum.inr j) (tsProfile n m kl kw) =
      V * (kl / (kl + ((n : ℝ) * kw + ((m : ℝ) - 1) * kl)) *
        Real.exp (-(lam * T * ((n : ℝ) * kw)))) - C * kl := by
  rw [mw_loser_at]; congr 3; ring

/-- The two normalized first-order conditions. -/
def NormFOC (n m : ℕ) (V C lam T kl kw : ℝ) : Prop :=
  C = V * sw1 (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) kw ∧
  C = V * (((n : ℝ) * kw + ((m : ℝ) - 1) * kl) / (kl + ((n : ℝ) * kw + ((m : ℝ) - 1) * kl)) ^ 2
    * Real.exp (-(lam * T * ((n : ℝ) * kw))))

lemma foc_of_tsne {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {V C lam T kl kw : ℝ}
    (hkl : 0 < kl) (hkw : 0 < kw) (h : IsTSNE n m V C lam T kl kw) :
    NormFOC n m V C lam T kl kw := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin m := ⟨0, by omega⟩
  constructor
  · have hmax : ∀ x, 0 ≤ x → V * sw (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) x - C * x ≤
        V * sw (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) kw - C * kw := by
      intro x hx
      have := h.2 (Sum.inl i0) x (mem_Ici.mpr hx)
      rwa [winner_payoff_eq, winner_payoff_at_eq] at this
    have ha : 0 < kw + ((n : ℝ) - 1) * kw := by nlinarith
    have hL : 0 < (m : ℝ) * kl := by positivity
    have hd := ((hasDerivAt_sw (τ := lam * T) ha hL).const_mul V).sub ((hasDerivAt_id kw).const_mul C)
    have := foc_of_max hkw hmax hd
    linarith
  · set B := (n : ℝ) * kw + ((m : ℝ) - 1) * kl with hB
    have hBp : 0 < B := by rw [hB]; nlinarith
    set E := Real.exp (-(lam * T * ((n : ℝ) * kw)))
    have hmax : ∀ y, 0 ≤ y → V * (y / (y + B) * E) - C * y ≤ V * (kl / (kl + B) * E) - C * kl := by
      intro y hy
      have := h.2 (Sum.inr j0) y (mem_Ici.mpr hy)
      rwa [loser_payoff_eq, loser_payoff_at_eq] at this
    have hne : kl + B ≠ 0 := by linarith
    have hd : HasDerivAt (fun y => V * (y / (y + B) * E) - C * y)
        (V * ((1 * (kl + B) - kl * 1) / (kl + B) ^ 2 * E) - C * 1) kl := by
      apply HasDerivAt.sub _ ((hasDerivAt_id kl).const_mul C)
      apply HasDerivAt.const_mul
      apply HasDerivAt.mul_const
      exact (hasDerivAt_id kl).div ((hasDerivAt_id kl).add_const B) hne
    have := foc_of_max hkl hmax hd
    have e : (1 * (kl + B) - kl * 1) = B := by ring
    rw [e] at this
    linarith

lemma tsne_of_foc {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {V C lam T kl kw : ℝ} (hV : 0 < V)
    (hC : 0 < C) (hτ : 0 ≤ lam * T) (hkl : 0 < kl) (hkw : 0 < kw)
    (h : NormFOC n m V C lam T kl kw) : IsTSNE n m V C lam T kl kw := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun q => ?_, fun q y hy => ?_⟩
  · rcases q with i | j
    · exact mem_Ici.mpr hkw.le
    · exact mem_Ici.mpr hkl.le
  rcases q with i | j
  · rw [winner_payoff_eq, winner_payoff_at_eq]
    have ha : 0 ≤ ((n : ℝ) - 1) * kw := by nlinarith
    have hL : 0 < (m : ℝ) * kl := by positivity
    exact winner_global hV hC ha hL hτ hkw h.1 y hy
  · rw [loser_payoff_eq, loser_payoff_at_eq]
    have hB : 0 < (n : ℝ) * kw + ((m : ℝ) - 1) * kl := by nlinarith
    exact loser_dev_le hV (Real.exp_pos _) hkl hB hy h.2

lemma normFOC_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {V C lam T kl kw : ℝ}
    (hkl : 0 < kl) (hkw : 0 < kw) :
    NormFOC n m V C lam T kl kw ↔ IsTypeSymFOC (n + m) V C lam T (n : ℝ) kl kw := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hNm : ((n + m : ℕ) : ℝ) - n = m := by push_cast; ring
  unfold NormFOC IsTypeSymFOC
  rw [hNm]
  have e1 : sw1 (((n : ℝ) - 1) * kw) ((m : ℝ) * kl) (lam * T) kw =
      ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * kw) *
        (1 - (m : ℝ) * kl / ((n : ℝ) * kw + (m : ℝ) * kl) *
          Real.exp (-(lam * T * (n : ℝ) * kw))) +
      (1 / (n : ℝ)) * ((m : ℝ) * kl / ((n : ℝ) * kw + (m : ℝ) * kl) ^ 2 +
        lam * T * ((m : ℝ) * kl / ((n : ℝ) * kw + (m : ℝ) * kl))) *
        Real.exp (-(lam * T * (n : ℝ) * kw)) := by
    unfold sw1 phiW psiW
    have e : kw + ((n : ℝ) - 1) * kw = (n : ℝ) * kw := by ring
    rw [e, show lam * T * ((n : ℝ) * kw) = lam * T * (n : ℝ) * kw by ring]
    have : 0 < (n : ℝ) * kw := by positivity
    have : 0 < (n : ℝ) * kw + (m : ℝ) * kl := by positivity
    field_simp
    ring
  have e2 : ((n : ℝ) * kw + ((m : ℝ) - 1) * kl) / (kl + ((n : ℝ) * kw + ((m : ℝ) - 1) * kl)) ^ 2 *
        Real.exp (-(lam * T * ((n : ℝ) * kw))) =
      ((n : ℝ) * kw + ((m : ℝ) - (n : ℝ) - 1 + (n : ℝ)) * kl) / ((n : ℝ) * kw + (m : ℝ) * kl) ^ 2 *
        Real.exp (-(lam * T * (n : ℝ) * kw)) := by
    rw [show lam * T * ((n : ℝ) * kw) = lam * T * (n : ℝ) * kw by ring]
    congr 2
    · ring
    · ring
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h2]; ring_nf
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h2]; ring_nf

theorem tsne_iff_typeSymFOC (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (V C lam T kl kw : ℝ)
    (hV : 0 < V) (hC : 0 < C) (hτ : 0 ≤ lam * T) (hkl : 0 < kl) (hkw : 0 < kw) :
    IsTSNE n m V C lam T kl kw ↔ IsTypeSymFOC (n + m) V C lam T (n : ℝ) kl kw := by
  rw [← normFOC_iff hn hm hkl hkw]
  exact ⟨foc_of_tsne hn hm hkl hkw, tsne_of_foc hn hm hV hC hτ hkl hkw⟩



noncomputable def bq (n m s : ℝ) : ℝ := 2 * m + n + m * s
noncomputable def Dq (n m s : ℝ) : ℝ := bq n m s ^ 2 - 4 * (n + m) * m * (n - (n - 1) * Real.exp s)
noncomputable def pq (n m s : ℝ) : ℝ := (bq n m s - Real.sqrt (Dq n m s)) / (2 * (n + m))

section
variable {n m s : ℝ}

lemma Dq_ge (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) : n ^ 2 ≤ Dq n m s := by
  unfold Dq bq
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h1 : 0 ≤ 4 * (n + m) * m * (n - 1) * (Real.exp s - 1) := by
    apply mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have h2 : (2 * m + n) ^ 2 ≤ (2 * m + n + m * s) ^ 2 := by
    have : 0 ≤ m * s := mul_nonneg hm hs
    nlinarith
  nlinarith

lemma Dq_pos (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) : 0 < Dq n m s :=
  lt_of_lt_of_le (by positivity) (Dq_ge hn hm hs)

lemma sqrtDq_ge (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) : n ≤ Real.sqrt (Dq n m s) := by
  calc n = Real.sqrt (n ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (Dq n m s) := Real.sqrt_le_sqrt (Dq_ge hn hm hs)

lemma pq_quad (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    (n + m) * pq n m s ^ 2 - bq n m s * pq n m s + m * n - m * (n - 1) * Real.exp s = 0 := by
  have hD := Dq_pos hn hm hs
  have hR : Real.sqrt (Dq n m s) ^ 2 =
      bq n m s ^ 2 - 4 * (n + m) * m * (n - (n - 1) * Real.exp s) := Real.sq_sqrt hD.le
  have hN : 0 < n + m := by linarith
  unfold pq
  field_simp
  linear_combination hR

lemma pq_zero (hn : 1 ≤ n) (hm : 0 ≤ m) : pq n m 0 = m / (n + m) := by
  unfold pq Dq bq
  have : (2 * m + n + m * 0) ^ 2 - 4 * (n + m) * m * (n - (n - 1) * Real.exp 0) = n ^ 2 := by
    simp; ring
  rw [this, Real.sqrt_sq (by linarith)]
  have hN : 0 < n + m := by linarith
  field_simp; ring

lemma pq_pos (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) (h : (n - 1) * Real.exp s < n) :
    0 < pq n m s := by
  unfold pq
  have hN : 0 < n + m := by linarith
  apply div_pos _ (by positivity)
  have hb : 0 < bq n m s := by unfold bq; positivity
  have hlt : Dq n m s < bq n m s ^ 2 := by
    unfold Dq
    have : 0 < 4 * (n + m) * m * (n - (n - 1) * Real.exp s) := by
      apply mul_pos (by positivity) (by linarith)
    linarith
  have : Real.sqrt (Dq n m s) < bq n m s := by
    rw [show bq n m s = Real.sqrt (bq n m s ^ 2) by rw [Real.sqrt_sq hb.le]]
    exact Real.sqrt_lt_sqrt (Dq_pos hn hm.le hs).le hlt
  linarith

lemma pq_lt_one (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) (h : m * s < n) : pq n m s < 1 := by
  unfold pq
  have hN : 0 < n + m := by linarith
  rw [div_lt_one (by positivity)]
  have := sqrtDq_ge hn hm hs
  unfold bq
  nlinarith

lemma pq_le_one (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) : pq n m s ≤ 1 := by
  -- general: (b - 2N) < sqrt D  or b - 2N ≤ 0
  unfold pq
  have hN : 0 < n + m := by linarith
  rw [div_le_one (by positivity)]
  have hD := Dq_pos hn hm hs
  by_cases hc : bq n m s - 2 * (n + m) ≤ 0
  · have := Real.sqrt_nonneg (Dq n m s); linarith
  · push Not at hc
    have key : (bq n m s - 2 * (n + m)) ^ 2 ≤ Dq n m s := by
      unfold Dq
      have he := Real.add_one_le_exp s
      have : bq n m s ^ 2 - 4 * (n + m) * m * (n - (n - 1) * Real.exp s) -
          (bq n m s - 2 * (n + m)) ^ 2 =
          4 * (n + m) * m * (1 + s - n + (n - 1) * Real.exp s) := by unfold bq; ring
      have h2 : 0 ≤ 1 + s - n + (n - 1) * Real.exp s := by nlinarith
      have : 0 ≤ 4 * (n + m) * m * (1 + s - n + (n - 1) * Real.exp s) := by positivity
      linarith
    have := Real.sqrt_le_sqrt key
    rw [Real.sqrt_sq hc.le] at this
    linarith

lemma hasDerivAt_pq (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    HasDerivAt (pq n m) (-m * (pq n m s + (n - 1) * Real.exp s) / Real.sqrt (Dq n m s)) s := by
  have hD := Dq_pos hn hm hs
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr hD
  have hN : 0 < n + m := by linarith
  have hb : HasDerivAt (bq n m) m s := by
    have := ((hasDerivAt_id s).const_mul m).const_add (2 * m + n)
    unfold bq; exact this.congr_deriv (by simp)
  have hDd : HasDerivAt (Dq n m)
      (2 * bq n m s ^ 1 * m - 4 * (n + m) * m * (-( (n - 1) * Real.exp s))) s := by
    have := (hb.pow 2).sub (((Real.hasDerivAt_exp s).const_mul (n - 1)).const_sub n
      |>.const_mul (4 * (n + m) * m))
    unfold Dq
    exact this.congr_deriv (by simp)
  have hsq := hDd.sqrt hD.ne'
  have := (hb.sub hsq).div_const (2 * (n + m))
  unfold pq
  refine this.congr_deriv ?_
  have hR2 : Real.sqrt (Dq n m s) ^ 2 = Dq n m s := Real.sq_sqrt hD.le
  field_simp
  ring

/-- Only one root of the quadratic lies in `(0,1)`. -/
lemma root_unique (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) {p₁ p₂ : ℝ}
    (_h1 : 0 < p₁) (h1' : p₁ < 1) (_h2 : 0 < p₂) (h2' : p₂ < 1)
    (q1 : (n + m) * p₁ ^ 2 - bq n m s * p₁ + m * n - m * (n - 1) * Real.exp s = 0)
    (q2 : (n + m) * p₂ ^ 2 - bq n m s * p₂ + m * n - m * (n - 1) * Real.exp s = 0) :
    p₁ = p₂ := by
  by_contra hne
  have hN : 0 < n + m := by linarith
  have hsum : (n + m) * (p₁ + p₂) = bq n m s := by
    have : (p₁ - p₂) * ((n + m) * (p₁ + p₂) - bq n m s) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linarith
  have hQ1 : (n + m) - bq n m s + m * n - m * (n - 1) * Real.exp s ≤ 0 := by
    unfold bq
    have he := Real.add_one_le_exp s
    have : (n + m) - (2 * m + n + m * s) + m * n - m * (n - 1) * Real.exp s =
        m * ((n - 1) * (1 - Real.exp s) - s) := by ring
    rw [this]
    apply mul_nonpos_of_nonneg_of_nonpos hm.le
    nlinarith
  have hprod : m * n - m * (n - 1) * Real.exp s = (n + m) * (p₁ * p₂) := by
    have : m * n - m * (n - 1) * Real.exp s = -( (n + m) * p₁ ^ 2) + bq n m s * p₁ := by linarith
    rw [this, ← hsum]; ring
  have : (n + m) - bq n m s + m * n - m * (n - 1) * Real.exp s =
      (n + m) * ((1 - p₁) * (1 - p₂)) := by
    rw [← hsum]; linear_combination hprod
  have hpos : 0 < (n + m) * ((1 - p₁) * (1 - p₂)) := by
    apply mul_pos hN; apply mul_pos <;> linarith
  linarith

end



/-- Reparametrization of the type-symmetric first-order system. -/
theorem typeSymFOC_iff {N : ℕ} {n m V C lam T kl kw : ℝ} (hNm : (N : ℝ) = n + m)
    (hn : 1 ≤ n) (hm : 0 < m) (hV : 0 < V) (hkl : 0 < kl) (hkw : 0 < kw) :
    IsTypeSymFOC N V C lam T n kl kw ↔
      (C / V * (n * kw + m * kl) =
          (1 - m * kl / (n * kw + m * kl) / m) * Real.exp (-(lam * T * n * kw)) ∧
        (n + m) * (m * kl / (n * kw + m * kl)) ^ 2 -
          bq n m (lam * T * n * kw) * (m * kl / (n * kw + m * kl)) + m * n -
          m * (n - 1) * Real.exp (lam * T * n * kw) = 0) := by
  have hNm' : (N : ℝ) - n = m := by rw [hNm]; ring
  unfold IsTypeSymFOC
  rw [hNm']
  set K := n * kw + m * kl with hK
  have hn0 : 0 < n := by linarith
  have hKp : 0 < K := by rw [hK]; positivity
  set s := lam * T * n * kw with hs
  set E := Real.exp (-s) with hE
  have hEp : 0 < E := Real.exp_pos _
  have hEs : Real.exp s = 1 / E := by rw [hE, Real.exp_neg]; field_simp
  rw [hEs]
  set X := (n + m) * (m * kl / K) ^ 2 - bq n m s * (m * kl / K) + m * n - m * (n - 1) * (1 / E)
    with hX
  -- identity: winner bracket - loser bracket = - E X / (m n W)
  have hid : ((n - 1) / (n ^ 2 * kw) * (1 - m * kl / K * E) +
      1 / n * (m * kl / K ^ 2 + lam * T * (m * kl / K)) * E) -
      ((n * kw + (m - 1) * kl) / K ^ 2 * E) = - (E * X) / (m * n * (n * kw)) := by
    rw [hX]; unfold bq; rw [hs, hK]
    field_simp
    ring
  have hL_iff : C = V * ((n * kw + (m - 1) * kl) / K ^ 2 * E) ↔
      C / V * K = (1 - m * kl / K / m) * E := by
    constructor
    · intro h; rw [h]; field_simp; rw [hK]; ring
    · intro h
      have hc : C = C / V * K * (V / K) := by field_simp
      rw [hc, h]; rw [hK] at hKp ⊢; field_simp; ring
  constructor
  · rintro ⟨hW, hL⟩
    refine ⟨hL_iff.mp hL, ?_⟩
    have : V * (- (E * X) / (m * n * (n * kw))) = 0 := by
      rw [← hid, mul_sub, ← hW, ← hL]; ring
    have hne : V * E / (m * n * (n * kw)) ≠ 0 := by positivity
    have : V * E / (m * n * (n * kw)) * X = 0 := by
      rw [← neg_eq_zero, ← this]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact h
  · rintro ⟨hA, hB⟩
    have hL := hL_iff.mpr hA
    refine ⟨?_, hL⟩
    have : (n - 1) / (n ^ 2 * kw) * (1 - m * kl / K * E) +
        1 / n * (m * kl / K ^ 2 + lam * T * (m * kl / K)) * E =
        (n * kw + (m - 1) * kl) / K ^ 2 * E := by
      have := hid; rw [hB, mul_zero, neg_zero, zero_div] at this; linarith
    rw [this]; exact hL



noncomputable def Kq (n m ρ s : ℝ) : ℝ := (1 - pq n m s / m) * Real.exp (-s) / ρ
noncomputable def τq (n m ρ s : ℝ) : ℝ :=
  ρ * s * Real.exp s / ((1 - pq n m s) * (1 - pq n m s / m))
noncomputable def uq (n m s : ℝ) : ℝ := Real.exp (-s) * (pq n m s / m) ^ 2

section
variable {n m : ℝ}

lemma pq_continuousOn (hn : 1 ≤ n) (hm : 0 ≤ m) (a : ℝ) :
    ContinuousOn (pq n m) (Icc 0 a) := fun s hs =>
  (hasDerivAt_pq hn hm hs.1).continuousAt.continuousWithinAt

/-- `pq` is strictly decreasing wherever it is positive. -/
lemma pq_strictAntiOn (hn : 1 ≤ n) (hm : 0 < m) {a : ℝ}
    (hpos : ∀ s ∈ Icc 0 a, 0 < pq n m s) : StrictAntiOn (pq n m) (Icc 0 a) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 a) (pq_continuousOn hn hm.le a)
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_pq hn hm.le hs.1.le).deriv]
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr (Dq_pos hn hm.le hs.1.le)
  have hp := hpos s (Ioo_subset_Icc_self hs)
  have : 0 ≤ (n - 1) * Real.exp s := mul_nonneg (by linarith) (Real.exp_pos s).le
  apply div_neg_of_neg_of_pos _ hR
  nlinarith

lemma sqrtDq_eq {s : ℝ} (hn : 1 ≤ n) (hm : 0 ≤ m) :
    Real.sqrt (Dq n m s) = bq n m s - 2 * (n + m) * pq n m s := by
  unfold pq
  have hN : 0 < n + m := by linarith
  field_simp; ring

lemma hasDerivAt_Kq {ρ s : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) :
    HasDerivAt (Kq n m ρ)
      (-(Real.exp (-s) * ((m - pq n m s) * Real.sqrt (Dq n m s) -
        m * (pq n m s + (n - 1) * Real.exp s)) / (ρ * m * Real.sqrt (Dq n m s)))) s := by
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr (Dq_pos hn hm.le hs)
  have hp := hasDerivAt_pq hn hm.le hs
  have he : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-s) * (-1)) s := by
    have := (hasDerivAt_neg s).exp; exact this
  have := (((hp.div_const m).const_sub 1).mul he).div_const ρ
  unfold Kq
  refine this.congr_deriv ?_
  by_cases hρ : ρ = 0
  · subst hρ; simp
  field_simp
  ring

lemma h_pos {s : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) (hp0 : 0 ≤ pq n m s)
    (hp1 : pq n m s < m / (n + m)) :
    0 < (m - pq n m s) * Real.sqrt (Dq n m s) - m * (pq n m s + (n - 1) * Real.exp s) := by
  have hN : 0 < n + m := by linarith
  have hq := pq_quad hn hm.le hs
  rw [sqrtDq_eq hn hm.le]
  set p := pq n m s
  have e : (m - p) * (bq n m s - 2 * (n + m) * p) - m * (p + (n - 1) * Real.exp s) =
      (n + m) * (p - m / (n + m)) * (p - 2 * m) + m ^ 2 * s := by
    have : m * (n - 1) * Real.exp s = (n + m) * p ^ 2 - bq n m s * p + m * n := by linarith
    have e2 : m * (p + (n - 1) * Real.exp s) = m * p + ((n + m) * p ^ 2 - bq n m s * p + m * n) := by
      rw [← this]; ring
    rw [e2]; unfold bq; field_simp; ring
  rw [e]
  have h1 : p - m / (n + m) < 0 := by linarith
  have h2 : p - 2 * m < 0 := by
    have : m / (n + m) ≤ m := by
      rw [div_le_iff₀ hN]; nlinarith
    linarith
  have : 0 < (n + m) * (p - m / (n + m)) * (p - 2 * m) := by
    have := mul_pos_of_neg_of_neg h1 h2
    nlinarith
  have : 0 ≤ m ^ 2 * s := by positivity
  linarith

lemma Kq_strictAntiOn {ρ a : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hρ : 0 < ρ)
    (hpos : ∀ s ∈ Icc 0 a, 0 < pq n m s) : StrictAntiOn (Kq n m ρ) (Icc 0 a) := by
  have hanti := pq_strictAntiOn hn hm hpos
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 a)
  · intro s hs; exact (hasDerivAt_Kq (ρ := ρ) hn hm hs.1).continuousAt.continuousWithinAt
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_Kq hn hm hs.1.le).deriv]
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr (Dq_pos hn hm.le hs.1.le)
  have hp := hpos s (Ioo_subset_Icc_self hs)
  have hlt : pq n m s < m / (n + m) := by
    rw [← pq_zero hn hm.le]
    exact hanti ⟨le_rfl, (hs.1.trans hs.2).le⟩ (Ioo_subset_Icc_self hs) hs.1
  have hh := h_pos hn hm hs.1.le hp.le hlt
  have : 0 < Real.exp (-s) * ((m - pq n m s) * Real.sqrt (Dq n m s) -
        m * (pq n m s + (n - 1) * Real.exp s)) / (ρ * m * Real.sqrt (Dq n m s)) := by positivity
  linarith

lemma uq_strictAntiOn {a : ℝ} (hn : 1 ≤ n) (hm : 0 < m)
    (hpos : ∀ s ∈ Icc 0 a, 0 < pq n m s) : StrictAntiOn (uq n m) (Icc 0 a) := by
  have hanti := pq_strictAntiOn hn hm hpos
  intro s hs t ht hst
  unfold uq
  have h1 : Real.exp (-t) < Real.exp (-s) := Real.exp_lt_exp.mpr (by linarith)
  have hps := hpos s hs
  have hpt := hpos t ht
  have h2 : pq n m t < pq n m s := hanti hs ht hst
  have h3 : (pq n m t / m) ^ 2 < (pq n m s / m) ^ 2 := by
    apply pow_lt_pow_left₀ (div_lt_div_of_pos_right h2 hm) (by positivity) (by norm_num)
  have : 0 < (pq n m t / m) ^ 2 := by positivity
  calc Real.exp (-t) * (pq n m t / m) ^ 2 < Real.exp (-s) * (pq n m t / m) ^ 2 :=
        mul_lt_mul_of_pos_right h1 this
    _ < Real.exp (-s) * (pq n m s / m) ^ 2 := mul_lt_mul_of_pos_left h3 (Real.exp_pos _)

lemma hasDerivAt_τq {ρ s : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s)
    (hg : (1 - pq n m s) * (1 - pq n m s / m) ≠ 0) :
    HasDerivAt (τq n m ρ)
      (ρ * ((1 + s) * Real.exp s * ((1 - pq n m s) * (1 - pq n m s / m)) -
        s * Real.exp s * ((pq n m s + (n - 1) * Real.exp s) * (m + 1 - 2 * pq n m s) /
          Real.sqrt (Dq n m s))) / ((1 - pq n m s) * (1 - pq n m s / m)) ^ 2) s := by
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr (Dq_pos hn hm.le hs)
  have hp := hasDerivAt_pq hn hm.le hs
  have hg' := (hp.const_sub 1).mul ((hp.div_const m).const_sub 1)
  have hnum := ((hasDerivAt_id s).const_mul ρ).mul (Real.hasDerivAt_exp s)
  have := hnum.div hg' hg
  unfold τq
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  field_simp
  ring

lemma τq_strictMonoOn {ρ a : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hρ : 0 < ρ)
    (hdom : ∀ s ∈ Icc 0 a, 0 < pq n m s ∧ pq n m s ≤ m / (n + m) ∧ Real.exp s ≤ 2)
    (hsmall : 2 * (m + 1) * a < (n / (n + m)) * (1 - 1 / (n + m))) :
    StrictMonoOn (τq n m ρ) (Icc 0 a) := by
  have hm0 : 0 < m := by linarith
  have hN : 0 < n + m := by linarith
  have hgpos : ∀ s ∈ Icc 0 a, 0 < 1 - pq n m s ∧ 0 < 1 - pq n m s / m := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := hdom s hs
    have h3 : m / (n + m) < 1 := by rw [div_lt_one hN]; linarith
    have h4 : pq n m s / m ≤ 1 / (n + m) := by
      rw [div_le_iff₀ hm0]; calc pq n m s ≤ m / (n + m) := h2
        _ = 1 / (n + m) * m := by ring
    have h5 : 1 / (n + m) < 1 := by rw [div_lt_one hN]; linarith
    constructor <;> linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 a)
  · intro s hs
    obtain ⟨h1, h2⟩ := hgpos s hs
    exact (hasDerivAt_τq (ρ := ρ) hn hm0 hs.1 (by positivity)).continuousAt.continuousWithinAt
  intro s hs
  rw [interior_Icc] at hs
  have hsI := Ioo_subset_Icc_self hs
  obtain ⟨hg1, hg2⟩ := hgpos s hsI
  rw [(hasDerivAt_τq hn hm0 hs.1.le (by positivity)).deriv]
  obtain ⟨hp0, hpm, he2⟩ := hdom s hsI
  have hR : n ≤ Real.sqrt (Dq n m s) := sqrtDq_ge hn hm0.le hs.1.le
  have hRp : 0 < Real.sqrt (Dq n m s) := lt_of_lt_of_le (by linarith) hR
  have hp1 : pq n m s ≤ 1 := pq_le_one hn hm0.le hs.1.le
  set p := pq n m s
  set g := (1 - p) * (1 - p / m)
  have hg0 : (n / (n + m)) * (1 - 1 / (n + m)) ≤ g := by
    have a1 : n / (n + m) ≤ 1 - p := by
      have : n / (n + m) = 1 - m / (n + m) := by field_simp; ring
      linarith
    have a2 : 1 - 1 / (n + m) ≤ 1 - p / m := by
      have : p / m ≤ 1 / (n + m) := by
        rw [div_le_iff₀ hm0]; calc p ≤ m / (n + m) := hpm
          _ = 1 / (n + m) * m := by ring
      linarith
    apply mul_le_mul a1 a2 _ (by linarith)
    have : 1 / (n + m) ≤ 1 := by rw [div_le_one hN]; linarith
    linarith
  -- bound on g'
  have hgd : (p + (n - 1) * Real.exp s) * (m + 1 - 2 * p) / Real.sqrt (Dq n m s) ≤ 2 * (m + 1) := by
    rw [div_le_iff₀ hRp]
    have b1 : p + (n - 1) * Real.exp s ≤ 2 * n := by nlinarith
    have b2 : m + 1 - 2 * p ≤ m + 1 := by linarith
    have b3 : 0 ≤ m + 1 - 2 * p := by linarith
    have b4 : 0 ≤ p + (n - 1) * Real.exp s := by
      have := Real.exp_pos s; nlinarith
    calc (p + (n - 1) * Real.exp s) * (m + 1 - 2 * p) ≤ (2 * n) * (m + 1) :=
          mul_le_mul b1 b2 b3 (by linarith)
      _ ≤ 2 * (m + 1) * Real.sqrt (Dq n m s) := by nlinarith
  apply div_pos _ (by positivity)
  apply mul_pos hρ
  have hes : 0 < Real.exp s := Real.exp_pos s
  have key : s * ((p + (n - 1) * Real.exp s) * (m + 1 - 2 * p) / Real.sqrt (Dq n m s)) <
      (1 + s) * g := by
    have : s * ((p + (n - 1) * Real.exp s) * (m + 1 - 2 * p) / Real.sqrt (Dq n m s)) ≤
        s * (2 * (m + 1)) := mul_le_mul_of_nonneg_left hgd hs.1.le
    have : s * (2 * (m + 1)) ≤ a * (2 * (m + 1)) :=
      mul_le_mul_of_nonneg_right hs.2.le (by linarith)
    have : (n / (n + m)) * (1 - 1 / (n + m)) ≤ (1 + s) * g := by
      have : 0 ≤ s * g := mul_nonneg hs.1.le (by positivity)
      nlinarith
    nlinarith
  have := mul_lt_mul_of_pos_left key hes
  nlinarith

end



lemma domain_exists {n m : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ a : ℝ, 0 < a ∧ 2 * (m + 1) * a < (n / (n + m)) * (1 - 1 / (n + m)) ∧
      ∀ s ∈ Icc 0 a, (n - 1) * Real.exp s < n ∧ m * s < n ∧ Real.exp s ≤ 2 := by
  have hN : 0 < n + m := by linarith
  set g₀ := (n / (n + m)) * (1 - 1 / (n + m)) with hg₀
  have hg₀p : 0 < g₀ := by
    have : 1 / (n + m) < 1 := by rw [div_lt_one hN]; linarith
    have : 0 < 1 - 1 / (n + m) := by linarith
    positivity
  set a := min (1 / 2) (min (1 / (4 * n)) (min (n / (2 * m)) (g₀ / (4 * (m + 1))))) with ha
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hap : 0 < a := by
    apply lt_min (by norm_num); apply lt_min (by positivity)
    apply lt_min (by positivity) (by positivity)
  have ha1 : a ≤ 1 / 2 := min_le_left _ _
  have ha2 : a ≤ 1 / (4 * n) := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ n / (2 * m) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : a ≤ g₀ / (4 * (m + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a, hap, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at ha4
    nlinarith
  intro s hs
  have hs1 : s ≤ 1 / 2 := hs.2.trans ha1
  have hexp : Real.exp s ≤ 1 / (1 - s) := Real.exp_bound_div_one_sub_of_interval hs.1 (by linarith)
  have h1s : 0 < 1 - s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hns : n * s ≤ 1 / 4 := by
      have := hs.2.trans ha2
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have : (n - 1) * Real.exp s ≤ (n - 1) * (1 / (1 - s)) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    have : (n - 1) * (1 / (1 - s)) < n := by
      rw [mul_one_div, div_lt_iff₀ h1s]; nlinarith
    linarith
  · have := hs.2.trans ha3
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  · calc Real.exp s ≤ 1 / (1 - s) := hexp
      _ ≤ 2 := by rw [div_le_iff₀ h1s]; linarith



section
variable {n m ρ : ℝ}

lemma param_identities {s : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (hρ : 0 < ρ)
    (hp1 : pq n m s < 1) (hpm : pq n m s < m) :
    let p := pq n m s
    let K := Kq n m ρ s
    n * ((1 - p) * K / n) + m * (p * K / m) = K ∧
    τq n m ρ s * (n * ((1 - p) * K / n)) = s ∧
    ρ * K = (1 - p / m) * Real.exp (-s) := by
  intro p K
  have hn0 : 0 < n := by linarith
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < 1 - p / m := by
    have : p / m < 1 := by rw [div_lt_one hm]; exact hpm
    linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · simp only [K, p, Kq, τq]
    have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    have hmp : 0 < m - pq n m s := by linarith
    rw [div_eq_iff (ne_of_gt (mul_pos h1 hmp))]
    linear_combination (s * (1 - pq n m s) * (m - pq n m s)) * he
  · simp only [K, p, Kq]; field_simp

end

theorem main51 (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (hN : 3 ≤ nw + nl)
    (V C lam : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam) :
    ∃ Tbar : ℝ, 0 < Tbar ∧ ∃ kl kw : ℝ → ℝ,
      (∀ T ∈ Set.Ico 0 Tbar,
        0 < kl T ∧ 0 < kw T ∧ IsTSNE nw nl V C lam T (kl T) (kw T) ∧
        ∀ a b : ℝ, 0 < a → 0 < b → IsTSNE nw nl V C lam T a b → a = kl T ∧ b = kw T) ∧
      StrictAntiOn (fun T => (nw : ℝ) * kw T + (nl : ℝ) * kl T) (Set.Ico 0 Tbar) ∧
      StrictMonoOn
        (fun T => V - ((nw + nl : ℕ) : ℝ) * mwLoserValue nw nl V C lam T (kl T) (kw T))
        (Set.Ico 0 Tbar) := by
  set n : ℝ := (nw : ℝ) with hn_def
  set m : ℝ := (nl : ℝ) with hm_def
  have hn : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hnw
  have hm : (1 : ℝ) ≤ m := by rw [hm_def]; exact_mod_cast hnl
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hNm : ((nw + nl : ℕ) : ℝ) = n + m := by rw [hn_def, hm_def]; push_cast; ring
  set ρ := C / V with hρ
  have hρp : 0 < ρ := div_pos hC hV
  obtain ⟨a, ha, hsmall, hdom⟩ := domain_exists hn hm
  have hpos : ∀ s ∈ Icc 0 a, 0 < pq n m s := fun s hs => pq_pos hn hm0 hs.1 (hdom s hs).1
  have hanti := pq_strictAntiOn hn hm0 hpos
  have hple : ∀ s ∈ Icc 0 a, pq n m s ≤ m / (n + m) := by
    intro s hs
    rw [← pq_zero hn hm0.le]
    exact hanti.antitoneOn ⟨le_rfl, ha.le⟩ hs hs.1
  have hplt1 : ∀ s ∈ Icc 0 a, pq n m s < 1 := fun s hs =>
    pq_lt_one hn hm0.le hs.1 (hdom s hs).2.1
  have hpltm : ∀ s ∈ Icc 0 a, pq n m s < m := fun s hs => lt_of_lt_of_le (hplt1 s hs) hm
  have hτmono := τq_strictMonoOn (ρ := ρ) hn hm hρp
    (fun s hs => ⟨hpos s hs, hple s hs, (hdom s hs).2.2⟩) hsmall
  have hKanti := Kq_strictAntiOn (ρ := ρ) hn hm0 hρp hpos
  have huanti := uq_strictAntiOn hn hm0 hpos
  have hg : ∀ s ∈ Icc 0 a, 0 < 1 - pq n m s ∧ 0 < 1 - pq n m s / m := by
    intro s hs
    have h1 := hplt1 s hs
    have : pq n m s / m < 1 := by rw [div_lt_one hm0]; exact hpltm s hs
    constructor <;> linarith
  have hτcont : ContinuousOn (τq n m ρ) (Icc 0 a) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hg s hs
    exact (hasDerivAt_τq (ρ := ρ) hn hm0 hs.1 (by positivity)).continuousAt.continuousWithinAt
  have hτ0 : τq n m ρ 0 = 0 := by simp [τq]
  have hτa : 0 < τq n m ρ a := by
    rw [← hτ0]; exact hτmono ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha
  set Tbar := min (τq n m ρ a) (ρ * a) / lam with hTbar
  have hTbarp : 0 < Tbar := div_pos (lt_min hτa (by positivity)) hlam
  have hlamT : ∀ T ∈ Ico 0 Tbar, 0 ≤ lam * T ∧ lam * T < τq n m ρ a ∧ lam * T < ρ * a := by
    intro T hT
    have h1 : lam * T < min (τq n m ρ a) (ρ * a) := by
      have := hT.2; rw [hTbar, lt_div_iff₀ hlam] at this; linarith
    exact ⟨mul_nonneg hlam.le hT.1, lt_of_lt_of_le h1 (min_le_left _ _),
      lt_of_lt_of_le h1 (min_le_right _ _)⟩
  have hex : ∀ T ∈ Ico 0 Tbar, ∃ s ∈ Icc 0 a, τq n m ρ s = lam * T := by
    intro T hT
    obtain ⟨h0, h1, -⟩ := hlamT T hT
    have := intermediate_value_Icc ha.le hτcont (show lam * T ∈ Icc (τq n m ρ 0) (τq n m ρ a)
      from ⟨by rw [hτ0]; exact h0, h1.le⟩)
    obtain ⟨s, hs, hs'⟩ := this
    exact ⟨s, hs, hs'⟩
  classical
  let σ : ℝ → ℝ := fun T =>
    if h : (∃ s ∈ Icc 0 a, τq n m ρ s = lam * T) then h.choose else 0
  have hσ : ∀ T ∈ Ico 0 Tbar, σ T ∈ Icc 0 a ∧ τq n m ρ (σ T) = lam * T := by
    intro T hT
    have h := hex T hT
    simp only [σ, dif_pos h]
    exact h.choose_spec
  have hσmono : StrictMonoOn σ (Ico 0 Tbar) := by
    intro T₁ h₁ T₂ h₂ h12
    obtain ⟨hs1, ht1⟩ := hσ T₁ h₁
    obtain ⟨hs2, ht2⟩ := hσ T₂ h₂
    by_contra hcon
    push Not at hcon
    have := hτmono.monotoneOn hs2 hs1 hcon
    rw [ht1, ht2] at this
    have := mul_lt_mul_of_pos_left h12 hlam
    linarith
  let klf : ℝ → ℝ := fun T => pq n m (σ T) * Kq n m ρ (σ T) / m
  let kwf : ℝ → ℝ := fun T => (1 - pq n m (σ T)) * Kq n m ρ (σ T) / n
  have hKpos : ∀ s ∈ Icc 0 a, 0 < Kq n m ρ s := by
    intro s hs
    obtain ⟨-, h2⟩ := hg s hs
    unfold Kq; positivity
  -- the FOC at the parametrized point
  have hfoc : ∀ T ∈ Ico 0 Tbar, IsTypeSymFOC (nw + nl) V C lam T n (klf T) (kwf T) := by
    intro T hT
    obtain ⟨hs, hτs⟩ := hσ T hT
    obtain ⟨e1, e2, e3⟩ := param_identities (ρ := ρ) (s := σ T) hn hm0 hρp (hplt1 _ hs)
      (hpltm _ hs)
    obtain ⟨hg1, hg2⟩ := hg _ hs
    have hK := hKpos _ hs
    have hp := hpos _ hs
    rw [typeSymFOC_iff hNm hn hm0 hV (by positivity) (by positivity)]
    simp only [klf, kwf]
    rw [e1]
    have hs' : lam * T * n * ((1 - pq n m (σ T)) * Kq n m ρ (σ T) / n) = σ T := by
      calc lam * T * n * ((1 - pq n m (σ T)) * Kq n m ρ (σ T) / n)
          = τq n m ρ (σ T) * (n * ((1 - pq n m (σ T)) * Kq n m ρ (σ T) / n)) := by
            rw [hτs]; ring
        _ = σ T := e2
    rw [hs']
    have hp' : m * (pq n m (σ T) * Kq n m ρ (σ T) / m) / Kq n m ρ (σ T) = pq n m (σ T) := by
      field_simp
    rw [hp']
    refine ⟨?_, pq_quad hn hm0.le hs.1⟩
    rw [← hρ, e3]
  refine ⟨Tbar, hTbarp, klf, kwf, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨hs, hτs⟩ := hσ T hT
    obtain ⟨hg1, hg2⟩ := hg _ hs
    have hK := hKpos _ hs
    have hp := hpos _ hs
    have hklp : 0 < klf T := by simp only [klf]; positivity
    have hkwp : 0 < kwf T := by simp only [kwf]; positivity
    obtain ⟨h0, -, hρa⟩ := hlamT T hT
    refine ⟨hklp, hkwp, ?_, ?_⟩
    · exact (tsne_iff_typeSymFOC nw nl hnw hnl V C lam T _ _ hV hC h0 hklp hkwp).mpr (hfoc T hT)
    intro x y hx hy hxy
    have hF := (tsne_iff_typeSymFOC nw nl hnw hnl V C lam T x y hV hC h0 hx hy).mp hxy
    rw [typeSymFOC_iff hNm hn hm0 hV hx hy] at hF
    obtain ⟨hA, hB⟩ := hF
    set K' := n * y + m * x with hK'
    have hK'p : 0 < K' := by positivity
    set p' := m * x / K' with hp'
    set s' := lam * T * n * y with hs'
    have hp'0 : 0 < p' := by positivity
    have hp'1 : p' < 1 := by
      rw [hp', div_lt_one hK'p, hK']; nlinarith
    have hp'm : p' / m < 1 := by
      rw [div_lt_one hm0]; linarith
    have hs'0 : 0 ≤ s' := by rw [hs']; have := mul_nonneg h0 hn0.le; positivity
    -- s' ≤ lam T / ρ < a
    have hW : ρ * (n * y) = (1 - p') * (1 - p' / m) * Real.exp (-s') := by
      have : n * y = (1 - p') * K' := by rw [hp', hK']; field_simp; ring
      have hρK : ρ * K' = (1 - p' / m) * Real.exp (-s') := by rw [hρ]; exact hA
      calc ρ * (n * y) = (1 - p') * (ρ * K') := by rw [this]; ring
        _ = _ := by rw [hρK]; ring
    have hWle : ρ * (n * y) ≤ 1 := by
      rw [hW]
      have h1 : (1 - p') * (1 - p' / m) ≤ 1 := by
        have : 0 ≤ p' / m := by positivity
        exact mul_le_one₀ (by linarith) (by linarith) (by linarith)
      have h2 : Real.exp (-s') ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      have h3 : 0 ≤ (1 - p') * (1 - p' / m) := by
        apply mul_nonneg <;> linarith
      calc (1 - p') * (1 - p' / m) * Real.exp (-s') ≤ 1 * 1 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
        _ = 1 := by ring
    have hs'a : s' < a := by
      have : s' * ρ ≤ lam * T := by
        rw [hs']
        have : lam * T * n * y * ρ = lam * T * (ρ * (n * y)) := by ring
        rw [this]
        calc lam * T * (ρ * (n * y)) ≤ lam * T * 1 := mul_le_mul_of_nonneg_left hWle h0
          _ = lam * T := by ring
      by_contra hcon
      push Not at hcon
      have : ρ * a ≤ s' * ρ := by rw [mul_comm s']; exact mul_le_mul_of_nonneg_left hcon hρp.le
      linarith
    have hs'I : s' ∈ Icc 0 a := ⟨hs'0, hs'a.le⟩
    -- p' is the root pq
    have hpeq : p' = pq n m s' :=
      root_unique hn hm0 hs'0 hp'0 hp'1 (hpos _ hs'I) (hplt1 _ hs'I) hB (pq_quad hn hm0.le hs'0)
    -- K' = Kq s'
    have hKeq : K' = Kq n m ρ s' := by
      unfold Kq; rw [← hpeq]
      have : C / V * K' = ρ * K' := by rw [hρ]
      rw [this] at hA
      rw [eq_div_iff hρp.ne']; linarith
    -- τq s' = lam T
    have hτeq : τq n m ρ s' = lam * T := by
      obtain ⟨-, e2, -⟩ := param_identities (ρ := ρ) (s := s') hn hm0 hρp (hplt1 _ hs'I)
        (hpltm _ hs'I)
      have hy' : n * ((1 - pq n m s') * Kq n m ρ s' / n) = n * y := by
        rw [← hpeq, ← hKeq, hp', hK']; field_simp; ring
      rw [hy'] at e2
      have hny : 0 < n * y := by positivity
      have : (τq n m ρ s' - lam * T) * (n * y) = 0 := by
        have : lam * T * (n * y) = s' := by rw [hs']; ring
        linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have hσeq : s' = σ T := hτmono.injOn hs'I hs (by rw [hτeq, hτs])
    constructor
    · simp only [klf]; rw [← hσeq, ← hpeq, ← hKeq, hp']; field_simp
    · simp only [kwf]; rw [← hσeq, ← hpeq, ← hKeq, hp', hK']; field_simp; ring
  · -- total effort
    have heq : ∀ T ∈ Ico 0 Tbar, n * kwf T + m * klf T = Kq n m ρ (σ T) := by
      intro T hT
      obtain ⟨hs, -⟩ := hσ T hT
      exact (param_identities (ρ := ρ) (s := σ T) hn hm0 hρp (hplt1 _ hs) (hpltm _ hs)).1
    intro T₁ h₁ T₂ h₂ h12
    show n * kwf T₂ + m * klf T₂ < n * kwf T₁ + m * klf T₁
    rw [heq T₁ h₁, heq T₂ h₂]
    exact hKanti (hσ T₁ h₁).1 (hσ T₂ h₂).1 (hσmono h₁ h₂ h12)
  · -- revenue
    have heq : ∀ T ∈ Ico 0 Tbar,
        mwLoserValue nw nl V C lam T (klf T) (kwf T) = V * uq n m (σ T) := by
      intro T hT
      obtain ⟨hs, hτs⟩ := hσ T hT
      obtain ⟨e1, e2, e3⟩ := param_identities (ρ := ρ) (s := σ T) hn hm0 hρp (hplt1 _ hs)
        (hpltm _ hs)
      obtain ⟨hg1, hg2⟩ := hg _ hs
      have hK := hKpos _ hs
      unfold mwLoserValue
      rw [← hn_def, ← hm_def, e1]
      have hs' : lam * T * (n * kwf T) = σ T := by
        calc lam * T * (n * kwf T)
            = τq n m ρ (σ T) * (n * ((1 - pq n m (σ T)) * Kq n m ρ (σ T) / n)) := by
              rw [hτs]
          _ = σ T := e2
      rw [hs']
      have hC' : C = V * ρ := by rw [hρ]; field_simp
      rw [hC']
      unfold uq
      simp only [klf]
      have : ρ * Kq n m ρ (σ T) = (1 - pq n m (σ T) / m) * Real.exp (-σ T) := e3
      field_simp
      rw [mul_comm (Kq n m ρ (σ T)) ρ, this]
      field_simp; ring
    intro T₁ h₁ T₂ h₂ h12
    show V - ((nw + nl : ℕ) : ℝ) * mwLoserValue nw nl V C lam T₁ (klf T₁) (kwf T₁) <
      V - ((nw + nl : ℕ) : ℝ) * mwLoserValue nw nl V C lam T₂ (klf T₂) (kwf T₂)
    rw [heq T₁ h₁, heq T₂ h₂, hNm]
    have := huanti (hσ T₁ h₁).1 (hσ T₂ h₂).1 (hσmono h₁ h₂ h12)
    have hNp : 0 < n + m := by linarith
    have := mul_lt_mul_of_pos_left this hV
    nlinarith



/-- First derivative of `pq` in `s`. -/
noncomputable def P1 (n m s : ℝ) : ℝ :=
  -m * (pq n m s + (n - 1) * Real.exp s) / Real.sqrt (Dq n m s)
/-- Second derivative of `pq` in `s`. -/
noncomputable def P2 (n m s : ℝ) : ℝ :=
  (2 * (n + m) * P1 n m s ^ 2 - 2 * m * P1 n m s - m * ((n - 1) * Real.exp s)) /
    Real.sqrt (Dq n m s)
/-- `g(s) = (1 - p)(1 - p/m)`, so that `τq = ρ s e^s / g`. -/
noncomputable def gq (n m s : ℝ) : ℝ := (1 - pq n m s) * (1 - pq n m s / m)

section
variable {n m s : ℝ}

lemma hasDerivAt_sqrtDq (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    HasDerivAt (fun s => Real.sqrt (Dq n m s))
      ((2 * bq n m s * m + 4 * (n + m) * m * ((n - 1) * Real.exp s)) /
        (2 * Real.sqrt (Dq n m s))) s := by
  have hD := Dq_pos hn hm hs
  have hb : HasDerivAt (bq n m) m s := by
    have := ((hasDerivAt_id s).const_mul m).const_add (2 * m + n)
    unfold bq; exact this.congr_deriv (by simp)
  have hDd : HasDerivAt (Dq n m)
      (2 * bq n m s * m + 4 * (n + m) * m * ((n - 1) * Real.exp s)) s := by
    have := (hb.pow 2).sub (((Real.hasDerivAt_exp s).const_mul (n - 1)).const_sub n
      |>.const_mul (4 * (n + m) * m))
    unfold Dq
    exact this.congr_deriv (by simp)
  exact hDd.sqrt hD.ne'

lemma hasDerivAt_pq' (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    HasDerivAt (pq n m) (P1 n m s) s := by
  unfold P1; exact hasDerivAt_pq hn hm hs

lemma hasDerivAt_P1 (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    HasDerivAt (P1 n m) (P2 n m s) s := by
  have hD := Dq_pos hn hm hs
  have hR : 0 < Real.sqrt (Dq n m s) := Real.sqrt_pos.mpr hD
  have hp := hasDerivAt_pq hn hm hs
  have hsq := hasDerivAt_sqrtDq hn hm hs
  have hnum := ((hp.add ((Real.hasDerivAt_exp s).const_mul (n - 1))).const_mul (-m))
  have := hnum.div hsq hR.ne'
  have hfun : P1 n m = fun s => -m * (pq n m s + (n - 1) * Real.exp s) / Real.sqrt (Dq n m s) := by
    funext t; rfl
  rw [hfun]
  refine this.congr_deriv ?_
  simp only [Pi.add_apply]
  unfold P2 P1
  have hN : 0 < n + m := by linarith
  have hRe := sqrtDq_eq (s := s) hn hm
  have hR' : Real.sqrt (Dq n m s) ≠ 0 := hR.ne'
  field_simp
  rw [hRe]
  ring

lemma hasDerivAt_gq (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) :
    HasDerivAt (gq n m) (-(P1 n m s) * (m + 1 - 2 * pq n m s) / m) s := by
  have hp := hasDerivAt_pq' hn hm.le hs
  have := (hp.const_sub 1).mul ((hp.div_const m).const_sub 1)
  unfold gq
  refine this.congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_gq' (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) :
    HasDerivAt (fun s => -(P1 n m s) * (m + 1 - 2 * pq n m s) / m)
      (-(P2 n m s * (m + 1 - 2 * pq n m s) - 2 * P1 n m s ^ 2) / m) s := by
  have hp := hasDerivAt_pq' hn hm.le hs
  have h1 := hasDerivAt_P1 hn hm.le hs
  have := ((h1.neg).mul ((hp.const_mul 2).const_sub (m + 1))).div_const m
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- Concavity of `g` on `[0,S]`. -/
lemma gq_concaveOn {S : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hNS : S ≤ n + m - 1)
    (hp : ∀ s ∈ Icc 0 S, (n - 1) * Real.exp s * (n + m * s) ≤ 2 * m * pq n m s) :
    ConcaveOn ℝ (Icc 0 S) (gq n m) := by
  have hm0 : 0 < m := by linarith
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 S)
    (f' := fun s => -(P1 n m s) * (m + 1 - 2 * pq n m s) / m)
    (f'' := fun s => -(P2 n m s * (m + 1 - 2 * pq n m s) - 2 * P1 n m s ^ 2) / m)
  · intro x hx; exact (hasDerivAt_gq hn hm0 hx.1).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact (hasDerivAt_gq hn hm0 hx.1.le).hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact (hasDerivAt_gq' hn hm0 hx.1.le).hasDerivWithinAt
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 ≤ x := hx.1.le
  have hD := Dq_pos hn hm0.le hx0
  have hR : 0 < Real.sqrt (Dq n m x) := Real.sqrt_pos.mpr hD
  have hP2' : P2 n m x * Real.sqrt (Dq n m x) = 2 * (n + m) * P1 n m x ^ 2 - 2 * m * P1 n m x -
      m * ((n - 1) * Real.exp x) := by
    unfold P2; field_simp
  have hP1' : P1 n m x * Real.sqrt (Dq n m x) = -m * (pq n m x + (n - 1) * Real.exp x) := by
    unfold P1; field_simp
  have hRe := sqrtDq_eq (s := x) hn hm0.le
  have hp1 : pq n m x ≤ 1 := pq_le_one hn hm0.le hx0
  have hpx := hp x (Ioo_subset_Icc_self hx)
  set R := Real.sqrt (Dq n m x)
  set p := pq n m x
  set A := (n - 1) * Real.exp x with hA
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (Real.exp_pos x).le
  have hP2 : P2 n m x * R = 2 * (n + m) * P1 n m x ^ 2 - 2 * m * P1 n m x - m * A := hP2'
  have hP1 : P1 n m x * R = -m * (p + A) := hP1'
  -- key: -2 P1 - A ≥ 0
  have hb : R ≤ bq n m x := by
    have : 0 ≤ 2 * (n + m) * p := by
      have h1 : 0 ≤ A * (n + m * x) := mul_nonneg hA0 (by positivity)
      have h2 : 0 ≤ p := by nlinarith
      positivity
    linarith
  have hk : 0 ≤ (-2 * P1 n m x - A) * R := by
    have : (-2 * P1 n m x - A) * R = 2 * m * (p + A) - A * R := by linear_combination -2 * hP1
    rw [this]
    have : A * R ≤ A * bq n m x := mul_le_mul_of_nonneg_left hb hA0
    unfold bq at this
    nlinarith
  have hk' : 0 ≤ -2 * P1 n m x - A := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hR; linarith
  have hmain : 0 ≤ (P2 n m x * (m + 1 - 2 * p) - 2 * P1 n m x ^ 2) * R := by
    have e : (P2 n m x * (m + 1 - 2 * p) - 2 * P1 n m x ^ 2) * R =
        2 * P1 n m x ^ 2 * (m * (n + m - 1 - x)) + m * (-2 * P1 n m x - A) * (m + 1 - 2 * p) := by
      have : (P2 n m x * (m + 1 - 2 * p) - 2 * P1 n m x ^ 2) * R =
          (P2 n m x * R) * (m + 1 - 2 * p) - 2 * P1 n m x ^ 2 * R := by ring
      rw [this, hP2, hRe]; unfold bq; ring
    rw [e]
    have h1 : 0 ≤ 2 * P1 n m x ^ 2 * (m * (n + m - 1 - x)) := by
      have : 0 ≤ n + m - 1 - x := by linarith [hx.2]
      positivity
    have h2 : 0 ≤ m * (-2 * P1 n m x - A) * (m + 1 - 2 * p) := by
      apply mul_nonneg (mul_nonneg hm0.le hk') (by linarith)
    linarith
  have : 0 ≤ P2 n m x * (m + 1 - 2 * p) - 2 * P1 n m x ^ 2 := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hR; linarith
  show -(P2 n m x * (m + 1 - 2 * p) - 2 * P1 n m x ^ 2) / m ≤ 0
  apply div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le

lemma τq_eq_div {ρ : ℝ} : τq n m ρ s = ρ * s * Real.exp s / gq n m s := rfl

/-- If `g` is concave and positive on `[0,S]`, then `τq = ρ s e^s / g` is strictly increasing. -/
lemma τq_strictMonoOn_of_concave {ρ S : ℝ} (hρ : 0 < ρ)
    (hconc : ConcaveOn ℝ (Icc 0 S) (gq n m)) (hgpos : ∀ s ∈ Icc 0 S, 0 < gq n m s) :
    StrictMonoOn (τq n m ρ) (Icc 0 S) := by
  intro s hs t ht hst
  have ht0 : 0 < t := lt_of_le_of_lt hs.1 hst
  have hgs := hgpos s hs
  have hgt := hgpos t ht
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.1.trans hs.2⟩
  -- chord inequality: s g(t) ≤ t g(s)
  have hchord : s * gq n m t ≤ t * gq n m s := by
    have ha : 0 ≤ 1 - s / t := by rw [sub_nonneg, div_le_one ht0]; exact hst.le
    have hb : 0 ≤ s / t := div_nonneg hs.1 ht0.le
    have := hconc.2 h0 ht ha hb (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    have hst' : s / t * t = s := by field_simp
    rw [hst'] at this
    have hg0 : 0 ≤ gq n m 0 := (hgpos 0 h0).le
    have : s / t * gq n m t ≤ gq n m s := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ ht0] at this
    linarith
  rw [τq_eq_div, τq_eq_div, div_lt_div_iff₀ hgs hgt]
  have he : Real.exp s < Real.exp t := Real.exp_lt_exp.mpr hst
  have hsg : 0 ≤ s * gq n m t := mul_nonneg hs.1 hgt.le
  calc ρ * s * Real.exp s * gq n m t = ρ * Real.exp s * (s * gq n m t) := by ring
    _ ≤ ρ * Real.exp s * (t * gq n m s) :=
        mul_le_mul_of_nonneg_left hchord (by positivity)
    _ < ρ * Real.exp t * (t * gq n m s) := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        exact mul_lt_mul_of_pos_left he hρ
    _ = ρ * t * Real.exp t * gq n m s := by ring

end



section
variable {n m s : ℝ}

lemma pq_lt_one' (hn : 1 ≤ n) (hm : 0 < m) (hs : 0 ≤ s) : pq n m s < 1 := by
  have hN : 0 < n + m := by linarith
  rcases hs.lt_or_eq with hs' | hs'
  · have hle := pq_le_one hn hm.le hs
    rcases hle.lt_or_eq with h | h
    · exact h
    exfalso
    have hq := pq_quad hn hm.le hs
    rw [h] at hq
    unfold bq at hq
    have he : 1 + s < Real.exp s := by
      have := Real.add_one_lt_exp (x := s) hs'.ne'; linarith
    have : (n - 1) * (Real.exp s - 1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · subst hs'
    rw [pq_zero hn hm.le, div_lt_one hN]; linarith

/-- Lower bound for the root `pq` by a point where the quadratic is positive. -/
lemma lt_pq_of_quad_pos (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) {c : ℝ}
    (hcv : 2 * (n + m) * c < bq n m s)
    (hQc : 0 < (n + m) * c ^ 2 - bq n m s * c + m * n - m * (n - 1) * Real.exp s) :
    c < pq n m s := by
  by_contra h
  push Not at h
  have hq := pq_quad hn hm hs
  have hN : 0 < n + m := by linarith
  have e : ((n + m) * pq n m s ^ 2 - bq n m s * pq n m s + m * n - m * (n - 1) * Real.exp s) -
      ((n + m) * c ^ 2 - bq n m s * c + m * n - m * (n - 1) * Real.exp s) =
      (pq n m s - c) * ((n + m) * (pq n m s + c) - bq n m s) := by ring
  have h1 : (n + m) * (pq n m s + c) - bq n m s < 0 := by nlinarith
  have h2 : 0 ≤ (pq n m s - c) * ((n + m) * (pq n m s + c) - bq n m s) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) h1.le
  linarith

lemma q_identity (hn : 1 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    (1 - pq n m s) * ((n + m) * (1 - pq n m s) + m * s - n) =
      m * (s + (n - 1) * (Real.exp s - 1)) := by
  have hq := pq_quad hn hm hs
  unfold bq at hq
  linear_combination hq

/-- A root of `τq = τ` is bounded below. -/
lemma root_lower {ρ τ S : ℝ} (hn : 1 ≤ n) (hm : 2 ≤ m) (hnm : n ≤ m) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hs : 0 < s) (hsS : s ≤ S) (hroot : τq n m ρ s = τ) :
    1 ≤ (2 * ρ * Real.exp S / τ) * (2 * (2 * ρ * Real.exp S / τ) + 1) * s := by
  have hm0 : 0 < m := by linarith
  have hp1 := pq_lt_one' hn hm0 hs.le
  have hple := pq_le_one hn hm0.le hs.le
  set p := pq n m s with hp
  set q := 1 - p with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hx : p / m ≤ 1 / 2 := by
    rw [div_le_iff₀ hm0]; linarith
  have hx' : 1 / 2 ≤ 1 - p / m := by linarith
  -- τ q (1-x) = ρ s e^s
  have hτeq : τ * (q * (1 - p / m)) = ρ * s * Real.exp s := by
    have hg : 0 < q * (1 - p / m) := by positivity
    have : τq n m ρ s = ρ * s * Real.exp s / (q * (1 - p / m)) := rfl
    rw [hroot] at this
    rw [this]; field_simp
    have : m - p ≠ 0 := by linarith
    field_simp
  set K0 := 2 * ρ * Real.exp S / τ with hK0
  have hK0p : 0 < K0 := by positivity
  have hqle : q ≤ K0 * s := by
    have h1 : τ * q * (1 / 2) ≤ ρ * s * Real.exp s := by
      rw [← hτeq]
      have := mul_le_mul_of_nonneg_left hx' (mul_nonneg hτ.le hq0.le)
      linarith
    have h2 : Real.exp s ≤ Real.exp S := Real.exp_le_exp.mpr hsS
    have h3 : τ * q ≤ 2 * ρ * s * Real.exp S := by
      have : ρ * s * Real.exp s ≤ ρ * s * Real.exp S :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    rw [hK0, div_mul_eq_mul_div, le_div_iff₀ hτ]
    linarith
  have hid := q_identity hn hm0.le hs.le
  rw [← hp, ← hq] at hid
  have hσ : m * s ≤ m * (s + (n - 1) * (Real.exp s - 1)) := by
    have : 0 ≤ (n - 1) * (Real.exp s - 1) :=
      mul_nonneg (by linarith) (by linarith [Real.one_le_exp hs.le])
    nlinarith
  -- q (N q + m s) ≥ m s
  have h4 : m * s ≤ q * ((n + m) * q + m * s) := by nlinarith
  have h5 : q * ((n + m) * q + m * s) ≤ K0 * s * ((n + m) * (K0 * s) + m * s) := by
    apply mul_le_mul hqle _ (by positivity) (by positivity)
    nlinarith
  have h6 : m ≤ K0 * ((n + m) * K0 * s + m * s) := by
    have : m * s ≤ s * (K0 * ((n + m) * K0 * s + m * s)) := by nlinarith
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc hs
    linarith
  have h7 : K0 * ((n + m) * K0 * s + m * s) ≤ m * (K0 * (2 * K0 + 1) * s) := by
    have : (n + m) * K0 * s ≤ 2 * m * K0 * s := by
      have : 0 ≤ K0 * s := by positivity
      nlinarith
    nlinarith
  have : m * 1 ≤ m * (K0 * (2 * K0 + 1) * s) := by linarith
  exact le_of_mul_le_mul_left this hm0

end

section
variable {N ν₁ ν₂ s : ℝ}

/-- Comparison in the winner count at fixed `s`. -/
lemma pq_nu_lt (h1 : 1 ≤ ν₁) (h12 : ν₁ < ν₂) (hm2 : 0 < N - ν₂) (hs : 0 ≤ s)
    (hp1 : 0 ≤ pq ν₁ (N - ν₁) s)
    (hF : Real.exp s < N * (Real.exp s - 1 + pq ν₁ (N - ν₁) s / (N - ν₁))) :
    pq ν₂ (N - ν₂) s < (N - ν₂) / (N - ν₁) * pq ν₁ (N - ν₁) s := by
  have hm1 : 0 < N - ν₁ := by linarith
  have h2 : 1 ≤ ν₂ := by linarith
  set p₁ := pq ν₁ (N - ν₁) s with hp₁
  set y := (N - ν₂) / (N - ν₁) * p₁ with hy
  have hq1 := pq_quad h1 hm1.le hs
  rw [← hp₁] at hq1
  have hq2 := pq_quad h2 hm2.le hs
  set p₂ := pq ν₂ (N - ν₂) s with hp₂
  set E := Real.exp s
  -- Q₂(y) < 0
  have hQy : (ν₂ + (N - ν₂)) * y ^ 2 - bq ν₂ (N - ν₂) s * y + (N - ν₂) * ν₂ -
      (N - ν₂) * (ν₂ - 1) * E < 0 := by
    have key : (N - ν₁) * (N - ν₁) * ((ν₂ + (N - ν₂)) * y ^ 2 - bq ν₂ (N - ν₂) s * y +
        (N - ν₂) * ν₂ - (N - ν₂) * (ν₂ - 1) * E) =
        (N - ν₁) * (N - ν₂) * (ν₂ - ν₁) * (N * (1 - p₁ / (N - ν₁) - E) + E) +
        (N - ν₂) ^ 2 * ((ν₁ + (N - ν₁)) * p₁ ^ 2 - bq ν₁ (N - ν₁) s * p₁ +
          (N - ν₁) * ν₁ - (N - ν₁) * (ν₁ - 1) * E) := by
      rw [hy]; unfold bq; field_simp; ring
    rw [hq1, mul_zero, add_zero] at key
    have hneg : N * (1 - p₁ / (N - ν₁) - E) + E < 0 := by linarith
    have : (N - ν₁) * (N - ν₂) * (ν₂ - ν₁) * (N * (1 - p₁ / (N - ν₁) - E) + E) < 0 := by
      apply mul_neg_of_pos_of_neg _ hneg
      apply mul_pos (mul_pos hm1 hm2) (by linarith)
    rw [← key] at this
    by_contra hc; push Not at hc
    have := mul_nonneg (mul_nonneg hm1.le hm1.le) hc
    linarith
  by_contra hc
  push Not at hc
  have hRe := sqrtDq_eq (s := s) h2 hm2.le
  rw [← hp₂] at hRe
  have hR0 : 0 ≤ bq ν₂ (N - ν₂) s - 2 * (ν₂ + (N - ν₂)) * p₂ := by
    rw [← hRe]; exact Real.sqrt_nonneg _
  have e : ((ν₂ + (N - ν₂)) * y ^ 2 - bq ν₂ (N - ν₂) s * y + (N - ν₂) * ν₂ -
      (N - ν₂) * (ν₂ - 1) * E) -
      ((ν₂ + (N - ν₂)) * p₂ ^ 2 - bq ν₂ (N - ν₂) s * p₂ + (N - ν₂) * ν₂ -
      (N - ν₂) * (ν₂ - 1) * E) = (y - p₂) * ((ν₂ + (N - ν₂)) * (y + p₂) - bq ν₂ (N - ν₂) s) := by
    ring
  have hf : (ν₂ + (N - ν₂)) * (y + p₂) - bq ν₂ (N - ν₂) s ≤ 0 := by
    have : (ν₂ + (N - ν₂)) * y ≤ (ν₂ + (N - ν₂)) * p₂ :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    linarith
  have : 0 ≤ (y - p₂) * ((ν₂ + (N - ν₂)) * (y + p₂) - bq ν₂ (N - ν₂) s) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hf
  linarith

lemma pq_nu_lt' (h1 : 1 ≤ ν₁) (h12 : ν₁ < ν₂) (hm2 : 0 < N - ν₂) (hs : 0 ≤ s)
    (hp1 : 0 < pq ν₁ (N - ν₁) s)
    (hF : Real.exp s < N * (Real.exp s - 1 + pq ν₁ (N - ν₁) s / (N - ν₁))) :
    pq ν₂ (N - ν₂) s < pq ν₁ (N - ν₁) s ∧
      pq ν₂ (N - ν₂) s / (N - ν₂) < pq ν₁ (N - ν₁) s / (N - ν₁) := by
  have hm1 : 0 < N - ν₁ := by linarith
  have h := pq_nu_lt h1 h12 hm2 hs hp1.le hF
  constructor
  · have : (N - ν₂) / (N - ν₁) * pq ν₁ (N - ν₁) s < pq ν₁ (N - ν₁) s := by
      have : (N - ν₂) / (N - ν₁) < 1 := by rw [div_lt_one hm1]; linarith
      nlinarith
    linarith
  · rw [div_lt_div_iff₀ hm2 hm1]
    have := mul_lt_mul_of_pos_right h hm1
    have e : (N - ν₂) / (N - ν₁) * pq ν₁ (N - ν₁) s * (N - ν₁) = pq ν₁ (N - ν₁) s * (N - ν₂) := by
      field_simp
    linarith

end



/-- Facts at a fixed real winner count `ν ∈ [1, 1+η)`, with `m = N - ν`. -/
lemma nu_facts {N S η ρ τ ν : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) (hSdef : S = τ / ρ) (hη0 : 0 < η)
    (hηS : η * Real.exp S * ((1 + S) * (2 + S)) ≤ 1 / 8) (hN6 : 6 ≤ N) (hNS : S ≤ N - 1)
    (hν1 : 1 ≤ ν) (hν2 : ν < 1 + η) :
    2 ≤ N - ν ∧ ν ≤ N - ν ∧ ν < 2 ∧
    (∀ s ∈ Icc 0 S, 0 < pq ν (N - ν) s ∧ pq ν (N - ν) s < 1 ∧ 0 < gq ν (N - ν) s) ∧
    StrictMonoOn (τq ν (N - ν) ρ) (Icc 0 S) ∧ ContinuousOn (τq ν (N - ν) ρ) (Icc 0 S) ∧
    τ < τq ν (N - ν) ρ S := by
  have hS0 : 0 < S := by rw [hSdef]; positivity
  have he : 1 ≤ Real.exp S := Real.one_le_exp hS0.le
  have hprod : 2 ≤ (1 + S) * (2 + S) := by nlinarith
  have hηe : η * Real.exp S ≤ 1 / 16 := by
    have : η * Real.exp S * 2 ≤ η * Real.exp S * ((1 + S) * (2 + S)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    linarith
  have hη16 : η ≤ 1 / 16 := by nlinarith
  have hν2' : ν < 2 := by linarith
  set m := N - ν with hm_def
  have hm2 : 2 ≤ m := by rw [hm_def]; linarith
  have hνm : ν ≤ m := by rw [hm_def]; linarith
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hA : ∀ s ∈ Icc 0 S, (ν - 1) * Real.exp s ≤ η * Real.exp S := by
    intro s hs
    apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr hs.2) (Real.exp_pos _).le hη0.le
  have hpos : ∀ s ∈ Icc 0 S, 0 < pq ν m s := by
    intro s hs
    apply pq_pos hν1 hm0 hs.1
    have := hA s hs; linarith
  -- lower bound c < pq
  set c := 1 / (2 * (2 + S)) with hc
  have hc0 : 0 < c := by positivity
  have hcS : (3 + S) * c ≤ 3 / 4 := by
    rw [hc, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hclt : ∀ s ∈ Icc 0 S, c < pq ν m s := by
    intro s hs
    apply lt_pq_of_quad_pos hν1 hm0.le hs.1
    · have h1 : 2 * (ν + m) * c ≤ m := by
        rw [hc]; rw [show 2 * (ν + m) * (1 / (2 * (2 + S))) = (ν + m) / (2 + S) by
          field_simp]
        rw [div_le_iff₀ (by positivity)]; nlinarith
      unfold bq; nlinarith [mul_nonneg hm0.le hs.1]
    · have hb : bq ν m s * c ≤ m * (3 / 4) := by
        unfold bq
        have : 2 * m + ν + m * s ≤ m * (3 + S) := by nlinarith [hs.2]
        calc (2 * m + ν + m * s) * c ≤ m * (3 + S) * c :=
              mul_le_mul_of_nonneg_right this hc0.le
          _ = m * ((3 + S) * c) := by ring
          _ ≤ m * (3 / 4) := mul_le_mul_of_nonneg_left hcS hm0.le
      have hq : m * (15 / 16) ≤ m * ν - m * (ν - 1) * Real.exp s := by
        have := hA s hs
        have : 15 / 16 ≤ ν - (ν - 1) * Real.exp s := by linarith
        nlinarith
      have : 0 ≤ (ν + m) * c ^ 2 := by positivity
      nlinarith
  have hp1 : ∀ s ∈ Icc 0 S, pq ν m s < 1 := fun s hs => pq_lt_one' hν1 hm0 hs.1
  have hgpos : ∀ s ∈ Icc 0 S, 0 < gq ν m s := by
    intro s hs
    have h1 := hp1 s hs
    have : pq ν m s / m < 1 := by rw [div_lt_one hm0]; linarith
    unfold gq
    apply mul_pos <;> linarith
  have hconc : ConcaveOn ℝ (Icc 0 S) (gq ν m) := by
    apply gq_concaveOn hν1 hm1 (by rw [hm_def]; linarith)
    intro s hs
    have h1 := hA s hs
    have h2 : ν + m * s ≤ m * (1 + S) := by nlinarith [hs.2]
    have h3 : η * Real.exp S * (1 + S) ≤ c / 4 := by
      rw [hc]
      have : η * Real.exp S * (1 + S) * (2 + S) ≤ 1 / 8 := by linarith
      rw [show 1 / (2 * (2 + S)) / 4 = 1 / (8 * (2 + S)) by field_simp; ring]
      rw [le_div_iff₀ (by positivity)]; linarith
    have h4 : 0 ≤ (ν - 1) * Real.exp s := mul_nonneg (by linarith) (Real.exp_pos _).le
    have h5 : 0 ≤ ν + m * s := by nlinarith [hs.1]
    calc (ν - 1) * Real.exp s * (ν + m * s) ≤ η * Real.exp S * (m * (1 + S)) :=
          mul_le_mul h1 h2 h5 (by positivity)
      _ = m * (η * Real.exp S * (1 + S)) := by ring
      _ ≤ m * (c / 4) := mul_le_mul_of_nonneg_left h3 hm0.le
      _ ≤ 2 * m * pq ν m s := by nlinarith [hclt s hs]
  refine ⟨hm2, hνm, hν2', fun s hs => ⟨hpos s hs, hp1 s hs, hgpos s hs⟩,
    τq_strictMonoOn_of_concave hρ hconc hgpos, ?_, ?_⟩
  · intro s hs
    have := hgpos s hs
    exact (hasDerivAt_τq (ρ := ρ) hν1 hm0 hs.1 this.ne').continuousAt.continuousWithinAt
  · have hSI : S ∈ Icc 0 S := ⟨hS0.le, le_rfl⟩
    have hg := hgpos S hSI
    have hg1 : gq ν m S ≤ 1 := by
      unfold gq
      have h1 := hpos S hSI
      have : 0 < pq ν m S / m := by positivity
      have : pq ν m S / m < 1 := by rw [div_lt_one hm0]; linarith [hp1 S hSI]
      apply mul_le_one₀ <;> linarith [hp1 S hSI]
    rw [τq_eq_div, lt_div_iff₀ hg]
    have hρS : ρ * S = τ := by rw [hSdef]; field_simp
    have hexp : 1 < Real.exp S := Real.one_lt_exp_iff.mpr hS0
    calc τ * gq ν m S ≤ τ * 1 := mul_le_mul_of_nonneg_left hg1 hτ.le
      _ < τ * Real.exp S := by nlinarith
      _ = ρ * S * Real.exp S := by rw [hρS]

lemma sexp_diff {S s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ S) :
    s₂ * Real.exp s₂ - s₁ * Real.exp s₁ ≤ (1 + S) * Real.exp S * (s₂ - s₁) := by
  have hd : Real.exp s₂ - Real.exp s₁ ≤ Real.exp s₂ * (s₂ - s₁) := by
    have := Real.add_one_le_exp (s₁ - s₂)
    have e : Real.exp s₂ * Real.exp (s₁ - s₂) = Real.exp s₁ := by
      rw [← Real.exp_add]; ring_nf
    have : Real.exp s₂ * (s₁ - s₂ + 1) ≤ Real.exp s₁ := by
      rw [← e]; exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    nlinarith
  have hE : Real.exp s₂ ≤ Real.exp S := Real.exp_le_exp.mpr h2
  have e1 : s₂ * Real.exp s₂ - s₁ * Real.exp s₁ =
      (s₂ - s₁) * Real.exp s₂ + s₁ * (Real.exp s₂ - Real.exp s₁) := by ring
  rw [e1]
  have a1 : (s₂ - s₁) * Real.exp s₂ ≤ (s₂ - s₁) * Real.exp S :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have a2 : s₁ * (Real.exp s₂ - Real.exp s₁) ≤ S * (Real.exp S * (s₂ - s₁)) := by
    calc s₁ * (Real.exp s₂ - Real.exp s₁) ≤ s₁ * (Real.exp s₂ * (s₂ - s₁)) :=
          mul_le_mul_of_nonneg_left hd h1
      _ ≤ S * (Real.exp S * (s₂ - s₁)) := by
          apply mul_le_mul (by linarith) _ (by
            have := Real.exp_pos s₂; nlinarith) (by linarith)
          exact mul_le_mul_of_nonneg_right hE (by linarith)
  nlinarith

/-- The effort comparison along the solution curve. -/
lemma effort_step {τ ρ S m₁ p₁ p₂ x₁ x₂ s₁ s₂ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hs1 : 0 ≤ s₁) (h12 : s₁ < s₂) (hs2 : s₂ ≤ S) (hx1 : x₁ ≤ 1 / 2) (hx2 : 0 ≤ x₂)
    (hx12 : x₂ < x₁) (hp12 : p₂ < p₁) (hp2 : p₂ < 1) (hm : m₁ * (x₁ - x₂) ≤ p₁ - p₂)
    (hr1 : τ * ((1 - p₁) * (1 - x₁)) = ρ * s₁ * Real.exp s₁)
    (hr2 : τ * ((1 - p₂) * (1 - x₂)) = ρ * s₂ * Real.exp s₂)
    (hbig : 4 * (ρ * (1 + S) * Real.exp S) < τ * m₁) :
    (1 - x₂) * Real.exp (-s₂) < (1 - x₁) * Real.exp (-s₁) := by
  by_contra hcon
  push Not at hcon
  set Δ := s₂ - s₁ with hΔ
  have hΔ0 : 0 < Δ := by linarith
  have hx1' : 0 < 1 - x₁ := by linarith
  -- (1 - x₁)(1 + Δ) ≤ 1 - x₂
  have h1 : (1 - x₁) * (1 + Δ) ≤ 1 - x₂ := by
    have e : Real.exp (-s₁) = Real.exp (-s₂) * Real.exp Δ := by
      rw [← Real.exp_add]; congr 1; rw [hΔ]; ring
    rw [e] at hcon
    have hle : (1 - x₁) * Real.exp Δ ≤ 1 - x₂ := by
      have hp : 0 < Real.exp (-s₂) := Real.exp_pos _
      have : Real.exp (-s₂) * ((1 - x₁) * Real.exp Δ) ≤ Real.exp (-s₂) * (1 - x₂) := by
        linarith
      exact le_of_mul_le_mul_left this hp
    have := Real.add_one_le_exp Δ
    nlinarith
  have hΔx : Δ * (1 - x₁) ≤ x₁ - x₂ := by nlinarith
  -- g₂ - g₁ ≥ (p₁ - p₂)(1 - x₁)
  have hg : (p₁ - p₂) * (1 - x₁) ≤ (1 - p₂) * (1 - x₂) - (1 - p₁) * (1 - x₁) := by
    have : (1 - p₂) * (1 - x₂) - (1 - p₁) * (1 - x₁) =
        (1 - p₂) * (x₁ - x₂) + (p₁ - p₂) * (1 - x₁) := by ring
    rw [this]
    have : 0 ≤ (1 - p₂) * (x₁ - x₂) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hsd := sexp_diff hs1 h12.le hs2
  -- τ (p₁ - p₂)(1 - x₁) ≤ ρ (1+S) e^S Δ
  have h2 : τ * ((p₁ - p₂) * (1 - x₁)) ≤ ρ * ((1 + S) * Real.exp S * Δ) := by
    have : τ * ((p₁ - p₂) * (1 - x₁)) ≤
        τ * ((1 - p₂) * (1 - x₂) - (1 - p₁) * (1 - x₁)) := mul_le_mul_of_nonneg_left hg hτ.le
    have e : τ * ((1 - p₂) * (1 - x₂) - (1 - p₁) * (1 - x₁)) =
        ρ * (s₂ * Real.exp s₂ - s₁ * Real.exp s₁) := by
      rw [mul_sub, hr1, hr2]; ring
    rw [e] at this
    have := mul_le_mul_of_nonneg_left hsd hρ.le
    linarith
  -- multiply by m₁ (1 - x₁)
  have hm1 : 0 < m₁ := by
    have : 0 < ρ * (1 + S) * Real.exp S := by
      have : 0 ≤ S := hs1.trans (h12.le.trans hs2)
      positivity
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hτ.le h
    linarith
  have h3 : Δ * (1 - x₁) * m₁ ≤ p₁ - p₂ := by nlinarith
  set B := ρ * (1 + S) * Real.exp S with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ S := hs1.trans (h12.le.trans hs2)
    positivity
  have h4 : τ * ((p₁ - p₂) * (1 - x₁)) * ((1 - x₁) * m₁) ≤ B * (p₁ - p₂) := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (1 - x₁) * m₁)
    calc τ * ((p₁ - p₂) * (1 - x₁)) * ((1 - x₁) * m₁)
        ≤ ρ * ((1 + S) * Real.exp S * Δ) * ((1 - x₁) * m₁) := this
      _ = B * (Δ * (1 - x₁) * m₁) := by rw [hB]; ring
      _ ≤ B * (p₁ - p₂) := mul_le_mul_of_nonneg_left h3 hB0
  have hp : 0 < p₁ - p₂ := by linarith
  have h5 : τ * ((1 - x₁) ^ 2 * m₁) ≤ B := by
    have : (p₁ - p₂) * (τ * ((1 - x₁) ^ 2 * m₁)) ≤ (p₁ - p₂) * B := by nlinarith
    exact le_of_mul_le_mul_left this hp
  have h6 : τ * m₁ / 4 ≤ τ * ((1 - x₁) ^ 2 * m₁) := by
    have : 1 / 4 ≤ (1 - x₁) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hm1.le) hτ.le
    linarith
  linarith



section
variable {N : ℕ} {V C lam T ν m ρ : ℝ}

lemma foc_at {s : ℝ} (hV : 0 < V) (hρ : ρ = C / V) (hρp : 0 < ρ) (hNm : (N : ℝ) = ν + m)
    (hν1 : 1 ≤ ν) (hm0 : 0 < m) (hs : 0 ≤ s) (hp : 0 < pq ν m s) (hp1 : pq ν m s < 1)
    (hpm : pq ν m s < m) (hτs : τq ν m ρ s = lam * T) :
    IsTypeSymFOC N V C lam T ν (pq ν m s * Kq ν m ρ s / m) ((1 - pq ν m s) * Kq ν m ρ s / ν) := by
  obtain ⟨e1, e2, e3⟩ := param_identities (ρ := ρ) (s := s) hν1 hm0 hρp hp1 hpm
  have hp1' : 0 < 1 - pq ν m s := by linarith
  have hν0 : 0 < ν := by linarith
  have hg2 : 0 < 1 - pq ν m s / m := by
    have : pq ν m s / m < 1 := by rw [div_lt_one hm0]; exact hpm
    linarith
  have hK : 0 < Kq ν m ρ s := by unfold Kq; positivity
  rw [typeSymFOC_iff hNm hν1 hm0 hV (by positivity) (by positivity)]
  rw [e1]
  have hs' : lam * T * ν * ((1 - pq ν m s) * Kq ν m ρ s / ν) = s := by
    calc lam * T * ν * ((1 - pq ν m s) * Kq ν m ρ s / ν)
        = τq ν m ρ s * (ν * ((1 - pq ν m s) * Kq ν m ρ s / ν)) := by rw [hτs]; ring
      _ = s := e2
  rw [hs']
  have hp' : m * (pq ν m s * Kq ν m ρ s / m) / Kq ν m ρ s = pq ν m s := by field_simp
  rw [hp']
  refine ⟨?_, pq_quad hν1 hm0.le hs⟩
  rw [← hρ, e3]

lemma unique_at {S s₀ x y : ℝ} (hV : 0 < V) (hρ : ρ = C / V) (hρp : 0 < ρ)
    (hτ : 0 ≤ lam * T) (hSdef : S = lam * T / ρ) (hNm : (N : ℝ) = ν + m)
    (hν1 : 1 ≤ ν) (hm1 : 1 ≤ m)
    (hpt : ∀ s ∈ Icc 0 S, 0 < pq ν m s ∧ pq ν m s < 1)
    (hmono : StrictMonoOn (τq ν m ρ) (Icc 0 S)) (hs : s₀ ∈ Icc 0 S)
    (hτs : τq ν m ρ s₀ = lam * T) (hx : 0 < x) (hy : 0 < y)
    (hxy : IsTypeSymFOC N V C lam T ν x y) :
    x = pq ν m s₀ * Kq ν m ρ s₀ / m ∧ y = (1 - pq ν m s₀) * Kq ν m ρ s₀ / ν := by
  have hm0 : 0 < m := by linarith
  have hν0 : 0 < ν := by linarith
  rw [typeSymFOC_iff hNm hν1 hm0 hV hx hy] at hxy
  obtain ⟨hA, hB⟩ := hxy
  set K' := ν * y + m * x with hK'
  have hK'p : 0 < K' := by positivity
  set p' := m * x / K' with hp'
  set s' := lam * T * ν * y with hs'
  have hp'0 : 0 < p' := by positivity
  have hp'1 : p' < 1 := by
    have : 0 < ν * y := by positivity
    rw [hp', div_lt_one hK'p, hK']; linarith
  have hp'm : p' / m < 1 := by
    rw [div_lt_one hm0]; linarith
  have hs'0 : 0 ≤ s' := by rw [hs']; have := mul_nonneg hτ hν0.le; positivity
  have hW : ρ * (ν * y) = (1 - p') * (1 - p' / m) * Real.exp (-s') := by
    have : ν * y = (1 - p') * K' := by rw [hp', hK']; field_simp; ring
    have hρK : ρ * K' = (1 - p' / m) * Real.exp (-s') := by rw [hρ]; exact hA
    calc ρ * (ν * y) = (1 - p') * (ρ * K') := by rw [this]; ring
      _ = _ := by rw [hρK]; ring
  have hWle : ρ * (ν * y) ≤ 1 := by
    rw [hW]
    have h1 : (1 - p') * (1 - p' / m) ≤ 1 := by
      have : 0 ≤ p' / m := by positivity
      exact mul_le_one₀ (by linarith) (by linarith) (by linarith)
    have h2 : Real.exp (-s') ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h3 : 0 ≤ (1 - p') * (1 - p' / m) := by
      apply mul_nonneg <;> linarith
    calc (1 - p') * (1 - p' / m) * Real.exp (-s') ≤ 1 * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ = 1 := by ring
  have hs'S : s' ≤ S := by
    have : s' * ρ ≤ lam * T := by
      rw [hs']
      have : lam * T * ν * y * ρ = lam * T * (ρ * (ν * y)) := by ring
      rw [this]
      calc lam * T * (ρ * (ν * y)) ≤ lam * T * 1 := mul_le_mul_of_nonneg_left hWle hτ
        _ = lam * T := by ring
    rw [hSdef, le_div_iff₀ hρp]; exact this
  have hs'I : s' ∈ Icc 0 S := ⟨hs'0, hs'S⟩
  have hpeq : p' = pq ν m s' :=
    root_unique hν1 hm0 hs'0 hp'0 hp'1 (hpt _ hs'I).1 (hpt _ hs'I).2 hB
      (pq_quad hν1 hm0.le hs'0)
  have hKeq : K' = Kq ν m ρ s' := by
    unfold Kq; rw [← hpeq]
    have : C / V * K' = ρ * K' := by rw [hρ]
    rw [this] at hA
    rw [eq_div_iff hρp.ne']; linarith
  have hτeq : τq ν m ρ s' = lam * T := by
    have hlt := (hpt _ hs'I).2
    obtain ⟨-, e2, -⟩ := param_identities (ρ := ρ) (s := s') hν1 hm0 hρp hlt (by linarith)
    have hy' : ν * ((1 - pq ν m s') * Kq ν m ρ s' / ν) = ν * y := by
      rw [← hpeq, ← hKeq, hp', hK']; field_simp; ring
    rw [hy'] at e2
    have hny : 0 < ν * y := by positivity
    have : (τq ν m ρ s' - lam * T) * (ν * y) = 0 := by
      have : lam * T * (ν * y) = s' := by rw [hs']; ring
      linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hσeq : s' = s₀ := hmono.injOn hs'I hs (by rw [hτeq, hτs])
  constructor
  · rw [← hσeq, ← hpeq, ← hKeq, hp']; field_simp
  · rw [← hσeq, ← hpeq, ← hKeq, hp', hK']; field_simp; ring

lemma loser_at {s : ℝ} (hV : 0 < V) (hρ : ρ = C / V) (hρp : 0 < ρ) (hNm : (N : ℝ) = ν + m)
    (hν1 : 1 ≤ ν) (hm0 : 0 < m) (hp1 : pq ν m s < 1)
    (hpm : pq ν m s < m) (hτs : τq ν m ρ s = lam * T) :
    focLoserValue N V C lam T ν (pq ν m s * Kq ν m ρ s / m) ((1 - pq ν m s) * Kq ν m ρ s / ν) =
      V * uq ν m s := by
  obtain ⟨e1, e2, e3⟩ := param_identities (ρ := ρ) (s := s) hν1 hm0 hρp hp1 hpm
  have hν0 : 0 < ν := by linarith
  have hg2 : 0 < 1 - pq ν m s / m := by
    have : pq ν m s / m < 1 := by rw [div_lt_one hm0]; exact hpm
    linarith
  have hK : 0 < Kq ν m ρ s := by unfold Kq; positivity
  unfold focLoserValue
  have hmN : (N : ℝ) - ν = m := by rw [hNm]; ring
  rw [hmN, e1]
  have hs' : lam * T * ν * ((1 - pq ν m s) * Kq ν m ρ s / ν) = s := by
    calc lam * T * ν * ((1 - pq ν m s) * Kq ν m ρ s / ν)
        = τq ν m ρ s * (ν * ((1 - pq ν m s) * Kq ν m ρ s / ν)) := by rw [hτs]; ring
      _ = s := e2
  rw [hs']
  have hC' : C = V * ρ := by rw [hρ]; field_simp
  rw [hC']
  unfold uq
  have : ρ * Kq ν m ρ s = (1 - pq ν m s / m) * Real.exp (-s) := e3
  field_simp
  rw [mul_comm (Kq ν m ρ s) ρ, this]
  field_simp; ring

end

theorem main52 (V C lam T : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam)
    (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ nbar : ℝ, 1 < nbar ∧ nbar ≤ (N : ℝ) - 1 ∧ ∃ kl kw : ℝ → ℝ,
        (∀ n ∈ Set.Ico (1 : ℝ) nbar,
          0 < kl n ∧ 0 < kw n ∧ IsTypeSymFOC N V C lam T n (kl n) (kw n) ∧
          ∀ a b : ℝ, 0 < a → 0 < b → IsTypeSymFOC N V C lam T n a b →
            a = kl n ∧ b = kw n) ∧
        StrictAntiOn (fun n => n * kw n + ((N : ℝ) - n) * kl n) (Set.Ico 1 nbar) ∧
        StrictMonoOn (fun n => V - (N : ℝ) * focLoserValue N V C lam T n (kl n) (kw n))
          (Set.Ico 1 nbar) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) < nbar → ∀ a b : ℝ, 0 < a → 0 < b →
          (IsTSNE m (N - m) V C lam T a b ↔ IsTypeSymFOC N V C lam T (m : ℝ) a b)) := by
  have hτ : 0 < lam * T := mul_pos hlam hT
  set ρ := C / V with hρ
  have hρp : 0 < ρ := div_pos hC hV
  set S := lam * T / ρ with hSdef
  have hS0 : 0 < S := div_pos hτ hρp
  set η := 1 / (8 * (Real.exp S * ((1 + S) * (2 + S)))) with hηdef
  have hη0 : 0 < η := by positivity
  have hηS : η * Real.exp S * ((1 + S) * (2 + S)) ≤ 1 / 8 := by
    rw [hηdef]; field_simp; rfl
  have he1 : 1 ≤ Real.exp S := Real.one_le_exp hS0.le
  have hη16 : η ≤ 1 / 16 := by
    have hprod : 2 ≤ (1 + S) * (2 + S) := by nlinarith
    have : η * 2 ≤ η * Real.exp S * ((1 + S) * (2 + S)) := by
      have : 2 ≤ Real.exp S * ((1 + S) * (2 + S)) := by nlinarith
      nlinarith
    linarith
  set K0 := 2 * ρ * Real.exp S / (lam * T) with hK0
  have hK0p : 0 < K0 := by positivity
  set slo := 1 / (K0 * (2 * K0 + 1)) with hslo
  have hslo0 : 0 < slo := by positivity
  set Ψ := ρ * (1 + S) * Real.exp S / (lam * T) with hΨ
  have hΨ0 : 0 < Ψ := by positivity
  refine ⟨⌈S + Real.exp S / slo + 4 * Ψ⌉₊ + 6, ?_⟩
  intro N hN
  have hNbig : S + Real.exp S / slo + 4 * Ψ + 6 ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (S + Real.exp S / slo + 4 * Ψ)
    have h2 : ((⌈S + Real.exp S / slo + 4 * Ψ⌉₊ + 6 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at h2; linarith
  have hE0 : 0 < Real.exp S / slo := by positivity
  have hN6 : (6 : ℝ) ≤ (N : ℝ) := by linarith
  have hNS : S ≤ (N : ℝ) - 1 := by linarith
  have hNslo : Real.exp S < (N : ℝ) * slo := by
    have : Real.exp S / slo < (N : ℝ) := by linarith
    rwa [div_lt_iff₀ hslo0] at this
  have hNΨ : 4 * (ρ * (1 + S) * Real.exp S) < lam * T * ((N : ℝ) - 2) := by
    have h4 : 4 * Ψ < (N : ℝ) - 2 := by linarith
    have e : ρ * (1 + S) * Real.exp S = Ψ * (lam * T) := by rw [hΨ]; field_simp
    rw [e]; nlinarith
  set nbar := 1 + η with hnbar
  have hfacts := fun ν (hν : ν ∈ Ico (1 : ℝ) nbar) =>
    nu_facts (N := (N : ℝ)) hρp hτ hSdef hη0 hηS hN6 hNS hν.1 hν.2
  -- existence of the root
  have hex : ∀ ν ∈ Ico (1 : ℝ) nbar, ∃ s ∈ Icc 0 S, τq ν ((N : ℝ) - ν) ρ s = lam * T := by
    intro ν hν
    obtain ⟨-, -, -, -, -, hcont, hτS⟩ := hfacts ν hν
    have h0 : τq ν ((N : ℝ) - ν) ρ 0 = 0 := by simp [τq]
    have := intermediate_value_Icc hS0.le hcont
      (show lam * T ∈ Icc (τq ν ((N : ℝ) - ν) ρ 0) (τq ν ((N : ℝ) - ν) ρ S) from
        ⟨by rw [h0]; exact hτ.le, hτS.le⟩)
    obtain ⟨s, hs, hs'⟩ := this
    exact ⟨s, hs, hs'⟩
  classical
  let σ : ℝ → ℝ := fun ν =>
    if h : (∃ s ∈ Icc 0 S, τq ν ((N : ℝ) - ν) ρ s = lam * T) then h.choose else 0
  have hσ : ∀ ν ∈ Ico (1 : ℝ) nbar, σ ν ∈ Icc 0 S ∧ τq ν ((N : ℝ) - ν) ρ (σ ν) = lam * T := by
    intro ν hν
    have h := hex ν hν
    simp only [σ, dif_pos h]
    exact h.choose_spec
  have hσpos : ∀ ν ∈ Ico (1 : ℝ) nbar, 0 < σ ν := by
    intro ν hν
    obtain ⟨hs, hτs⟩ := hσ ν hν
    rcases hs.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : τq ν ((N : ℝ) - ν) ρ 0 = 0 := by simp [τq]
      rw [← h, h0] at hτs; linarith
  have hσlo : ∀ ν ∈ Ico (1 : ℝ) nbar, slo ≤ σ ν := by
    intro ν hν
    obtain ⟨hm2, hνm, -, -, -, -, -⟩ := hfacts ν hν
    obtain ⟨hs, hτs⟩ := hσ ν hν
    have := root_lower hν.1 hm2 hνm hρp hτ (hσpos ν hν) hs.2 hτs
    rw [hslo, div_le_iff₀ (by positivity)]
    linarith
  have hFν : ∀ ν ∈ Ico (1 : ℝ) nbar, ∀ s, slo ≤ s → s ≤ S →
      Real.exp s < (N : ℝ) * (Real.exp s - 1 + pq ν ((N : ℝ) - ν) s / ((N : ℝ) - ν)) := by
    intro ν hν s hs1 hs2
    obtain ⟨hm2, -, -, hpt, -, -, -⟩ := hfacts ν hν
    have hs0 : 0 ≤ s := hslo0.le.trans hs1
    have hp := (hpt s ⟨hs0, hs2⟩).1
    have hx : 0 ≤ pq ν ((N : ℝ) - ν) s / ((N : ℝ) - ν) := div_nonneg hp.le (by linarith)
    have h1 : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have h2 : Real.exp s ≤ Real.exp S := Real.exp_le_exp.mpr hs2
    have h3 : (N : ℝ) * slo ≤ (N : ℝ) * (Real.exp s - 1 + pq ν ((N : ℝ) - ν) s / ((N : ℝ) - ν)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- comparison along the curve
  have hcurve : ∀ ν₁ ∈ Ico (1 : ℝ) nbar, ∀ ν₂ ∈ Ico (1 : ℝ) nbar, ν₁ < ν₂ →
      σ ν₁ < σ ν₂ ∧ pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) < pq ν₁ ((N : ℝ) - ν₁) (σ ν₁) ∧
      pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) / ((N : ℝ) - ν₂) <
        pq ν₁ ((N : ℝ) - ν₁) (σ ν₁) / ((N : ℝ) - ν₁) := by
    intro ν₁ h₁ ν₂ h₂ h12
    obtain ⟨hm2₁, -, -, hpt₁, -, -, -⟩ := hfacts ν₁ h₁
    obtain ⟨hm2₂, -, -, hpt₂, hmono₂, -, -⟩ := hfacts ν₂ h₂
    obtain ⟨hs1, hτ1⟩ := hσ ν₁ h₁
    obtain ⟨hs2, hτ2⟩ := hσ ν₂ h₂
    have hm0₂ : 0 < (N : ℝ) - ν₂ := by linarith
    have hm0₁ : 0 < (N : ℝ) - ν₁ := by linarith
    obtain ⟨hc1, hc2⟩ := pq_nu_lt' h₁.1 h12 hm0₂ hs1.1 (hpt₁ _ hs1).1
      (hFν ν₁ h₁ _ (hσlo ν₁ h₁) hs1.2)
    -- τq ν₂ (σ ν₁) < τq ν₁ (σ ν₁)
    have hτlt : τq ν₂ ((N : ℝ) - ν₂) ρ (σ ν₁) < τq ν₁ ((N : ℝ) - ν₁) ρ (σ ν₁) := by
      rw [τq_eq_div, τq_eq_div]
      have hg1 := (hpt₁ _ hs1).2.2
      have hglt : gq ν₁ ((N : ℝ) - ν₁) (σ ν₁) < gq ν₂ ((N : ℝ) - ν₂) (σ ν₁) := by
        unfold gq
        have a1 := (hpt₁ _ hs1).2.1
        have a2 : pq ν₁ ((N : ℝ) - ν₁) (σ ν₁) / ((N : ℝ) - ν₁) < 1 := by
          rw [div_lt_one hm0₁]; linarith
        have a3 : 0 < 1 - pq ν₂ ((N : ℝ) - ν₂) (σ ν₁) := by linarith
        calc (1 - pq ν₁ ((N : ℝ) - ν₁) (σ ν₁)) * (1 - pq ν₁ ((N : ℝ) - ν₁) (σ ν₁) / ((N : ℝ) - ν₁))
            < (1 - pq ν₂ ((N : ℝ) - ν₂) (σ ν₁)) *
                (1 - pq ν₁ ((N : ℝ) - ν₁) (σ ν₁) / ((N : ℝ) - ν₁)) :=
              mul_lt_mul_of_pos_right (by linarith) (by linarith)
          _ < (1 - pq ν₂ ((N : ℝ) - ν₂) (σ ν₁)) *
                (1 - pq ν₂ ((N : ℝ) - ν₂) (σ ν₁) / ((N : ℝ) - ν₂)) :=
              mul_lt_mul_of_pos_left (by linarith) a3
      have hnum : 0 < ρ * σ ν₁ * Real.exp (σ ν₁) := by
        have := hσpos ν₁ h₁; positivity
      exact div_lt_div_of_pos_left hnum hg1 hglt
    have hslt : σ ν₁ < σ ν₂ := by
      by_contra hcon; push Not at hcon
      have := hmono₂.monotoneOn hs2 hs1 hcon
      rw [hτ2] at this; rw [hτ1] at hτlt; linarith
    have hanti := pq_strictAntiOn h₂.1 hm0₂ (fun s hs => (hpt₂ s hs).1)
    have hp21 := hanti hs1 hs2 hslt
    refine ⟨hslt, by linarith, ?_⟩
    have : pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) / ((N : ℝ) - ν₂) <
        pq ν₂ ((N : ℝ) - ν₂) (σ ν₁) / ((N : ℝ) - ν₂) := div_lt_div_of_pos_right hp21 hm0₂
    linarith
  let klf : ℝ → ℝ := fun ν => pq ν ((N : ℝ) - ν) (σ ν) * Kq ν ((N : ℝ) - ν) ρ (σ ν) / ((N : ℝ) - ν)
  let kwf : ℝ → ℝ := fun ν => (1 - pq ν ((N : ℝ) - ν) (σ ν)) * Kq ν ((N : ℝ) - ν) ρ (σ ν) / ν
  have hKpos : ∀ ν ∈ Ico (1 : ℝ) nbar, ∀ s ∈ Icc 0 S, 0 < Kq ν ((N : ℝ) - ν) ρ s := by
    intro ν hν s hs
    obtain ⟨hm2, -, -, hpt, -, -, -⟩ := hfacts ν hν
    have hm0 : 0 < (N : ℝ) - ν := by linarith
    have : pq ν ((N : ℝ) - ν) s / ((N : ℝ) - ν) < 1 := by
      rw [div_lt_one hm0]; linarith [(hpt s hs).2.1]
    unfold Kq
    have : 0 < 1 - pq ν ((N : ℝ) - ν) s / ((N : ℝ) - ν) := by linarith
    positivity
  have hfoc : ∀ ν ∈ Ico (1 : ℝ) nbar, IsTypeSymFOC N V C lam T ν (klf ν) (kwf ν) := by
    intro ν hν
    obtain ⟨hm2, -, -, hpt, -, -, -⟩ := hfacts ν hν
    obtain ⟨hs, hτs⟩ := hσ ν hν
    have hm0 : 0 < (N : ℝ) - ν := by linarith
    obtain ⟨hp, hp1, -⟩ := hpt _ hs
    exact foc_at hV hρ hρp (by ring) hν.1 hm0 hs.1 hp hp1 (by linarith) hτs
  have heqK : ∀ ν ∈ Ico (1 : ℝ) nbar,
      ν * kwf ν + ((N : ℝ) - ν) * klf ν = Kq ν ((N : ℝ) - ν) ρ (σ ν) := by
    intro ν hν
    obtain ⟨hm2, -, -, hpt, -, -, -⟩ := hfacts ν hν
    obtain ⟨hs, -⟩ := hσ ν hν
    have hm0 : 0 < (N : ℝ) - ν := by linarith
    have hp1 := (hpt _ hs).2.1
    exact (param_identities (ρ := ρ) (s := σ ν) hν.1 hm0 hρp hp1 (by linarith)).1
  have hη2 : nbar < 2 := by rw [hnbar]; linarith
  refine ⟨nbar, by rw [hnbar]; linarith, by rw [hnbar]; linarith, klf, kwf, ?_, ?_, ?_, ?_⟩
  · intro ν hν
    obtain ⟨hm2, -, -, hpt, hmono, -, -⟩ := hfacts ν hν
    obtain ⟨hs, hτs⟩ := hσ ν hν
    have hν1 := hν.1
    have hν0 : 0 < ν := by linarith
    have hm0 : 0 < (N : ℝ) - ν := by linarith
    obtain ⟨hp, hp1, -⟩ := hpt _ hs
    have hK := hKpos ν hν _ hs
    have hp1' : 0 < 1 - pq ν ((N : ℝ) - ν) (σ ν) := by linarith
    have hklp : 0 < klf ν := by simp only [klf]; positivity
    have hkwp : 0 < kwf ν := by simp only [kwf]; positivity
    refine ⟨hklp, hkwp, hfoc ν hν, ?_⟩
    intro x y hx hy hxy
    exact unique_at hV hρ hρp hτ.le hSdef (by ring) hν1 (by linarith)
      (fun s hs => ⟨(hpt s hs).1, (hpt s hs).2.1⟩) hmono hs hτs hx hy hxy
  · -- total effort
    intro ν₁ h₁ ν₂ h₂ h12
    show ν₂ * kwf ν₂ + ((N : ℝ) - ν₂) * klf ν₂ < ν₁ * kwf ν₁ + ((N : ℝ) - ν₁) * klf ν₁
    rw [heqK ν₁ h₁, heqK ν₂ h₂]
    obtain ⟨hslt, hp21, hx21⟩ := hcurve ν₁ h₁ ν₂ h₂ h12
    obtain ⟨hm2₁, -, hν2₁, hpt₁, -, -, -⟩ := hfacts ν₁ h₁
    obtain ⟨hm2₂, -, -, hpt₂, -, -, -⟩ := hfacts ν₂ h₂
    obtain ⟨hs1, hτ1⟩ := hσ ν₁ h₁
    obtain ⟨hs2, hτ2⟩ := hσ ν₂ h₂
    have hm0₁ : 0 < (N : ℝ) - ν₁ := by linarith
    have hm0₂ : 0 < (N : ℝ) - ν₂ := by linarith
    set p₁ := pq ν₁ ((N : ℝ) - ν₁) (σ ν₁) with hp₁
    set p₂ := pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) with hp₂
    have hp1pos := (hpt₁ _ hs1).1
    have hp2pos := (hpt₂ _ hs2).1
    have hp1lt := (hpt₁ _ hs1).2.1
    have hp2lt := (hpt₂ _ hs2).2.1
    have hg1 := (hpt₁ _ hs1).2.2
    have hg2 := (hpt₂ _ hs2).2.2
    have hr : ∀ (ν : ℝ) (s : ℝ), 0 < gq ν ((N : ℝ) - ν) s → τq ν ((N : ℝ) - ν) ρ s = lam * T →
        lam * T * ((1 - pq ν ((N : ℝ) - ν) s) * (1 - pq ν ((N : ℝ) - ν) s / ((N : ℝ) - ν))) =
          ρ * s * Real.exp s := by
      intro ν s hg h
      rw [τq_eq_div] at h
      have : gq ν ((N : ℝ) - ν) s = (1 - pq ν ((N : ℝ) - ν) s) *
          (1 - pq ν ((N : ℝ) - ν) s / ((N : ℝ) - ν)) := rfl
      rw [← this, ← h]; field_simp
    have hx1 : p₁ / ((N : ℝ) - ν₁) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm0₁]; linarith
    have hx2 : 0 ≤ p₂ / ((N : ℝ) - ν₂) := div_nonneg hp2pos.le hm0₂.le
    have hm : ((N : ℝ) - ν₁) * (p₁ / ((N : ℝ) - ν₁) - p₂ / ((N : ℝ) - ν₂)) ≤ p₁ - p₂ := by
      have e1 : ((N : ℝ) - ν₁) * (p₁ / ((N : ℝ) - ν₁)) = p₁ := by field_simp
      have e2 : p₂ ≤ ((N : ℝ) - ν₁) * (p₂ / ((N : ℝ) - ν₂)) := by
        rw [mul_div_assoc', le_div_iff₀ hm0₂]
        have := mul_le_mul_of_nonneg_left (show (N : ℝ) - ν₂ ≤ (N : ℝ) - ν₁ by linarith) hp2pos.le
        linarith
      rw [mul_sub, e1]; linarith
    have hbig : 4 * (ρ * (1 + S) * Real.exp S) < lam * T * ((N : ℝ) - ν₁) := by
      have : lam * T * ((N : ℝ) - 2) ≤ lam * T * ((N : ℝ) - ν₁) :=
        mul_le_mul_of_nonneg_left (by linarith) hτ.le
      linarith
    have := effort_step hτ hρp hs1.1 hslt hs2.2 hx1 hx2 hx21 hp21 hp2lt hm
      (hr ν₁ _ hg1 hτ1) (hr ν₂ _ hg2 hτ2) hbig
    unfold Kq
    exact div_lt_div_of_pos_right this hρp
  · -- revenue
    have heq : ∀ ν ∈ Ico (1 : ℝ) nbar,
        focLoserValue N V C lam T ν (klf ν) (kwf ν) = V * uq ν ((N : ℝ) - ν) (σ ν) := by
      intro ν hν
      obtain ⟨hm2, -, -, hpt, -, -, -⟩ := hfacts ν hν
      obtain ⟨hs, hτs⟩ := hσ ν hν
      have hν1 := hν.1
      have hν0 : 0 < ν := by linarith
      have hm0 : 0 < (N : ℝ) - ν := by linarith
      obtain ⟨hp, hp1, -⟩ := hpt _ hs
      exact loser_at hV hρ hρp (by ring) hν1 hm0 hp1 (by linarith) hτs
    intro ν₁ h₁ ν₂ h₂ h12
    show V - (N : ℝ) * focLoserValue N V C lam T ν₁ (klf ν₁) (kwf ν₁) <
      V - (N : ℝ) * focLoserValue N V C lam T ν₂ (klf ν₂) (kwf ν₂)
    rw [heq ν₁ h₁, heq ν₂ h₂]
    obtain ⟨hslt, -, hx21⟩ := hcurve ν₁ h₁ ν₂ h₂ h12
    obtain ⟨hm2₂, -, -, hpt₂, -, -, -⟩ := hfacts ν₂ h₂
    obtain ⟨hs2, -⟩ := hσ ν₂ h₂
    have hm0₂ : 0 < (N : ℝ) - ν₂ := by linarith
    have hx2 : 0 < pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) / ((N : ℝ) - ν₂) :=
      div_pos (hpt₂ _ hs2).1 hm0₂
    have hu : uq ν₂ ((N : ℝ) - ν₂) (σ ν₂) < uq ν₁ ((N : ℝ) - ν₁) (σ ν₁) := by
      unfold uq
      have h1 : Real.exp (-σ ν₂) < Real.exp (-σ ν₁) := Real.exp_lt_exp.mpr (by linarith)
      have h3 : (pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) / ((N : ℝ) - ν₂)) ^ 2 <
          (pq ν₁ ((N : ℝ) - ν₁) (σ ν₁) / ((N : ℝ) - ν₁)) ^ 2 :=
        pow_lt_pow_left₀ hx21 hx2.le (by norm_num)
      have : 0 < (pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) / ((N : ℝ) - ν₂)) ^ 2 := by positivity
      calc Real.exp (-σ ν₂) * (pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) / ((N : ℝ) - ν₂)) ^ 2
          < Real.exp (-σ ν₁) * (pq ν₂ ((N : ℝ) - ν₂) (σ ν₂) / ((N : ℝ) - ν₂)) ^ 2 :=
            mul_lt_mul_of_pos_right h1 this
        _ < Real.exp (-σ ν₁) * (pq ν₁ ((N : ℝ) - ν₁) (σ ν₁) / ((N : ℝ) - ν₁)) ^ 2 :=
            mul_lt_mul_of_pos_left h3 (Real.exp_pos _)
    have hNp : (0 : ℝ) < (N : ℝ) := by linarith
    have h1 := mul_lt_mul_of_pos_left hu hV
    have h2 := mul_lt_mul_of_pos_left h1 hNp
    linarith
  · -- integer winner counts
    intro k hk1 hk
    have hk2 : k < 2 := by
      have : (k : ℝ) < 2 := by linarith
      exact_mod_cast this
    have hk' : k = 1 := by omega
    subst hk'
    intro a b ha hb
    have hN6' : 6 ≤ N := by exact_mod_cast hN6
    have h := tsne_iff_typeSymFOC 1 (N - 1) le_rfl (by omega) V C lam T a b hV hC hτ.le ha hb
    have e : 1 + (N - 1) = N := by omega
    rw [e] at h
    exact h

end TimePriorityAuction.AuxMW

open TimePriorityAuction in
theorem solution (V C lam T : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam)
    (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ nbar : ℝ, 1 < nbar ∧ nbar ≤ (N : ℝ) - 1 ∧ ∃ kl kw : ℝ → ℝ,
        (∀ n ∈ Set.Ico (1 : ℝ) nbar,
          0 < kl n ∧ 0 < kw n ∧ IsTypeSymFOC N V C lam T n (kl n) (kw n) ∧
          ∀ a b : ℝ, 0 < a → 0 < b → IsTypeSymFOC N V C lam T n a b →
            a = kl n ∧ b = kw n) ∧
        StrictAntiOn (fun n => n * kw n + ((N : ℝ) - n) * kl n) (Set.Ico 1 nbar) ∧
        StrictMonoOn (fun n => V - (N : ℝ) * focLoserValue N V C lam T n (kl n) (kw n))
          (Set.Ico 1 nbar) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) < nbar → ∀ a b : ℝ, 0 < a → 0 < b →
          (IsTSNE m (N - m) V C lam T a b ↔ IsTypeSymFOC N V C lam T (m : ℝ) a b)) :=
  TimePriorityAuction.AuxMW.main52 V C lam T hV hC hlam hT
