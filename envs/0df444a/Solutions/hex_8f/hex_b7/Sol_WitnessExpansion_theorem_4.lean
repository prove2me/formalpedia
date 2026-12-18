-- Prove2me | solution 1 for WitnessExpansion.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:13:22.87305+00:00
-- url     : https://prove2.me/submissions/56b441f7-e04e-4c99-b77d-018e694acf9c

import Mathlib
import Definitions.hex_d3.hex_62.Def_WitnessExpansion_Qudit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

/-! ## Roots of unity `ω_q^a` -/

section omega
variable {q : ℕ} [NeZero q]

theorem om_add (a b : ZMod q) : omegaPow q (a + b) = omegaPow q a * omegaPow q b := by
  unfold omegaPow
  rw [← Complex.exp_add]
  have h1 : (a + b).val + q * ((a.val + b.val) / q) = a.val + b.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div _ _
  have h2 : (((a+b).val : ℕ) : ℂ) + q * (((a.val + b.val) / q : ℕ) : ℂ) = (a.val : ℂ) + b.val := by
    exact_mod_cast h1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have : 2 * Real.pi * Complex.I * (((a + b).val : ℂ) / q) =
      2 * Real.pi * Complex.I * ((a.val : ℂ) / q) + 2 * Real.pi * Complex.I * ((b.val : ℂ) / q)
        - (((a.val + b.val) / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hv : (((a+b).val : ℕ) : ℂ) = a.val + b.val - q * (((a.val + b.val) / q : ℕ) : ℂ) := by
      linear_combination h2
    rw [hv]
    field_simp
  rw [this, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

theorem om_zero : omegaPow q 0 = 1 := by simp [omegaPow]

theorem om_norm (a : ZMod q) : ‖omegaPow q a‖ = 1 := by
  unfold omegaPow
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (q : ℂ)) =
      ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem om_ne_zero (a : ZMod q) : omegaPow q a ≠ 0 := by
  intro h; have := om_norm a; rw [h, norm_zero] at this; exact zero_ne_one this

theorem om_star_mul (a : ZMod q) : star (omegaPow q a) * omegaPow q a = 1 := by
  rw [Complex.star_def, Complex.conj_mul', om_norm]; simp

theorem om_mul_star (a : ZMod q) : omegaPow q a * star (omegaPow q a) = 1 := by
  rw [mul_comm]; exact om_star_mul a

theorem om_neg (a : ZMod q) : omegaPow q (-a) = star (omegaPow q a) := by
  have h1 : omegaPow q (-a) * omegaPow q a = 1 := by rw [← om_add, neg_add_cancel, om_zero]
  have h2 := om_star_mul a
  have hne := om_ne_zero a
  have : omegaPow q (-a) * omegaPow q a = star (omegaPow q a) * omegaPow q a := by rw [h1, h2]
  exact mul_right_cancel₀ hne this

theorem om_sub (a b : ZMod q) : omegaPow q (a - b) = omegaPow q a * star (omegaPow q b) := by
  rw [sub_eq_add_neg, om_add, om_neg]

theorem om_eq_one (a : ZMod q) (h : omegaPow q a = 1) : a = 0 := by
  unfold omegaPow at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e : (a.val : ℂ) = k * q := by
    have := hk
    field_simp at this
    linear_combination this
  have e' : (a.val : ℤ) = k * q := by exact_mod_cast e
  have hlt : a.val < q := ZMod.val_lt a
  have hk0 : k = 0 := by
    have hq0 : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h0 : (0 : ℤ) ≤ a.val := by exact_mod_cast Nat.zero_le _
    have h1 : (a.val : ℤ) < q := by exact_mod_cast hlt
    rcases lt_trichotomy k 0 with hk | hk | hk
    · nlinarith
    · exact hk
    · nlinarith
  rw [hk0, zero_mul] at e'
  have : a.val = 0 := by exact_mod_cast e'
  exact (ZMod.val_eq_zero a).mp this

theorem om_inj {a b : ZMod q} (h : omegaPow q a = omegaPow q b) : a = b := by
  have : omegaPow q (a - b) = 1 := by
    rw [om_sub, h, mul_comm, om_star_mul]
  exact sub_eq_zero.mp (om_eq_one _ this)

theorem om_nsmul (a : ZMod q) (k : ℕ) : omegaPow q (k • a) = (omegaPow q a) ^ k := by
  induction k with
  | zero => simp [om_zero]
  | succ m ih => rw [succ_nsmul, om_add, ih, pow_succ]

theorem om_sum {ι : Type} (s : Finset ι) (f : ι → ZMod q) :
    omegaPow q (∑ i ∈ s, f i) = ∏ i ∈ s, omegaPow q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [om_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, om_add, ih]

theorem sum_zmod_val (f : ℕ → ℂ) : ∑ s : ZMod q, f s.val = ∑ k ∈ Finset.range q, f k := by
  refine Finset.sum_nbij' (fun s => s.val) (fun k => (k : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro s _; exact Finset.mem_range.mpr (ZMod.val_lt s)
  · intro k _; exact Finset.mem_univ _
  · intro s _; exact ZMod.natCast_zmod_val s
  · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
  · intro s _; rfl

theorem char_sum1 (c : ZMod q) :
    ∑ s : ZMod q, omegaPow q (c * s) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [om_zero, ZMod.card]
  · have e : ∀ s : ZMod q, omegaPow q (c * s) = (omegaPow q c) ^ s.val := by
      intro s
      rw [← om_nsmul]
      congr 1
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    simp only [e]
    rw [sum_zmod_val (fun k => (omegaPow q c) ^ k)]
    have hne : omegaPow q c ≠ 1 := fun h => hc (om_eq_one c h)
    rw [geom_sum_eq hne]
    have : (omegaPow q c) ^ q = 1 := by
      rw [← om_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, om_zero]
    rw [this, sub_self, zero_div]

end omega

/-! ## Dot products -/

section dot
variable {n q : ℕ} [NeZero q]

theorem zdot_add_r (z s t : Qudits n q) : zdot z (s + t) = zdot z s + zdot z t := by
  simp [zdot, mul_add, Finset.sum_add_distrib]

theorem zdot_add_l (z z' t : Qudits n q) : zdot (z + z') t = zdot z t + zdot z' t := by
  simp [zdot, add_mul, Finset.sum_add_distrib]

theorem zdot_comm (z t : Qudits n q) : zdot z t = zdot t z := by
  simp [zdot, mul_comm]

theorem zdot_neg_r (z t : Qudits n q) : zdot z (-t) = -zdot z t := by
  simp [zdot, Finset.sum_neg_distrib]

theorem zdot_neg_l (z t : Qudits n q) : zdot (-z) t = -zdot z t := by
  simp [zdot, Finset.sum_neg_distrib]

theorem zdot_zero_l (t : Qudits n q) : zdot 0 t = 0 := by simp [zdot]

theorem zdot_sub_l (z z' t : Qudits n q) : zdot (z - z') t = zdot z t - zdot z' t := by
  simp [zdot, sub_mul, Finset.sum_sub_distrib]

theorem zdot_sub_r (z s t : Qudits n q) : zdot z (s - t) = zdot z s - zdot z t := by
  simp [zdot, mul_sub, Finset.sum_sub_distrib]

theorem zdot_smul_l (c : ZMod q) (z t : Qudits n q) : zdot (c • z) t = c * zdot z t := by
  simp [zdot, Finset.mul_sum, mul_assoc]

theorem zdot_zero_r (t : Qudits n q) : zdot t 0 = 0 := by simp [zdot]

theorem char_sum (z : Qudits n q) :
    ∑ t : Qudits n q, omegaPow q (zdot z t) = if z = 0 then (q : ℂ) ^ n else 0 := by
  have e : ∀ t : Qudits n q, omegaPow q (zdot z t) = ∏ i, omegaPow q (z i * t i) := by
    intro t; unfold zdot; rw [om_sum]
  simp only [e]
  rw [← Fintype.prod_sum (fun i s => omegaPow q (z i * s))]
  simp only [char_sum1]
  by_cases hz : z = 0
  · subst hz; simp
  · rw [if_neg hz]
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end dot

/-! ## Weyl operators -/

section weyl
variable {n q : ℕ} [NeZero q]

theorem card_qudits : (Fintype.card (Qudits n q) : ℂ) = (q : ℂ) ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl

theorem Z_mul (z z' : Qudits n q) : weylZ z * weylZ z' = weylZ (z + z') := by
  ext s t
  simp only [weylZ, Matrix.mul_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  by_cases h : s = t
  · subst h; simp [zdot_add_l, om_add]
  · simp [h]

theorem Z_zero : weylZ (0 : Qudits n q) = 1 := by
  ext s t; simp [weylZ, Matrix.one_apply, zdot_zero_l, om_zero]

theorem X_mul (x y : Qudits n q) : weylX x * weylX y = weylX (x + y) := by
  ext s t
  simp only [weylX, Matrix.mul_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : s = t + (x + y)
  · simp [h, add_assoc, add_comm x y, add_left_comm]
  · have : ¬ s = t + y + x := by intro h'; apply h; rw [h']; abel
    simp [h, this]

theorem X_zero : weylX (0 : Qudits n q) = 1 := by
  ext s t; simp [weylX, Matrix.one_apply]

theorem X_Z (x z : Qudits n q) :
    weylX x * weylZ z = omegaPow q (-zdot z x) • (weylZ z * weylX x) := by
  ext s t
  simp only [weylZ, weylX, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  by_cases h : s = t + x
  · subst h
    simp only [if_true]
    rw [← om_add]; congr 1; rw [zdot_add_r]; ring
  · simp [h]

theorem star_Z (z : Qudits n q) : star (weylZ z) = weylZ (-z) := by
  ext s t
  simp only [weylZ, Matrix.star_apply]
  by_cases h : s = t
  · subst h; simp [om_neg, zdot_neg_l]
  · simp [h, Ne.symm h]

theorem star_X (x : Qudits n q) : star (weylX x) = weylX (-x) := by
  ext s t
  simp only [weylX, Matrix.star_apply]
  by_cases h : s = t + -x
  · subst h; simp
  · have : ¬ t = s + x := by intro h'; apply h; rw [h']; abel
    rw [if_neg h, if_neg this]; simp

theorem T_def (z x : Qudits n q) :
    weylT z x = omegaPow q (-(2 : ZMod q)⁻¹ * zdot z x) • (weylZ z * weylX x) := rfl

theorem T_mul (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x z' x' : Qudits n q) :
    weylT z x * weylT z' x' =
      omegaPow q ((2 : ZMod q)⁻¹ * (zdot z x' - zdot x z')) • weylT (z + z') (x + x') := by
  rw [T_def, T_def, T_def, smul_mul_smul_comm, smul_smul]
  have e : weylZ z * weylX x * (weylZ z' * weylX x') =
      omegaPow q (-zdot z' x) • (weylZ (z + z') * weylX (x + x')) := by
    calc weylZ z * weylX x * (weylZ z' * weylX x')
        = weylZ z * (weylX x * weylZ z') * weylX x' := by simp only [mul_assoc]
      _ = _ := by
          rw [X_Z, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, Z_mul, mul_assoc, X_mul]
  rw [e, smul_smul, ← om_add, ← om_add, ← om_add]
  congr 2
  simp only [zdot_add_l, zdot_add_r]
  rw [zdot_comm x z']
  linear_combination (zdot z' x) * h2

theorem T_zero : weylT (0 : Qudits n q) 0 = 1 := by
  rw [T_def, zdot_zero_l, mul_zero, om_zero, one_smul, Z_zero, X_zero, one_mul]

theorem star_T (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x : Qudits n q) :
    star (weylT z x) = weylT (-z) (-x) := by
  rw [T_def, T_def, star_smul, star_mul, star_Z, star_X, X_Z, smul_smul, ← om_neg, ← om_add]
  congr 2
  simp only [zdot_neg_l, zdot_neg_r, neg_neg]
  linear_combination (zdot z x) * h2

theorem T_unit (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x : Qudits n q) :
    star (weylT z x) * weylT z x = 1 := by
  rw [star_T h2, T_mul h2, neg_add_cancel, neg_add_cancel, T_zero]
  have : zdot (-z) x - zdot (-x) z = 0 := by rw [zdot_neg_l, zdot_neg_l, zdot_comm x z]; ring
  rw [this, mul_zero, om_zero, one_smul]

theorem T_unit' (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x : Qudits n q) :
    weylT z x * star (weylT z x) = 1 := by
  have h := T_unit h2 (-z) (-x)
  rw [star_T h2, neg_neg, neg_neg] at h
  rw [star_T h2]; exact h

theorem trace_ZX (z x : Qudits n q) :
    (weylZ z * weylX x).trace = if z = 0 ∧ x = 0 then (q : ℂ) ^ n else 0 := by
  have hdiag : ∀ t, (weylZ z * weylX x) t t = if x = 0 then omegaPow q (zdot z t) else 0 := by
    intro t
    rw [Matrix.mul_apply, Finset.sum_eq_single t]
    · simp only [weylZ, weylX, if_true]
      by_cases hx : x = 0
      · subst hx; simp
      · have : ¬ t = t + x := by
          intro h; apply hx
          have := congrArg (· - t) h; simpa using this.symm
        simp [hx, this]
    · intro r _ hr; simp [weylZ, Ne.symm hr]
    · simp
  rw [Matrix.trace]; simp only [Matrix.diag, hdiag]
  by_cases hx : x = 0
  · simp only [hx, if_true, and_true]; rw [char_sum]
  · simp [hx]

theorem trace_T (z x : Qudits n q) :
    (weylT z x).trace = if z = 0 ∧ x = 0 then (q : ℂ) ^ n else 0 := by
  rw [T_def, Matrix.trace_smul, trace_ZX, smul_eq_mul]
  split_ifs with h
  · rw [h.2, zdot_zero_r, mul_zero, om_zero, one_mul]
  · rw [mul_zero]

end weyl

/-! ## Phase-space point operators -/

section point
variable {n q : ℕ} [NeZero q]

theorem T_apply (z x s t : Qudits n q) :
    weylT z x s t = if s = t + x then omegaPow q (-(2 : ZMod q)⁻¹ * zdot z x + zdot z s) else 0 := by
  rw [T_def, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single s]
  · simp only [weylZ, weylX, if_true, smul_eq_mul]
    split_ifs <;> simp [om_add]
  · intro r _ hr; simp [weylZ, Ne.symm hr]
  · simp

theorem point_apply (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x s t : Qudits n q) :
    pointOp ((z, x) : PhaseSpace n q) s t =
      if s + t = x + x then omegaPow q (zdot z (s - t)) else 0 := by
  have hd : (Fintype.card (Qudits n q) : ℂ) ≠ 0 := by
    rw [card_qudits]; exact pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  unfold pointOp
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hst : ∀ v : PhaseSpace n q, star (weylT v.1 v.2) = weylT (-v.1) (-v.2) :=
    fun v => star_T h2 v.1 v.2
  simp only [hst, T_apply]
  rw [Fintype.sum_prod_type]
  -- collapse the `x`-sum: `s = t + -b` iff `b = t - s`
  have hcol : ∀ a : Qudits n q, ∑ b : Qudits n q, omegaPow q (-symp ((z, x) : PhaseSpace n q) (a, b)) *
      (if s = t + -b then omegaPow q (-(2 : ZMod q)⁻¹ * zdot (-a) (-b) + zdot (-a) s) else 0) =
      omegaPow q (-symp ((z, x) : PhaseSpace n q) (a, t - s)) *
        omegaPow q (-(2 : ZMod q)⁻¹ * zdot (-a) (-(t - s)) + zdot (-a) s) := by
    intro a
    rw [Finset.sum_eq_single (t - s)]
    · rw [if_pos (by abel)]
    · intro b _ hb
      rw [if_neg (by intro h; apply hb; rw [h]; abel), mul_zero]
    · simp
  simp only [hcol]
  have he : ∀ a : Qudits n q, omegaPow q (-symp ((z, x) : PhaseSpace n q) (a, t - s)) *
      omegaPow q (-(2 : ZMod q)⁻¹ * zdot (-a) (-(t - s)) + zdot (-a) s) =
      omegaPow q (zdot z (s - t)) *
        omegaPow q (zdot (x - (2 : ZMod q)⁻¹ • (t - s) - s) a) := by
    intro a
    rw [← om_add, ← om_add]
    congr 1
    unfold symp
    simp only [zdot_sub_l, zdot_sub_r, zdot_smul_l, zdot_neg_l, zdot_neg_r, neg_neg]
    rw [zdot_comm t a, zdot_comm s a]
    ring
  simp only [he, ← Finset.mul_sum]
  rw [show (∑ a : Qudits n q, omegaPow q (zdot (x - (2 : ZMod q)⁻¹ • (t - s) - s) a)) =
      ∑ a : Qudits n q, omegaPow q (zdot a (x - (2 : ZMod q)⁻¹ • (t - s) - s)) from
      Finset.sum_congr rfl (fun a _ => by rw [zdot_comm])]
  -- the above rewrite uses `zdot_comm`; now use the character sum in the second slot
  rw [show (∑ a : Qudits n q, omegaPow q (zdot a (x - (2 : ZMod q)⁻¹ • (t - s) - s))) =
      ∑ a : Qudits n q, omegaPow q (zdot (x - (2 : ZMod q)⁻¹ • (t - s) - s) a) from
      Finset.sum_congr rfl (fun a _ => by rw [zdot_comm]), char_sum]
  have hiff : (x - (2 : ZMod q)⁻¹ • (t - s) - s = 0) ↔ (s + t = x + x) := by
    constructor
    · intro h; funext i; have := congrFun h i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.add_apply]
      linear_combination (-2 : ZMod q) * this + (s i - t i) * h2
    · intro h; funext i; have := congrFun h i
      simp only [Pi.add_apply] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (-(2 : ZMod q)⁻¹) * this + (s i - x i) * h2
  by_cases hc : s + t = x + x
  · rw [if_pos (hiff.mpr hc), if_pos hc, card_qudits]
    have hq : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
    rw [mul_comm (omegaPow q (zdot z (s - t))), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; ring

end point

/-! ## Point operators: traces, conjugations -/

section point2
variable {n q : ℕ} [NeZero q]

theorem two_ne (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) {x y : Qudits n q} :
    x + x = y + y ↔ x = y := by
  constructor
  · intro h; funext i; have := congrFun h i; simp only [Pi.add_apply] at this
    linear_combination ((2 : ZMod q)⁻¹) * this + (y i - x i) * h2
  · intro h; rw [h]

theorem point_herm (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (u : PhaseSpace n q) :
    (pointOp u)ᴴ = pointOp u := by
  obtain ⟨z, x⟩ := u
  ext s t
  rw [Matrix.conjTranspose_apply, point_apply h2, point_apply h2]
  by_cases h : s + t = x + x
  · rw [if_pos (by rw [add_comm]; exact h), if_pos h, ← om_neg, ← zdot_neg_r, neg_sub]
  · rw [if_neg (by rw [add_comm]; exact h), if_neg h, star_zero]

theorem trace_point (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (u : PhaseSpace n q) :
    (pointOp u).trace = 1 := by
  obtain ⟨z, x⟩ := u
  rw [Matrix.trace]
  simp only [Matrix.diag, point_apply h2, two_ne h2, sub_self, zdot_zero_r, om_zero]
  rw [Finset.sum_ite_eq']; simp

theorem star_zeroKet : star (zeroKet n q) = zeroKet n q := by
  funext i; simp only [zeroKet, Pi.star_apply]; split_ifs <;> simp

theorem trace_proj_zeroKet (A : Matrix (Qudits n q) (Qudits n q) ℂ) :
    (A * proj (zeroKet n q)).trace = A 0 0 := by
  unfold proj
  rw [star_zeroKet, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp [dotProduct, Matrix.mulVec, zeroKet]

theorem point_zeroKet (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x : Qudits n q) :
    (pointOp ((z, x) : PhaseSpace n q) * proj (zeroKet n q)).trace = if x = 0 then 1 else 0 := by
  rw [trace_proj_zeroKet, point_apply h2]
  have : ((0 : Qudits n q) + 0 = x + x) ↔ x = 0 := by
    rw [show (0 : Qudits n q) + 0 = 0 + 0 by rfl, eq_comm, two_ne h2]
  by_cases hx : x = 0
  · rw [if_pos (this.mpr hx), if_pos hx, sub_self, zdot_zero_r, om_zero]
  · rw [if_neg (fun h => hx (this.mp h)), if_neg hx]

theorem conj_X_apply (b : Qudits n q) (M : Matrix (Qudits n q) (Qudits n q) ℂ) (s t : Qudits n q) :
    (star (weylX b) * M * weylX b) s t = M (s + b) (t + b) := by
  rw [star_X, Matrix.mul_apply, Finset.sum_eq_single (t + b)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (s + b)]
    · simp [weylX]
    · intro r _ hr; simp only [weylX]; rw [if_neg (by intro h; apply hr; rw [h]; abel)]; simp
    · simp
  · intro r _ hr; simp only [weylX]; rw [if_neg hr]; simp
  · simp

theorem conj_Z_apply (a : Qudits n q) (M : Matrix (Qudits n q) (Qudits n q) ℂ) (s t : Qudits n q) :
    (star (weylZ a) * M * weylZ a) s t = omegaPow q (zdot a (t - s)) * M s t := by
  rw [star_Z, Matrix.mul_apply, Finset.sum_eq_single t]
  · rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · simp only [weylZ, if_true]
      rw [zdot_neg_l, zdot_sub_r, om_sub, om_neg]; ring
    · intro r _ hr; simp [weylZ, Ne.symm hr]
    · simp
  · intro r _ hr; simp [weylZ, hr]
  · simp

theorem conj_T (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (a b z x : Qudits n q) :
    star (weylT a b) * pointOp ((z, x) : PhaseSpace n q) * weylT a b =
      pointOp ((z - a, x - b) : PhaseSpace n q) := by
  have e : star (weylT a b) * pointOp ((z, x) : PhaseSpace n q) * weylT a b =
      star (weylX b) * (star (weylZ a) * pointOp ((z, x) : PhaseSpace n q) * weylZ a) * weylX b := by
    rw [T_def, star_smul, star_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, om_star_mul, om_mul_star, one_smul]
    simp only [mul_assoc]
  rw [e]
  ext s t
  rw [conj_X_apply, conj_Z_apply, point_apply h2, point_apply h2]
  have hc : (s + b + (t + b) = x + x) ↔ (s + t = (x - b) + (x - b)) := by
    constructor
    · intro h; rw [show s + t = (s + b + (t + b)) - b - b by abel, h]; abel
    · intro h; rw [show s + b + (t + b) = (s + t) + b + b by abel, h]; abel
  by_cases h : s + b + (t + b) = x + x
  · rw [if_pos h, if_pos (hc.mp h), ← om_add]
    congr 1
    rw [show t + b - (s + b) = t - s by abel, show s + b - (t + b) = s - t by abel, zdot_sub_l,
      zdot_sub_r a t s, zdot_sub_r a s t]
    ring
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h')), mul_zero]

theorem trace_point_mul (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (u v : PhaseSpace n q) :
    (pointOp u * pointOp v).trace = if u = v then (q : ℂ) ^ n else 0 := by
  obtain ⟨z, x⟩ := u
  obtain ⟨z', x'⟩ := v
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, point_apply h2]
  -- inner sum over `r`: forced `r = x + x - s` and `x = x'`
  have hinner : ∀ s : Qudits n q, (∑ r : Qudits n q,
      (if s + r = x + x then omegaPow q (zdot z (s - r)) else 0) *
        (if r + s = x' + x' then omegaPow q (zdot z' (r - s)) else 0)) =
      if x = x' then omegaPow q (zdot (z - z') (s - (x + x - s))) else 0 := by
    intro s
    rw [Finset.sum_eq_single (x + x - s)]
    · have h1 : s + (x + x - s) = x + x := by abel
      have h3 : x + x - s + s = x + x := by abel
      rw [if_pos h1, h3]
      by_cases hx : x = x'
      · subst hx
        rw [if_pos rfl, if_pos rfl, ← om_add]
        congr 1
        rw [zdot_sub_l, zdot_sub_r z' (x + x - s) s, zdot_sub_r z' s (x + x - s)]; ring
      · have hne : ¬ (x + x = x' + x') := fun h => hx ((two_ne h2).mp h)
        rw [if_neg hne, if_neg hx, mul_zero]
    · intro r _ hr
      have : ¬ (s + r = x + x) := by intro h; apply hr; rw [← h]; abel
      rw [if_neg this, zero_mul]
    · simp
  simp only [hinner]
  by_cases hx : x = x'
  · subst hx
    simp only [if_true]
    have e : ∀ s : Qudits n q, omegaPow q (zdot (z - z') (s - (x + x - s))) =
        omegaPow q (zdot (z - z') (-(x + x))) * omegaPow q (zdot ((2 : ZMod q) • (z - z')) s) := by
      intro s
      rw [← om_add]; congr 1
      rw [show s - (x + x - s) = -(x + x) + (s + s) by abel, zdot_add_r, zdot_add_r, zdot_smul_l]
      ring
    simp only [e]
    rw [← Finset.mul_sum, char_sum]
    by_cases hz : z = z'
    · subst hz; simp [zdot_zero_l, om_zero]
    · have : (2 : ZMod q) • (z - z') ≠ 0 := by
        intro h; apply hz
        have h' : (2 : ZMod q)⁻¹ • ((2 : ZMod q) • (z - z')) = 0 := by rw [h, smul_zero]
        rw [smul_smul, mul_comm, h2, one_smul] at h'
        exact sub_eq_zero.mp h'
      rw [if_neg this, mul_zero, if_neg (by intro h; apply hz; exact (Prod.mk.inj h).1)]
  · simp only [if_neg hx, Finset.sum_const_zero]
    rw [if_neg (by intro h; apply hx; exact (Prod.mk.inj h).2)]

end point2

/-! ## Clifford covariance of the point operators -/

section cov
variable {n q : ℕ} [NeZero q]

/-- `T_v` as a unitary. -/
def Tu (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (v : PhaseSpace n q) :
    unitaryGroup (Qudits n q) ℂ :=
  ⟨weylT v.1 v.2, by rw [Matrix.mem_unitaryGroup_iff]; exact T_unit' h2 v.1 v.2⟩

theorem Tu_mem (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (v : PhaseSpace n q) :
    Tu h2 v ∈ hwSet n q := ⟨0, v.1, v.2, by simp [Tu, om_zero]⟩

theorem hw_finite : (hwSet n q).Finite := by
  have hsub : hwSet n q ⊆ (fun U : unitaryGroup (Qudits n q) ℂ => (U : Matrix (Qudits n q) (Qudits n q) ℂ)) ⁻¹'
      Set.range (fun p : ZMod q × PhaseSpace n q => omegaPow q p.1 • weylT p.2.1 p.2.2) := by
    rintro U ⟨a, z, x, h⟩; exact ⟨(a, z, x), h.symm⟩
  exact Set.Finite.subset ((Set.finite_range _).preimage Subtype.val_injective.injOn) hsub

theorem closure_conj (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (g : unitaryGroup (Qudits n q) ℂ)
    (hg : g ∈ (cliffordQ n q).topologicalClosure) (v : PhaseSpace n q) :
    g * Tu h2 v * g⁻¹ ∈ hwSet n q := by
  have hcl : IsClosed {g : unitaryGroup (Qudits n q) ℂ | g * Tu h2 v * g⁻¹ ∈ hwSet n q} :=
    hw_finite.isClosed.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
  have hsub : ((cliffordQ n q : Subgroup _) : Set (unitaryGroup (Qudits n q) ℂ)) ⊆
      {g | g * Tu h2 v * g⁻¹ ∈ hwSet n q} := by
    intro g hg
    rw [SetLike.mem_coe, cliffordQ, Subgroup.mem_set_normalizer_iff] at hg
    exact (hg (Tu h2 v)).mp (Tu_mem h2 v)
  have := closure_minimal hsub hcl
  have hg' : g ∈ closure ((cliffordQ n q : Subgroup _) : Set (unitaryGroup (Qudits n q) ℂ)) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hg
  exact this hg'

theorem T_unique (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (a b : ZMod q) (v w : PhaseSpace n q)
    (h : omegaPow q a • weylT v.1 v.2 = omegaPow q b • weylT w.1 w.2) : v = w ∧ a = b := by
  have key := congrArg (fun M => (star (weylT v.1 v.2) * M).trace) h
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at key
  rw [T_unit h2, Matrix.trace_one, card_qudits, star_T h2, T_mul h2, Matrix.trace_smul, trace_T,
    smul_eq_mul] at key
  have hq : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  by_cases hc : -v.1 + w.1 = 0 ∧ -v.2 + w.2 = 0
  · have hvw : v = w := by
      obtain ⟨h1, h3⟩ := hc
      exact Prod.ext (by rw [neg_add_eq_zero] at h1; exact h1) (by rw [neg_add_eq_zero] at h3; exact h3)
    subst hvw
    refine ⟨rfl, ?_⟩
    rw [if_pos hc] at key
    have hz : zdot (-v.1) v.2 - zdot (-v.2) v.1 = 0 := by
      rw [zdot_neg_l, zdot_neg_l, zdot_comm v.2 v.1]; ring
    rw [hz, mul_zero, om_zero, one_mul] at key
    exact om_inj (mul_right_cancel₀ hq key)
  · rw [if_neg hc, mul_zero, mul_zero] at key
    exact absurd key (mul_ne_zero (om_ne_zero a) hq)

theorem symp_add_l (u u' v : PhaseSpace n q) : symp (u + u') v = symp u v + symp u' v := by
  unfold symp; simp only [Prod.fst_add, Prod.snd_add, zdot_add_l]; ring

theorem symp_anti (u v : PhaseSpace n q) : symp v u = -symp u v := by
  unfold symp; rw [zdot_comm v.1 u.2, zdot_comm v.2 u.1]; ring

theorem conj_struct (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (g : unitaryGroup (Qudits n q) ℂ)
    (c : PhaseSpace n q → ZMod q) (π : PhaseSpace n q → PhaseSpace n q)
    (hcπ : ∀ v, (g : Matrix (Qudits n q) (Qudits n q) ℂ) * weylT v.1 v.2 *
      star (g : Matrix (Qudits n q) (Qudits n q) ℂ) = omegaPow q (c v) • weylT (π v).1 (π v).2) :
    (∀ v w, c (v + w) = c v + c w) ∧ (∀ v w, symp (π v) (π w) = symp v w) ∧
      Function.Injective π := by
  set G : Matrix (Qudits n q) (Qudits n q) ℂ := (g : Matrix (Qudits n q) (Qudits n q) ℂ)
  have h1 : star G * G = 1 := Matrix.mem_unitaryGroup_iff'.mp g.2
  have h3 : G * star G = 1 := Matrix.mem_unitaryGroup_iff.mp g.2
  have hpair : ∀ v w : PhaseSpace n q, π (v + w) = π v + π w ∧
      (2 : ZMod q)⁻¹ * symp v w + c (v + w) = c v + c w + (2 : ZMod q)⁻¹ * symp (π v) (π w) := by
    intro v w
    have e1 : G * (weylT v.1 v.2 * weylT w.1 w.2) * star G =
        (G * weylT v.1 v.2 * star G) * (G * weylT w.1 w.2 * star G) := by
      calc G * (weylT v.1 v.2 * weylT w.1 w.2) * star G
          = G * weylT v.1 v.2 * 1 * weylT w.1 w.2 * star G := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← h1]; simp only [mul_assoc]
    have eL : G * (weylT v.1 v.2 * weylT w.1 w.2) * star G =
        omegaPow q ((2 : ZMod q)⁻¹ * symp v w + c (v + w)) • weylT (π (v + w)).1 (π (v + w)).2 := by
      rw [T_mul h2, Matrix.mul_smul, Matrix.smul_mul]
      have := hcπ (v + w)
      simp only [Prod.fst_add, Prod.snd_add] at this
      rw [this, smul_smul, ← om_add]; rfl
    have eR : (G * weylT v.1 v.2 * star G) * (G * weylT w.1 w.2 * star G) =
        omegaPow q (c v + c w + (2 : ZMod q)⁻¹ * symp (π v) (π w)) •
          weylT (π v + π w).1 (π v + π w).2 := by
      rw [hcπ v, hcπ w, Matrix.smul_mul, Matrix.mul_smul, smul_smul, T_mul h2, smul_smul, ← om_add,
        ← om_add]; rfl
    rw [eL, eR] at e1
    exact T_unique h2 _ _ _ _ e1
  have hsymp : ∀ v w, symp (π v) (π w) = symp v w := by
    intro v w
    have a1 := (hpair v w).2
    have a2 := (hpair w v).2
    rw [add_comm w v, symp_anti v w, symp_anti (π v) (π w)] at a2
    have : (2 : ZMod q) * (2 : ZMod q)⁻¹ * symp (π v) (π w) = 2 * (2 : ZMod q)⁻¹ * symp v w := by
      linear_combination a2 - a1
    rw [h2, one_mul, one_mul] at this; exact this
  refine ⟨fun v w => ?_, hsymp, ?_⟩
  · have a1 := (hpair v w).2; rw [hsymp] at a1; linear_combination a1
  · intro v w hvw
    have back : ∀ u : PhaseSpace n q, weylT u.1 u.2 = star G * (G * weylT u.1 u.2 * star G) * G := by
      intro u
      calc weylT u.1 u.2 = (star G * G) * weylT u.1 u.2 * (star G * G) := by rw [h1]; simp
        _ = _ := by simp only [mul_assoc]
    have ev : weylT v.1 v.2 = omegaPow q (c v) • (star G * weylT (π v).1 (π v).2 * G) := by
      rw [back v, hcπ v, Matrix.mul_smul, Matrix.smul_mul]
    have ew : weylT w.1 w.2 = omegaPow q (c w) • (star G * weylT (π v).1 (π v).2 * G) := by
      rw [back w, hcπ w, hvw, Matrix.mul_smul, Matrix.smul_mul]
    have : omegaPow q (c w) • weylT v.1 v.2 = omegaPow q (c v) • weylT w.1 w.2 := by
      rw [ev, ew, smul_smul, smul_smul, mul_comm]
    exact (T_unique h2 _ _ v w this).1

end cov

section cov2
variable {n q : ℕ} [NeZero q]

theorem zmod_smul_eq (k : ZMod q) (f : PhaseSpace n q) : k • f = k.val • f := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  rw [Nat.cast_smul_eq_nsmul]

theorem char_rep (c : PhaseSpace n q → ZMod q) (hc : ∀ v w, c (v + w) = c v + c w) :
    ∃ a0 : PhaseSpace n q, ∀ v, c v = symp a0 v := by
  let C : PhaseSpace n q →+ ZMod q := AddMonoidHom.mk' c hc
  have hsm : ∀ (k : ZMod q) (u : PhaseSpace n q), c (k • u) = k * c u := by
    intro k u
    rw [zmod_smul_eq]
    have : c (k.val • u) = k.val • c u := map_nsmul C k.val u
    rw [this, nsmul_eq_mul, ZMod.natCast_zmod_val]
  let eZ : Fin n → PhaseSpace n q := fun i => (Pi.single i 1, 0)
  let eX : Fin n → PhaseSpace n q := fun i => (0, Pi.single i 1)
  refine ⟨(fun i => c (eX i), fun i => -c (eZ i)), fun v => ?_⟩
  have hv : v = ∑ i, (v.1 i • eZ i + v.2 i • eX i) := by
    refine Prod.ext ?_ ?_
    · funext j
      simp only [eZ, eX, Prod.fst_sum, Prod.fst_add, Prod.smul_fst, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.fst_zero,
        Pi.zero_apply, add_zero]
      simp
    · funext j
      simp only [eZ, eX, Prod.snd_sum, Prod.snd_add, Prod.smul_snd, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.snd_zero,
        Pi.zero_apply, zero_add]
      simp
  have hcsum : c v = ∑ i, (v.1 i * c (eZ i) + v.2 i * c (eX i)) := by
    conv_lhs => rw [hv]
    have : c (∑ i, (v.1 i • eZ i + v.2 i • eX i)) = ∑ i, c (v.1 i • eZ i + v.2 i • eX i) :=
      map_sum C _ _
    rw [this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc, hsm, hsm]
  rw [hcsum]
  unfold symp zdot
  simp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem cov (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (g : unitaryGroup (Qudits n q) ℂ)
    (hg : ∀ v, g * Tu h2 v * g⁻¹ ∈ hwSet n q) :
    ∃ P : PhaseSpace n q → PhaseSpace n q, Function.Bijective P ∧
      ∀ u, (g : Matrix (Qudits n q) (Qudits n q) ℂ) * pointOp u *
        star (g : Matrix (Qudits n q) (Qudits n q) ℂ) = pointOp (P u) := by
  have hdec : ∀ v : PhaseSpace n q, ∃ (a : ZMod q) (w : PhaseSpace n q),
      (g : Matrix (Qudits n q) (Qudits n q) ℂ) * weylT v.1 v.2 *
        star (g : Matrix (Qudits n q) (Qudits n q) ℂ) = omegaPow q a • weylT w.1 w.2 := by
    intro v
    obtain ⟨a, z, x, h⟩ := hg v
    exact ⟨a, (z, x), by rw [← h]; rfl⟩
  choose c π hcπ using hdec
  obtain ⟨hc, hsymp, hinj⟩ := conj_struct h2 g c π hcπ
  obtain ⟨a0, ha0⟩ := char_rep c hc
  have hbij : Function.Bijective π := Finite.injective_iff_bijective.mp hinj
  refine ⟨fun u => π (u + a0), hbij.comp (Equiv.addRight a0).bijective, fun u => ?_⟩
  unfold pointOp
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  have e : ∀ v : PhaseSpace n q, (g : Matrix (Qudits n q) (Qudits n q) ℂ) *
      (omegaPow q (-symp u v) • star (weylT v.1 v.2)) * star (g : Matrix (Qudits n q) (Qudits n q) ℂ) =
      omegaPow q (-symp (π (u + a0)) (π v)) • star (weylT (π v).1 (π v).2) := by
    intro v
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have h' : (g : Matrix (Qudits n q) (Qudits n q) ℂ) * star (weylT v.1 v.2) *
        star (g : Matrix (Qudits n q) (Qudits n q) ℂ) =
        star ((g : Matrix (Qudits n q) (Qudits n q) ℂ) * weylT v.1 v.2 *
          star (g : Matrix (Qudits n q) (Qudits n q) ℂ)) := by
      rw [star_mul, star_mul, star_star, mul_assoc]
    rw [h', hcπ v, star_smul, smul_smul, ← om_neg, ← om_add, hsymp, symp_add_l, ← ha0]
    congr 2; ring
  simp only [e]
  exact hbij.sum_comp (fun w => omegaPow q (-symp (π (u + a0)) w) • star (weylT w.1 w.2))

theorem cov_closure (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (g : unitaryGroup (Qudits n q) ℂ)
    (hg : g ∈ (cliffordQ n q).topologicalClosure) :
    ∃ P : PhaseSpace n q → PhaseSpace n q, Function.Bijective P ∧
      ∀ u, star (g : Matrix (Qudits n q) (Qudits n q) ℂ) * pointOp u *
        (g : Matrix (Qudits n q) (Qudits n q) ℂ) = pointOp (P u) := by
  have hg' : g⁻¹ ∈ (cliffordQ n q).topologicalClosure := (cliffordQ n q).topologicalClosure.inv_mem hg
  obtain ⟨P, hP, hPu⟩ := cov h2 g⁻¹ (fun v => closure_conj h2 g⁻¹ hg' v)
  refine ⟨P, hP, fun u => ?_⟩
  have := hPu u
  have e1 : ((g⁻¹ : unitaryGroup (Qudits n q) ℂ) : Matrix (Qudits n q) (Qudits n q) ℂ) =
      star (g : Matrix (Qudits n q) (Qudits n q) ℂ) := rfl
  rw [e1, star_star] at this
  exact this

end cov2
theorem haarProb_isProb {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := by
  unfold haarProb
  have h : (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) Set.univ = 1 := by
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
    simpa using this
  haveI : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) :=
    ⟨h⟩
  exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

theorem haarProb_integral_mul_left {D : Type} [Fintype D] [DecidableEq D]
    (G : Subgroup (unitaryGroup D ℂ)) (h : unitaryGroup D ℂ) (hh : h ∈ G)
    (f : unitaryGroup D ℂ → ℝ) (hf : Continuous f) :
    ∫ U, f (h * U) ∂(haarProb G) = ∫ U, f U ∂(haarProb G) := by
  unfold haarProb
  have hm : Measurable (Subtype.val : G.topologicalClosure → unitaryGroup D ℂ) := measurable_subtype_coe
  have hm2 : Measurable (fun U : unitaryGroup D ℂ => f (h * U)) :=
    (hf.comp (continuous_const.mul continuous_id)).measurable
  rw [integral_map hm.aemeasurable hm2.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  let g : G.topologicalClosure := ⟨h, G.le_topologicalClosure hh⟩
  have := MeasureTheory.integral_mul_left_eq_self (μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) (fun U : G.topologicalClosure => f (U : unitaryGroup D ℂ)) g
  simpa [g] using this

theorem haarProb_integral_congr {D : Type} [Fintype D] [DecidableEq D]
    (G : Subgroup (unitaryGroup D ℂ)) (f g : unitaryGroup D ℂ → ℝ) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ U ∈ G.topologicalClosure, f U = g U) :
    ∫ U, f U ∂(haarProb G) = ∫ U, g U ∂(haarProb G) := by
  unfold haarProb
  have hm : Measurable (Subtype.val : G.topologicalClosure → unitaryGroup D ℂ) := measurable_subtype_coe
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => h x.1 x.2))


/-! ## Averaging over the finite translation families -/

theorem haar_avg {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι]
    (G : Subgroup (unitaryGroup D ℂ)) (hs : ι → unitaryGroup D ℂ) (hmem : ∀ i, hs i ∈ G)
    (f : unitaryGroup D ℂ → ℝ) (hf : Continuous f) (C : ℝ)
    (hC : ∀ U ∈ G.topologicalClosure, ∑ i, f (hs i * U) = C) :
    (Fintype.card ι : ℝ) * ∫ U, f U ∂(haarProb G) = C := by
  haveI := haarProb_isProb G
  have h1 : ∀ i, ∫ U, f (hs i * U) ∂(haarProb G) = ∫ U, f U ∂(haarProb G) :=
    fun i => haarProb_integral_mul_left G (hs i) (hmem i) f hf
  have hint : ∀ i, Integrable (fun U => f (hs i * U)) (haarProb G) := fun i =>
    (hf.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc (Fintype.card ι : ℝ) * ∫ U, f U ∂(haarProb G)
      = ∑ i : ι, ∫ U, f (hs i * U) ∂(haarProb G) := by
        simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∫ U, ∑ i : ι, f (hs i * U) ∂(haarProb G) := (integral_finset_sum _ (fun i _ => hint i)).symm
    _ = ∫ _U, C ∂(haarProb G) := haarProb_integral_congr G _ _
        (continuous_finset_sum _ (fun i _ => hf.comp (continuous_const.mul continuous_id)))
        continuous_const hC
    _ = C := by simp

section avg
variable {n q : ℕ} [NeZero q]

theorem X_eq_T (x : Qudits n q) : weylX x = weylT 0 x := by
  rw [T_def, zdot_zero_l, mul_zero, om_zero, one_smul, Z_zero, one_mul]

theorem X_unit (x : Qudits n q) : weylX x ∈ unitaryGroup (Qudits n q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_X, X_mul, add_neg_cancel, X_zero]

/-- `X(x)` as a unitary. -/
def Xu (x : Qudits n q) : unitaryGroup (Qudits n q) ℂ := ⟨weylX x, X_unit x⟩

theorem Xu_mem (x : Qudits n q) : Xu x ∈ shiftGroup n q :=
  Subgroup.subset_closure ⟨x, rfl⟩

theorem shift_closure (g : unitaryGroup (Qudits n q) ℂ)
    (hg : g ∈ (shiftGroup n q).topologicalClosure) : ∃ x : Qudits n q, g = Xu x := by
  let K : Set (unitaryGroup (Qudits n q) ℂ) := Set.range (fun x : Qudits n q => Xu x)
  have hK : IsClosed K := (Set.finite_range _).isClosed
  have hsub : ((shiftGroup n q : Subgroup _) : Set (unitaryGroup (Qudits n q) ℂ)) ⊆ K := by
    intro g hg
    rw [SetLike.mem_coe, shiftGroup] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, Subtype.ext hy.symm⟩
    | one => exact ⟨0, Subtype.ext X_zero⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, Subtype.ext (X_mul x y).symm⟩
    | inv a _ ha =>
      obtain ⟨x, rfl⟩ := ha
      exact ⟨-x, Subtype.ext (star_X x).symm⟩
  have hg' : g ∈ closure ((shiftGroup n q : Subgroup _) : Set (unitaryGroup (Qudits n q) ℂ)) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hg
  obtain ⟨x, hx⟩ := closure_minimal hsub hK hg'
  exact ⟨x, hx.symm⟩

theorem shift_avg (f : unitaryGroup (Qudits n q) ℂ → ℝ) (hf : Continuous f) :
    (Fintype.card (Qudits n q) : ℝ) * ∫ U, f U ∂(haarProb (shiftGroup n q)) =
      ∑ x : Qudits n q, f (Xu x) := by
  refine haar_avg (shiftGroup n q) Xu Xu_mem f hf _ (fun U hU => ?_)
  obtain ⟨x0, rfl⟩ := shift_closure U hU
  have e : ∀ x : Qudits n q, Xu x * Xu x0 = Xu (x + x0) := fun x => Subtype.ext (X_mul x x0)
  simp only [e]
  exact Equiv.sum_comp (Equiv.addRight x0) (fun x => f (Xu x))

theorem T_comm (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (w v : PhaseSpace n q) :
    weylT w.1 w.2 * weylT v.1 v.2 * star (weylT w.1 w.2) = omegaPow q (symp w v) • weylT v.1 v.2 := by
  rw [star_T h2, T_mul h2, Matrix.smul_mul, T_mul h2, smul_smul, ← om_add]
  have e1 : w.1 + v.1 + -w.1 = v.1 := by abel
  have e2 : w.2 + v.2 + -w.2 = v.2 := by abel
  rw [e1, e2]
  congr 2
  unfold symp
  simp only [zdot_add_l, zdot_neg_r]
  rw [zdot_comm v.1 w.2, zdot_comm v.2 w.1, zdot_comm w.2 w.1]
  linear_combination (zdot w.1 v.2 - zdot w.2 v.1) * h2

theorem Tu_mem_cliff (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (w : PhaseSpace n q) :
    Tu h2 w ∈ cliffordQ n q := by
  rw [cliffordQ, Subgroup.mem_set_normalizer_iff]
  have key : ∀ (w : PhaseSpace n q) (h : unitaryGroup (Qudits n q) ℂ), h ∈ hwSet n q →
      Tu h2 w * h * (Tu h2 w)⁻¹ ∈ hwSet n q := by
    intro w h hh
    obtain ⟨a, z, x, hax⟩ := hh
    refine ⟨a + symp w (z, x), z, x, ?_⟩
    show weylT w.1 w.2 * (h : Matrix (Qudits n q) (Qudits n q) ℂ) * star (weylT w.1 w.2) = _
    rw [hax, Matrix.mul_smul, Matrix.smul_mul, T_comm h2 w (z, x), smul_smul, ← om_add]
  intro h
  refine ⟨key w h, fun H => ?_⟩
  have := key (-w) _ H
  have e : Tu h2 (-w) = (Tu h2 w)⁻¹ := Subtype.ext (star_T h2 w.1 w.2).symm
  rw [e, inv_inv] at this
  simpa [mul_assoc] using this

theorem cliff_avg (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1)
    (g : Matrix (Qudits n q) (Qudits n q) ℂ → ℝ) (hg : Continuous g) :
    (Fintype.card (PhaseSpace n q) : ℝ) * ∫ U, g (star (U : Matrix (Qudits n q) (Qudits n q) ℂ) *
        pointOp (0 : PhaseSpace n q) * (U : Matrix (Qudits n q) (Qudits n q) ℂ)) ∂(haarProb (cliffordQ n q)) =
      ∑ u : PhaseSpace n q, g (pointOp u) := by
  have hcont : Continuous (fun U : unitaryGroup (Qudits n q) ℂ =>
      g (star (U : Matrix (Qudits n q) (Qudits n q) ℂ) * pointOp (0 : PhaseSpace n q) *
        (U : Matrix (Qudits n q) (Qudits n q) ℂ))) := by
    have hU : Continuous (fun U : unitaryGroup (Qudits n q) ℂ => (U : Matrix (Qudits n q) (Qudits n q) ℂ)) :=
      continuous_subtype_val
    exact hg.comp ((hU.star.matrix_mul continuous_const).matrix_mul hU)
  refine haar_avg (cliffordQ n q) (Tu h2) (Tu_mem_cliff h2) _ hcont _ (fun U hU => ?_)
  obtain ⟨P, hP, hPu⟩ := cov_closure h2 U hU
  have e : ∀ w : PhaseSpace n q, star ((Tu h2 w * U : unitaryGroup (Qudits n q) ℂ) : Matrix (Qudits n q) (Qudits n q) ℂ) *
      pointOp (0 : PhaseSpace n q) * ((Tu h2 w * U : unitaryGroup (Qudits n q) ℂ) : Matrix (Qudits n q) (Qudits n q) ℂ) =
      pointOp (P (-w)) := by
    intro w
    have h0 : star (weylT w.1 w.2) * pointOp ((0, 0) : PhaseSpace n q) * weylT w.1 w.2 =
        pointOp (-w) := by
      rw [conj_T h2, zero_sub, zero_sub]; rfl
    rw [← hPu, ← h0]
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, star_mul, Tu, mul_assoc]
    rfl
  simp only [e]
  have hb : Function.Bijective (fun w : PhaseSpace n q => P (-w)) :=
    hP.comp (Equiv.neg (PhaseSpace n q)).bijective
  exact hb.sum_comp (fun u => g (pointOp u))

end avg

/-! ## The WE moments of the Wigner seed -/

section moments
variable {n q : ℕ} [NeZero q]

theorem tr_proj' {D : Type} [Fintype D] [DecidableEq D] (M : Matrix D D ℂ) (w : D → ℂ) :
    (M * proj w).trace = ∑ s, star (w s) * ∑ t, M s t * w t := by
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  simp [dotProduct, Matrix.mulVec]

theorem wexp_seed (U : unitaryGroup (Qudits n q) ℂ) (ρ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hρ : ρ.trace = 1) :
    wexp (wignerSeed n q) U ρ = 1 - (star (U : Matrix (Qudits n q) (Qudits n q) ℂ) *
      pointOp (0 : PhaseSpace n q) * (U : Matrix (Qudits n q) (Qudits n q) ℂ) * ρ).trace.re := by
  unfold wexp wignerSeed
  have h1 : star (U : Matrix (Qudits n q) (Qudits n q) ℂ) * (U : Matrix (Qudits n q) (Qudits n q) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [mul_sub, sub_mul, sub_mul, mul_one, h1, one_mul, Matrix.trace_sub, hρ, Complex.sub_re,
    Complex.one_re]

theorem card_qudits_r : (Fintype.card (Qudits n q) : ℝ) = (q : ℝ) ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl

theorem card_phase_r : (Fintype.card (PhaseSpace n q) : ℝ) = ((q : ℝ) ^ n) ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_qudits_r]; ring

theorem shift_moment (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1)
    (ρ : Matrix (Qudits n q) (Qudits n q) ℂ) (hρ : ρ.trace = 1) :
    weMoment (wignerSeed n q) (shiftGroup n q) 2 ρ = ((q : ℝ) ^ n)⁻¹ *
      ∑ x : Qudits n q, (1 - (pointOp ((0, x) : PhaseSpace n q) * ρ).trace.re) ^ 2 := by
  have hU : Continuous (fun U : unitaryGroup (Qudits n q) ℂ => (U : Matrix (Qudits n q) (Qudits n q) ℂ)) :=
    continuous_subtype_val
  have hcont : Continuous (fun U : unitaryGroup (Qudits n q) ℂ => (wexp (wignerSeed n q) U ρ) ^ 2) := by
    unfold wexp
    exact (Complex.continuous_re.comp
      ((((hU.star.matrix_mul continuous_const).matrix_mul hU).matrix_mul continuous_const).matrix_trace)).pow 2
  have h := shift_avg _ hcont
  rw [card_qudits_r] at h
  have hq : ((q : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  unfold weMoment
  rw [eq_inv_mul_iff_mul_eq₀ hq, h]
  have e : ∀ x : Qudits n q, wexp (wignerSeed n q) (Xu x) ρ =
      1 - (pointOp ((0, -x) : PhaseSpace n q) * ρ).trace.re := by
    intro x
    have hm : star ((Xu x : unitaryGroup (Qudits n q) ℂ) : Matrix (Qudits n q) (Qudits n q) ℂ) *
        pointOp (0 : PhaseSpace n q) * ((Xu x : unitaryGroup (Qudits n q) ℂ) : Matrix (Qudits n q) (Qudits n q) ℂ) =
        pointOp ((0, -x) : PhaseSpace n q) := by
      show star (weylX x) * pointOp ((0, 0) : PhaseSpace n q) * weylX x = _
      rw [X_eq_T, conj_T h2, sub_self, zero_sub]
    rw [wexp_seed _ ρ hρ, hm]
  simp only [e]
  exact Equiv.sum_comp (Equiv.neg (Qudits n q))
    (fun x => (1 - (pointOp ((0, x) : PhaseSpace n q) * ρ).trace.re) ^ 2)

theorem cliff_moment3 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1)
    (ρ : Matrix (Qudits n q) (Qudits n q) ℂ) (hρ : ρ.trace = 1) :
    weMoment (wignerSeed n q) (cliffordQ n q) 3 ρ = (((q : ℝ) ^ n) ^ 2)⁻¹ *
      ∑ u : PhaseSpace n q, (1 - (pointOp u * ρ).trace.re) ^ 3 := by
  have hg : Continuous (fun M : Matrix (Qudits n q) (Qudits n q) ℂ => (1 - (M * ρ).trace.re) ^ 3) :=
    (continuous_const.sub (Complex.continuous_re.comp
      ((continuous_id.matrix_mul continuous_const).matrix_trace))).pow 3
  have h := cliff_avg h2 _ hg
  rw [card_phase_r] at h
  have hq : (((q : ℝ) ^ n) ^ 2) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
  unfold weMoment
  rw [eq_inv_mul_iff_mul_eq₀ hq, ← h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun U => ?_))
  simp only
  rw [wexp_seed U ρ hρ]

/-- the convex set containing the stabilizer polytope -/
def Kset (n q : ℕ) [NeZero q] : Set (Matrix (Qudits n q) (Qudits n q) ℂ) :=
  {σ | σ.trace = 1 ∧ ∀ u : PhaseSpace n q, 0 ≤ (pointOp u * σ).trace.re ∧ (pointOp u * σ).trace.re ≤ 1}

theorem Kset_convex : Convex ℝ (Kset n q) := by
  intro x hx y hy a b ha hb hab
  have hlin : ∀ u : PhaseSpace n q, (pointOp u * (a • x + b • y)).trace.re =
      a * (pointOp u * x).trace.re + b * (pointOp u * y).trace.re := by
    intro u
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul]
    simp [Complex.add_re]
  refine ⟨?_, fun u => ?_⟩
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx.1, hy.1]
    simp only [Complex.real_smul, mul_one]
    exact_mod_cast hab
  · rw [hlin]
    obtain ⟨hx0, hx1⟩ := hx.2 u
    obtain ⟨hy0, hy1⟩ := hy.2 u
    constructor
    · positivity
    · nlinarith

theorem stabPure_Kset (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) :
    stabPureQ n q ⊆ Kset n q := by
  rintro σ ⟨U, hU, rfl⟩
  have h1 : star (U : Matrix (Qudits n q) (Qudits n q) ℂ) * (U : Matrix (Qudits n q) (Qudits n q) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  obtain ⟨P, _, hPu⟩ := cov_closure h2 U ((cliffordQ n q).le_topologicalClosure hU)
  have htr : ∀ u : PhaseSpace n q, (pointOp u * ((U : Matrix (Qudits n q) (Qudits n q) ℂ) *
      proj (zeroKet n q) * star (U : Matrix (Qudits n q) (Qudits n q) ℂ))).trace =
      if (P u).2 = 0 then 1 else 0 := by
    intro u
    rw [show pointOp u * ((U : Matrix (Qudits n q) (Qudits n q) ℂ) * proj (zeroKet n q) *
        star (U : Matrix (Qudits n q) (Qudits n q) ℂ)) =
        (pointOp u * (U : Matrix (Qudits n q) (Qudits n q) ℂ) * proj (zeroKet n q)) *
          star (U : Matrix (Qudits n q) (Qudits n q) ℂ) by simp only [mul_assoc],
      Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hPu]
    obtain ⟨z, x⟩ := P u
    exact point_zeroKet h2 z x
  refine ⟨?_, fun u => ?_⟩
  · rw [Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul]
    unfold proj; rw [star_zeroKet, Matrix.trace_vecMulVec]
    simp [dotProduct, zeroKet]
  · rw [htr u]; split_ifs <;> simp

theorem stabQ_Kset (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) : stabQ n q ⊆ Kset n q :=
  convexHull_min (stabPure_Kset h2) Kset_convex

end moments

/-! ## The Fourier Clifford and the attaining stabilizer state -/

section fourier
variable {n q : ℕ} [NeZero q]

/-- `d^{-1/2}` -/
noncomputable def cF (n q : ℕ) : ℂ := (((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℝ) : ℂ)

theorem cF_sq : star (cF n q) * cF n q = ((q : ℂ) ^ n)⁻¹ := by
  unfold cF
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

/-- The Fourier matrix `F_{st} = d^{-1/2} ω^{s·t}`. -/
noncomputable def Fm (n q : ℕ) [NeZero q] : Matrix (Qudits n q) (Qudits n q) ℂ :=
  fun s t => cF n q * omegaPow q (zdot s t)

theorem Fm_sum (s t : Qudits n q) : ∑ r : Qudits n q, Fm n q s r * star (Fm n q t r) =
    if s = t then 1 else 0 := by
  have hq : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  have e : ∀ r : Qudits n q, Fm n q s r * star (Fm n q t r) =
      (star (cF n q) * cF n q) * omegaPow q (zdot (s - t) r) := by
    intro r
    simp only [Fm, star_mul', ← om_neg, zdot_sub_l, om_sub]
    rw [om_neg]; ring
  simp only [e, ← Finset.mul_sum, char_sum, cF_sq, sub_eq_zero]
  split_ifs <;> simp [hq]

theorem Fm_unit : Fm n q * star (Fm n q) = 1 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply]
  exact Fm_sum s t

theorem Fm_unit' : star (Fm n q) * Fm n q = 1 := by
  have h := Fm_unit (n := n) (q := q)
  exact mul_eq_one_comm.mp h

theorem Fm_conj_X (x : Qudits n q) : Fm n q * weylX x * star (Fm n q) = weylZ x := by
  have hq : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  ext s t
  have e1 : ∀ r, (Fm n q * weylX x) s r = Fm n q s (r + x) := by
    intro r
    rw [Matrix.mul_apply, Finset.sum_eq_single (r + x)]
    · simp [weylX]
    · intro b _ hb; simp [weylX, hb]
    · simp
  rw [Matrix.mul_apply]
  simp only [e1, Matrix.star_apply]
  have e2 : ∀ r : Qudits n q, Fm n q s (r + x) * star (Fm n q t r) =
      (star (cF n q) * cF n q) * omegaPow q (zdot s x) * omegaPow q (zdot (s - t) r) := by
    intro r
    simp only [Fm, star_mul', zdot_add_r, zdot_sub_l, om_add, om_sub]
    ring
  simp only [e2, ← Finset.mul_sum, char_sum, cF_sq, sub_eq_zero, weylZ]
  by_cases h : s = t
  · subst h; rw [if_pos rfl, if_pos rfl, zdot_comm]; field_simp
  · rw [if_neg h, if_neg h, mul_zero]

theorem Fm_conj_Z (z : Qudits n q) : Fm n q * weylZ z * star (Fm n q) = weylX (-z) := by
  have hq : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  ext s t
  have e1 : ∀ r, (Fm n q * weylZ z) s r = Fm n q s r * omegaPow q (zdot z r) := by
    intro r
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp [weylZ]
    · intro b _ hb; simp [weylZ, hb]
    · simp
  rw [Matrix.mul_apply]
  simp only [e1, Matrix.star_apply]
  have e2 : ∀ r : Qudits n q, Fm n q s r * omegaPow q (zdot z r) * star (Fm n q t r) =
      (star (cF n q) * cF n q) * omegaPow q (zdot (s + z - t) r) := by
    intro r
    simp only [Fm, star_mul', zdot_add_l, zdot_sub_l, om_add, om_sub, zdot_comm z r, zdot_comm s r,
      zdot_comm t r]
    ring
  simp only [e2, ← Finset.mul_sum, char_sum, cF_sq, weylX]
  have hiff : s + z - t = 0 ↔ s = t + -z := by
    constructor
    · intro h; rw [← sub_eq_zero]; rw [← h]; abel
    · intro h; rw [h]; abel
  by_cases h : s + z - t = 0
  · rw [if_pos h, if_pos (hiff.mp h)]; field_simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]

theorem Fm_conj_T (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x : Qudits n q) :
    Fm n q * weylT z x * star (Fm n q) = weylT x (-z) := by
  have e : Fm n q * (weylZ z * weylX x) * star (Fm n q) =
      (Fm n q * weylZ z * star (Fm n q)) * (Fm n q * weylX x * star (Fm n q)) := by
    calc Fm n q * (weylZ z * weylX x) * star (Fm n q)
        = Fm n q * weylZ z * 1 * weylX x * star (Fm n q) := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← Fm_unit']; simp only [mul_assoc]
  rw [T_def, Matrix.mul_smul, Matrix.smul_mul, e, Fm_conj_X, Fm_conj_Z, X_Z, smul_smul, T_def, ← om_add]
  congr 2
  try simp only [zdot_neg_r, zdot_neg_l]
  rw [zdot_comm x z]
  linear_combination (-(zdot z x)) * h2

theorem Fm_conj_T' (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x : Qudits n q) :
    star (Fm n q) * weylT z x * Fm n q = weylT (-x) z := by
  have h := Fm_conj_T h2 (-x) z
  rw [neg_neg] at h
  calc star (Fm n q) * weylT z x * Fm n q
      = star (Fm n q) * (Fm n q * weylT (-x) z * star (Fm n q)) * Fm n q := by rw [h]
    _ = (star (Fm n q) * Fm n q) * weylT (-x) z * (star (Fm n q) * Fm n q) := by
        simp only [mul_assoc]
    _ = _ := by rw [Fm_unit']; simp

/-- the Fourier unitary -/
def Fu : unitaryGroup (Qudits n q) ℂ := ⟨Fm n q, Matrix.mem_unitaryGroup_iff.mpr Fm_unit⟩

theorem Fu_mem (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) : (Fu : unitaryGroup (Qudits n q) ℂ) ∈ cliffordQ n q := by
  rw [cliffordQ, Subgroup.mem_set_normalizer_iff]
  intro h
  constructor
  · rintro ⟨a, z, x, hax⟩
    refine ⟨a, x, -z, ?_⟩
    show Fm n q * (h : Matrix (Qudits n q) (Qudits n q) ℂ) * star (Fm n q) = _
    rw [hax, Matrix.mul_smul, Matrix.smul_mul, Fm_conj_T h2]
  · rintro ⟨a, z, x, hax⟩
    refine ⟨a, -x, z, ?_⟩
    have hax' : Fm n q * (h : Matrix (Qudits n q) (Qudits n q) ℂ) * star (Fm n q) =
        omegaPow q a • weylT z x := hax
    calc (h : Matrix (Qudits n q) (Qudits n q) ℂ)
        = (star (Fm n q) * Fm n q) * (h : Matrix (Qudits n q) (Qudits n q) ℂ) * (star (Fm n q) * Fm n q) := by
          rw [Fm_unit']; simp
      _ = star (Fm n q) * (Fm n q * (h : Matrix (Qudits n q) (Qudits n q) ℂ) * star (Fm n q)) * Fm n q := by
          simp only [mul_assoc]
      _ = _ := by rw [hax', Matrix.mul_smul, Matrix.smul_mul, Fm_conj_T' h2]

end fourier

/-! ## Theorem 5, parts (1) and (2) -/

section parts
variable {n q : ℕ} [NeZero q]

theorem part1 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ρ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hρ : IsState ρ) :
    weMoment (wignerSeed n q) (shiftGroup n q) 2 ρ =
      1 - 2 * ∑ x : Qudits n q, wigner ρ (0, x) + (q : ℝ) ^ n * ∑ x : Qudits n q, wigner ρ (0, x) ^ 2 := by
  rw [shift_moment h2 ρ hρ.2]
  unfold wigner
  rw [card_qudits_r]
  have hd : ((q : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  set t : Qudits n q → ℝ := fun x => (pointOp ((0, x) : PhaseSpace n q) * ρ).trace.re with ht
  have e1 : ∑ x : Qudits n q, (1 - t x) ^ 2 =
      (q : ℝ) ^ n - 2 * ∑ x, t x + ∑ x, t x ^ 2 := by
    have : ∀ x, (1 - t x) ^ 2 = 1 - 2 * t x + t x ^ 2 := fun x => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_qudits_r]
  have e2 : ∑ x : Qudits n q, ((q : ℝ) ^ n)⁻¹ * t x = ((q : ℝ) ^ n)⁻¹ * ∑ x, t x := by
    rw [Finset.mul_sum]
  have e3 : ∑ x : Qudits n q, (((q : ℝ) ^ n)⁻¹ * t x) ^ 2 = (((q : ℝ) ^ n)⁻¹) ^ 2 * ∑ x, t x ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
  show ((q : ℝ) ^ n)⁻¹ * ∑ x : Qudits n q, (1 - t x) ^ 2 =
    1 - 2 * ∑ x : Qudits n q, ((q : ℝ) ^ n)⁻¹ * t x +
      (q : ℝ) ^ n * ∑ x : Qudits n q, (((q : ℝ) ^ n)⁻¹ * t x) ^ 2
  rw [e1, e2, e3]
  field_simp
  try ring

/-- the shift-group moment as a function of the slice expectations -/
theorem shift_le_one (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (σ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hσ : σ.trace = 1)
    (hb : ∀ x : Qudits n q, 0 ≤ (pointOp ((0, x) : PhaseSpace n q) * σ).trace.re ∧
      (pointOp ((0, x) : PhaseSpace n q) * σ).trace.re ≤ 2) :
    weMoment (wignerSeed n q) (shiftGroup n q) 2 σ ≤ 1 := by
  rw [shift_moment h2 σ hσ]
  have hd : (0 : ℝ) < (q : ℝ) ^ n := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have h1 : ∑ x : Qudits n q, (1 - (pointOp ((0, x) : PhaseSpace n q) * σ).trace.re) ^ 2 ≤
      ∑ _x : Qudits n q, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro x _
    obtain ⟨a, b⟩ := hb x
    nlinarith
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  rw [card_qudits_r] at h1
  calc ((q : ℝ) ^ n)⁻¹ * ∑ x : Qudits n q, (1 - (pointOp ((0, x) : PhaseSpace n q) * σ).trace.re) ^ 2
      ≤ ((q : ℝ) ^ n)⁻¹ * (q : ℝ) ^ n := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd.le)
    _ = 1 := inv_mul_cancel₀ hd.ne'

theorem weMoment_nonneg2 {D : Type} [Fintype D] [DecidableEq D] (O : Matrix D D ℂ)
    (G : Subgroup (unitaryGroup D ℂ)) (ρ : Matrix D D ℂ) : 0 ≤ weMoment O G 2 ρ :=
  integral_nonneg (fun U => sq_nonneg _)

theorem weNorm_le_one (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (σ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hσ : σ ∈ stabQ n q) : weNorm (wignerSeed n q) (shiftGroup n q) 2 σ ≤ 1 := by
  have hK := stabQ_Kset h2 hσ
  unfold weNorm
  apply Real.rpow_le_one (weMoment_nonneg2 _ _ _) _ (by positivity)
  exact shift_le_one h2 σ hK.1 (fun x => ⟨(hK.2 _).1, by linarith [(hK.2 ((0, x) : PhaseSpace n q)).2]⟩)

/-- the attaining stabilizer vector `F|ι⟩` -/
noncomputable def psiStar (n q : ℕ) [NeZero q] (ι : Qudits n q) : Qudits n q → ℂ :=
  fun s => cF n q * omegaPow q (zdot s ι)

theorem psiStar_mem (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ι : Qudits n q) :
    proj (psiStar n q ι) ∈ stabPureQ n q := by
  have hX : Xu ι = Tu h2 ((0, ι) : PhaseSpace n q) := Subtype.ext (X_eq_T ι)
  refine ⟨Fu * Xu ι, (cliffordQ n q).mul_mem (Fu_mem h2) (by rw [hX]; exact Tu_mem_cliff h2 _), ?_⟩
  have hv : ((Fu * Xu ι : unitaryGroup (Qudits n q) ℂ) : Matrix (Qudits n q) (Qudits n q) ℂ) *ᵥ zeroKet n q =
      psiStar n q ι := by
    funext s
    show ((Fm n q * weylX ι) *ᵥ zeroKet n q) s = _
    rw [← Matrix.mulVec_mulVec]
    have e : weylX ι *ᵥ zeroKet n q = fun t => if t = ι then 1 else 0 := by
      funext t
      simp only [Matrix.mulVec, dotProduct, weylX, zeroKet, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add]
    rw [e]
    simp [Matrix.mulVec, dotProduct, Fm, psiStar]
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hv,
    Matrix.star_eq_conjTranspose ((Fu * Xu ι : unitaryGroup (Qudits n q) ℂ) : Matrix (Qudits n q) (Qudits n q) ℂ),
    ← Matrix.star_mulVec, hv]

theorem psiStar_slice (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ι : Qudits n q) (hι : ι + ι ≠ 0)
    (y : Qudits n q) : (pointOp ((0, y) : PhaseSpace n q) * proj (psiStar n q ι)).trace = 0 := by
  rw [tr_proj']
  have e : ∀ s : Qudits n q, ∑ t, pointOp ((0, y) : PhaseSpace n q) s t * psiStar n q ι t =
      psiStar n q ι (y + y - s) := by
    intro s
    simp only [point_apply h2, zdot_zero_l, om_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (y + y - s)]
    · rw [if_pos (by abel)]
    · intro t _ ht; rw [if_neg (by intro h; apply ht; rw [← h]; abel)]
    · simp
  simp only [e]
  have e2 : ∀ s : Qudits n q, star (psiStar n q ι s) * psiStar n q ι (y + y - s) =
      (star (cF n q) * cF n q) * omegaPow q (zdot (y + y) ι) * omegaPow q (zdot (-(ι + ι)) s) := by
    intro s
    simp only [psiStar, star_mul', ← om_neg]
    have hx : -zdot s ι + zdot (y + y - s) ι = zdot (y + y) ι + zdot (-(ι + ι)) s := by
      simp only [zdot_sub_l, zdot_neg_l, zdot_add_l]
      rw [zdot_comm ι s]; ring
    rw [show star (cF n q) * omegaPow q (-zdot s ι) * (cF n q * omegaPow q (zdot (y + y - s) ι)) =
      (star (cF n q) * cF n q) * omegaPow q (-zdot s ι + zdot (y + y - s) ι) by rw [om_add]; ring]
    rw [mul_assoc (star (cF n q) * cF n q) (omegaPow q (zdot (y + y) ι)), ← om_add, hx]
  simp only [e2, ← Finset.mul_sum, char_sum, neg_eq_zero, if_neg hι, mul_zero]

theorem part2 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (hn : 1 ≤ n)
    (hι2 : (Pi.single (⟨0, hn⟩ : Fin n) (1 : ZMod q) : Qudits n q) +
      Pi.single (⟨0, hn⟩ : Fin n) (1 : ZMod q) ≠ 0) :
    weThreshold (wignerSeed n q) (shiftGroup n q) 2 (stabQ n q) = 1 := by
  set ι : Qudits n q := Pi.single (⟨0, hn⟩ : Fin n) (1 : ZMod q)
  have hmem : proj (psiStar n q ι) ∈ stabQ n q := subset_convexHull ℝ _ (psiStar_mem h2 ι)
  have htr1 : (proj (psiStar n q ι)).trace = 1 := (stabQ_Kset h2 hmem).1
  have hval : weMoment (wignerSeed n q) (shiftGroup n q) 2 (proj (psiStar n q ι)) = 1 := by
    rw [shift_moment h2 _ htr1]
    simp only [psiStar_slice h2 ι hι2, Complex.zero_re, sub_zero, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_qudits_r]
    exact inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
  unfold weThreshold
  apply IsGreatest.csSup_eq
  refine ⟨⟨proj (psiStar n q ι), hmem, ?_⟩, ?_⟩
  · show weNorm (wignerSeed n q) (shiftGroup n q) 2 (proj (psiStar n q ι)) = 1
    unfold weNorm; rw [hval, Real.one_rpow]
  · rintro _ ⟨σ, hσ, rfl⟩
    exact weNorm_le_one h2 σ hσ

end parts

/-! ## Theorem 5, parts (3) and (4) -/

section parts34
variable {n q : ℕ} [NeZero q]

theorem sum_ite_zero {ι : Type} [Fintype ι] [DecidableEq ι] [Zero ι] (a b : ℝ) :
    ∑ x : ι, (if x = 0 then a else b) = a + ((Fintype.card ι : ℝ) - 1) * b := by
  have : ∀ x : ι, (if x = 0 then a else b) = b + (if x = 0 then a - b else 0) := by
    intro x; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem ineq_shift (d : ℝ) (hd : 3 ≤ d) :
    d < (1 - (4 - 3 * d) / (4 * d - 3)) ^ 2 + (d - 1) * (1 - 4 / (4 * d - 3)) ^ 2 := by
  have hD : 0 < 4 * d - 3 := by linarith
  have e : (1 - (4 - 3 * d) / (4 * d - 3)) ^ 2 + (d - 1) * (1 - 4 / (4 * d - 3)) ^ 2 - d =
      d * (d - 2) / (4 * d - 3) ^ 2 := by
    field_simp; ring
  have : 0 < d * (d - 2) / (4 * d - 3) ^ 2 := by
    apply div_pos _ (by positivity); nlinarith
  linarith

theorem ineq_cliff (d : ℝ) (hd : 3 ≤ d) :
    (1 - (4 - 3 * d) / (4 * d - 3)) ^ 3 + (d ^ 2 - 1) * (1 - 4 / (4 * d - 3)) ^ 3 ≤ d ^ 2 - d := by
  have hD : 0 < 4 * d - 3 := by linarith
  set a := 1 - (4 - 3 * d) / (4 * d - 3) with ha
  set b := 1 - 4 / (4 * d - 3) with hb
  have haD : a * (4 * d - 3) = 7 * d - 7 := by rw [ha, sub_mul, div_mul_cancel₀ _ hD.ne']; ring
  have hbD : b * (4 * d - 3) = 4 * d - 7 := by rw [hb, sub_mul, div_mul_cancel₀ _ hD.ne']; ring
  have key : (d ^ 2 - d - (a ^ 3 + (d ^ 2 - 1) * b ^ 3)) * (4 * d - 3) ^ 3 =
      d * (d - 1) * (128 * (d - 3) ^ 2 + 281 * (d - 3) + 105) := by
    have : (d ^ 2 - d - (a ^ 3 + (d ^ 2 - 1) * b ^ 3)) * (4 * d - 3) ^ 3 =
        (d ^ 2 - d) * (4 * d - 3) ^ 3 - (a * (4 * d - 3)) ^ 3 - (d ^ 2 - 1) * (b * (4 * d - 3)) ^ 3 := by
      ring
    rw [this, haD, hbD]; ring
  have hP : 0 ≤ d * (d - 1) * (128 * (d - 3) ^ 2 + 281 * (d - 3) + 105) := by
    have h1 : 0 ≤ d - 3 := by linarith
    have : 0 ≤ 128 * (d - 3) ^ 2 + 281 * (d - 3) + 105 := by positivity
    have h3 : 0 ≤ d * (d - 1) := by nlinarith
    exact mul_nonneg h3 this
  have hD3 : 0 < (4 * d - 3) ^ 3 := by positivity
  have : 0 ≤ d ^ 2 - d - (a ^ 3 + (d ^ 2 - 1) * b ^ 3) := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hD3
    linarith
  linarith

theorem point0_sq (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) :
    pointOp (0 : PhaseSpace n q) * pointOp (0 : PhaseSpace n q) = 1 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e : ∀ a b : Qudits n q, pointOp (0 : PhaseSpace n q) a b = if a + b = 0 then 1 else 0 := by
    intro a b
    rw [show (0 : PhaseSpace n q) = ((0, 0) : PhaseSpace n q) from rfl, point_apply h2, zdot_zero_l,
      om_zero, add_zero]
  simp only [e, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (-s)]
  · rw [if_pos (by abel)]
    by_cases h : s = t
    · subst h; rw [if_pos (by abel), if_pos rfl]
    · rw [if_neg (by intro h'; apply h; rw [← sub_eq_zero]; rw [show s - t = -(-s + t) by abel, h', neg_zero]),
        if_neg h]
  · intro r _ hr; rw [if_neg (by intro h; apply hr; rw [← sub_eq_zero]; rw [show r - -s = s + r by abel]; exact h)]
  · simp

theorem tr_point0 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (u : PhaseSpace n q) :
    (pointOp u * pointOp (0 : PhaseSpace n q)).trace = if u = 0 then (q : ℂ) ^ n else 0 :=
  trace_point_mul h2 u 0

/-- `ρ₂ = (4I − 3A_0)/(4d − 3)` -/
noncomputable def rho2 (n q : ℕ) [NeZero q] : Matrix (Qudits n q) (Qudits n q) ℂ :=
  (((4 * (q : ℝ) ^ n - 3)⁻¹ : ℝ) : ℂ) • ((4 : ℂ) • (1 : Matrix (Qudits n q) (Qudits n q) ℂ) -
    (3 : ℂ) • pointOp (0 : PhaseSpace n q))

theorem rho2_tr (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (hd : 3 ≤ (q : ℝ) ^ n) (u : PhaseSpace n q) :
    (pointOp u * rho2 n q).trace.re =
      (4 - 3 * (if u = 0 then (q : ℝ) ^ n else 0)) / (4 * (q : ℝ) ^ n - 3) := by
  unfold rho2
  rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_point h2,
    tr_point0 h2]
  split_ifs with hu
  · simp only [smul_eq_mul, Complex.real_smul]
    rw [show ((4 : ℂ) * 1 - 3 * (q : ℂ) ^ n) = (((4 - 3 * (q : ℝ) ^ n) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [div_eq_inv_mul]
  · simp only [smul_eq_mul, Complex.real_smul, mul_zero, sub_zero, mul_one]
    rw [show ((4 : ℂ)) = (((4 : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [div_eq_inv_mul]
    try ring

theorem rho2_state (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (hd : 3 ≤ (q : ℝ) ^ n) :
    IsState (rho2 n q) := by
  set A := pointOp (0 : PhaseSpace n q) with hA
  have hAh : Aᴴ = A := point_herm h2 0
  have hA2 : A * A = 1 := point0_sq h2
  set B : Matrix (Qudits n q) (Qudits n q) ℂ := (1 / 2 : ℂ) • (1 - A) with hB
  set C : Matrix (Qudits n q) (Qudits n q) ℂ := (1 / 2 : ℂ) • (1 + A) with hC
  have hBh : Bᴴ = B := by
    rw [hB, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hAh]
    congr 1; simp
  have hCh : Cᴴ = C := by
    rw [hC, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hAh]
    congr 1; simp
  have hBB : Bᴴ * B = B := by
    rw [hBh, hB, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hA2]
    rw [show (1 : Matrix (Qudits n q) (Qudits n q) ℂ) - A - (A - 1) = (2 : ℂ) • (1 - A) by
      rw [two_smul]; abel, smul_smul]
    norm_num
  have hCC : Cᴴ * C = C := by
    rw [hCh, hC, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hA2]
    rw [show (1 : Matrix (Qudits n q) (Qudits n q) ℂ) + A + (A + 1) = (2 : ℂ) • (1 + A) by
      rw [two_smul]; abel, smul_smul]
    norm_num
  have hpsd : ((4 : ℂ) • (1 : Matrix (Qudits n q) (Qudits n q) ℂ) - (3 : ℂ) • A).PosSemidef := by
    have e : (4 : ℂ) • (1 : Matrix (Qudits n q) (Qudits n q) ℂ) - (3 : ℂ) • A =
        (7 : ℂ) • (Bᴴ * B) + Cᴴ * C := by
      rw [hBB, hCC, hB, hC, smul_smul, smul_sub, smul_add]
      rw [show (4 : ℂ) • (1 : Matrix (Qudits n q) (Qudits n q) ℂ) - (3 : ℂ) • A =
        ((7 * (1 / 2) + 1 / 2 : ℂ)) • 1 - ((7 * (1 / 2) - 1 / 2 : ℂ)) • A by norm_num]
      rw [add_smul, sub_smul]; abel
    rw [e]
    exact ((Matrix.posSemidef_conjTranspose_mul_self B).smul (by norm_num)).add
      (Matrix.posSemidef_conjTranspose_mul_self C)
  have hc : (0 : ℝ) ≤ (4 * (q : ℝ) ^ n - 3)⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · unfold rho2
    rw [← hA]
    have := hpsd.smul (show (0 : ℂ) ≤ (((4 * (q : ℝ) ^ n - 3)⁻¹ : ℝ) : ℂ) by exact_mod_cast hc)
    exact this
  · unfold rho2
    rw [← hA, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, card_qudits, hA, trace_point h2]
    have hD : (4 * (q : ℝ) ^ n - 3) ≠ 0 := by linarith
    have hDc : (4 * (q : ℂ) ^ n - 3) ≠ 0 := by
      intro h; apply hD; exact_mod_cast h
    simp only [smul_eq_mul, Complex.real_smul, mul_one]
    push_cast
    exact inv_mul_cancel₀ hDc

end parts34

/-! ## Theorem 5, part (3) assembly and part (4) -/

section final
variable {n q : ℕ} [NeZero q]

theorem cliff_le_one (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (σ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hσ : σ ∈ stabQ n q) : weNorm (wignerSeed n q) (cliffordQ n q) 3 σ ≤ 1 := by
  have hK := stabQ_Kset h2 hσ
  have hd : (0 : ℝ) < ((q : ℝ) ^ n) ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have hM := cliff_moment3 h2 σ hK.1
  have hs0 : 0 ≤ ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) ^ 3 :=
    Finset.sum_nonneg (fun u _ => pow_nonneg (by linarith [(hK.2 u).2]) 3)
  have hs1 : ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) ^ 3 ≤ ((q : ℝ) ^ n) ^ 2 := by
    calc ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) ^ 3 ≤ ∑ _u : PhaseSpace n q, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro u _
          obtain ⟨a, b⟩ := hK.2 u
          have h0 : 0 ≤ 1 - (pointOp u * σ).trace.re := by linarith
          have h1 : 1 - (pointOp u * σ).trace.re ≤ 1 := by linarith
          calc (1 - (pointOp u * σ).trace.re) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h0 h1 3
            _ = 1 := one_pow 3
      _ = ((q : ℝ) ^ n) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_phase_r]
  unfold weNorm
  apply Real.rpow_le_one _ _ (by positivity)
  · rw [hM]; positivity
  · rw [hM, inv_mul_le_iff₀ hd, mul_one]; exact hs1

theorem zero_mem_stabQ : proj (zeroKet n q) ∈ stabQ n q :=
  subset_convexHull ℝ _ ⟨1, (cliffordQ n q).one_mem, by simp⟩

theorem part3 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (hd : 3 ≤ (q : ℝ) ^ n)
    (hthr : weThreshold (wignerSeed n q) (shiftGroup n q) 2 (stabQ n q) = 1) :
    ∃ ρ₂ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ₂ ∧
      weThreshold (wignerSeed n q) (shiftGroup n q) 2 (stabQ n q) <
        weNorm (wignerSeed n q) (shiftGroup n q) 2 ρ₂ ∧
      weNorm (wignerSeed n q) (cliffordQ n q) 3 ρ₂ ≤
        weThreshold (wignerSeed n q) (cliffordQ n q) 3 (stabQ n q) := by
  set d : ℝ := (q : ℝ) ^ n with hdd
  have hd0 : 0 < d := by linarith
  have hst := rho2_state (n := n) h2 hd
  have htr : ∀ u : PhaseSpace n q, (pointOp u * rho2 n q).trace.re =
      if u = 0 then (4 - 3 * d) / (4 * d - 3) else 4 / (4 * d - 3) := by
    intro u; rw [rho2_tr h2 hd]; split_ifs <;> ring
  refine ⟨rho2 n q, hst, ?_, ?_⟩
  · rw [hthr]
    have hM : 1 < weMoment (wignerSeed n q) (shiftGroup n q) 2 (rho2 n q) := by
      rw [shift_moment h2 _ hst.2]
      have e : ∀ x : Qudits n q, (1 - (pointOp ((0, x) : PhaseSpace n q) * rho2 n q).trace.re) ^ 2 =
          if x = 0 then (1 - (4 - 3 * d) / (4 * d - 3)) ^ 2 else (1 - 4 / (4 * d - 3)) ^ 2 := by
        intro x
        rw [htr]
        by_cases hx : x = 0
        · rw [if_pos (by rw [hx]; rfl), if_pos hx]
        · rw [if_neg (by intro h; apply hx; exact (Prod.mk_eq_zero.mp h).2), if_neg hx]
      simp only [e]
      rw [sum_ite_zero, card_qudits_r, ← hdd, ← div_eq_inv_mul, one_lt_div hd0]
      have := ineq_shift d hd
      linarith
    unfold weNorm
    exact Real.one_lt_rpow hM (by positivity)
  · have hz1 : (proj (zeroKet n q)).trace = 1 := (stabQ_Kset h2 zero_mem_stabQ).1
    have hMz : weMoment (wignerSeed n q) (cliffordQ n q) 3 (proj (zeroKet n q)) = (d ^ 2)⁻¹ * (d ^ 2 - d) := by
      rw [cliff_moment3 h2 _ hz1, Fintype.sum_prod_type]
      have e : ∀ (z x : Qudits n q), (1 - (pointOp ((z, x) : PhaseSpace n q) * proj (zeroKet n q)).trace.re) ^ 3 =
          if x = 0 then 0 else 1 := by
        intro z x
        rw [point_zeroKet h2]
        split_ifs <;> simp
      simp only [e, sum_ite_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_qudits_r]
      rw [← hdd]; ring
    have hMr : weMoment (wignerSeed n q) (cliffordQ n q) 3 (rho2 n q) =
        (d ^ 2)⁻¹ * ((1 - (4 - 3 * d) / (4 * d - 3)) ^ 3 + (d ^ 2 - 1) * (1 - 4 / (4 * d - 3)) ^ 3) := by
      rw [cliff_moment3 h2 _ hst.2]
      have e : ∀ u : PhaseSpace n q, (1 - (pointOp u * rho2 n q).trace.re) ^ 3 =
          if u = 0 then (1 - (4 - 3 * d) / (4 * d - 3)) ^ 3 else (1 - 4 / (4 * d - 3)) ^ 3 := by
        intro u; rw [htr]; split_ifs <;> rfl
      simp only [e]
      rw [sum_ite_zero, card_phase_r]
    have hD : 0 < 4 * d - 3 := by linarith
    have ha : 0 ≤ 1 - (4 - 3 * d) / (4 * d - 3) := by
      rw [sub_nonneg, div_le_one hD]; linarith
    have hb : 0 ≤ 1 - 4 / (4 * d - 3) := by
      rw [sub_nonneg, div_le_one hD]; linarith
    have hMr0 : 0 ≤ weMoment (wignerSeed n q) (cliffordQ n q) 3 (rho2 n q) := by
      rw [hMr]
      have : 0 ≤ d ^ 2 - 1 := by nlinarith
      positivity
    have hle : weMoment (wignerSeed n q) (cliffordQ n q) 3 (rho2 n q) ≤
        weMoment (wignerSeed n q) (cliffordQ n q) 3 (proj (zeroKet n q)) := by
      rw [hMr, hMz]
      exact mul_le_mul_of_nonneg_left (ineq_cliff d hd) (by positivity)
    calc weNorm (wignerSeed n q) (cliffordQ n q) 3 (rho2 n q)
        ≤ weNorm (wignerSeed n q) (cliffordQ n q) 3 (proj (zeroKet n q)) := by
          unfold weNorm
          exact Real.rpow_le_rpow hMr0 hle (by positivity)
      _ ≤ weThreshold (wignerSeed n q) (cliffordQ n q) 3 (stabQ n q) := by
          unfold weThreshold
          refine le_csSup ⟨1, ?_⟩ ⟨proj (zeroKet n q), zero_mem_stabQ, rfl⟩
          rintro _ ⟨σ, hσ, rfl⟩
          exact cliff_le_one h2 σ hσ

/-! ### part (4) -/

noncomputable def cH : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem cH_sq : star cH * cH = 1 / 2 := by
  unfold cH
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

/-- `|ψ₃⟩ = (|0⟩ + |ι⟩)/√2` -/
noncomputable def psi3 (ι : Qudits n q) : Qudits n q → ℂ :=
  fun s => (if s = 0 then cH else 0) + (if s = ι then cH else 0)

theorem star_psi3 (ι : Qudits n q) (s : Qudits n q) :
    star (psi3 ι s) = (if s = 0 then star cH else 0) + (if s = ι then star cH else 0) := by
  unfold psi3; rw [star_add]; congr 1 <;> split_ifs <;> simp

theorem tr_psi3 (ι : Qudits n q) (hι : ι ≠ 0) (M : Matrix (Qudits n q) (Qudits n q) ℂ) :
    (M * proj (psi3 ι)).trace = (1 / 2) * (M 0 0 + M 0 ι + M ι 0 + M ι ι) := by
  rw [tr_proj']
  have hin : ∀ s : Qudits n q, ∑ t, M s t * psi3 ι t = cH * (M s 0 + M s ι) := by
    intro s
    simp only [psi3, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  simp only [hin, star_psi3, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [← cH_sq]; ring

theorem psi3_unit (ι : Qudits n q) (hι : ι ≠ 0) : IsUnitVec (psi3 ι) := by
  unfold IsUnitVec
  have := tr_psi3 ι hι 1
  rw [one_mul] at this
  unfold proj at this
  rw [Matrix.trace_vecMulVec] at this
  rw [dotProduct_comm, this]
  simp [Matrix.one_apply, Ne.symm hι, hι]
  norm_num

theorem stabPure_tr (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (σ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hσ : σ ∈ stabPureQ n q) :
    ∃ P : PhaseSpace n q → PhaseSpace n q, ∀ u, (pointOp u * σ).trace = if (P u).2 = 0 then 1 else 0 := by
  obtain ⟨U, hU, rfl⟩ := hσ
  obtain ⟨P, _, hPu⟩ := cov_closure h2 U ((cliffordQ n q).le_topologicalClosure hU)
  refine ⟨P, fun u => ?_⟩
  rw [show pointOp u * ((U : Matrix (Qudits n q) (Qudits n q) ℂ) * proj (zeroKet n q) *
      star (U : Matrix (Qudits n q) (Qudits n q) ℂ)) =
      (pointOp u * (U : Matrix (Qudits n q) (Qudits n q) ℂ) * proj (zeroKet n q)) *
        star (U : Matrix (Qudits n q) (Qudits n q) ℂ) by simp only [mul_assoc],
    Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hPu]
  obtain ⟨z, x⟩ := P u
  exact point_zeroKet h2 z x

theorem omega1_bad [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (1 / 2 : ℂ) * (omegaPow q (-1) + omegaPow q 1) ≠ 0 ∧
      (1 / 2 : ℂ) * (omegaPow q (-1) + omegaPow q 1) ≠ 1 := by
  have hp : Nat.Prime q := Fact.out
  set w := omegaPow q 1 with hw
  have hstar : omegaPow q (-1) = star w := om_neg 1
  have hww : star w * w = 1 := om_star_mul 1
  rw [hstar]
  constructor
  · intro h
    have h0 : star w = -w := by linear_combination 2 * h
    have hsq : w ^ 2 = -1 := by
      have := hww; rw [h0] at this; linear_combination -this
    have h4 : omegaPow q ((4 : ℕ) • (1 : ZMod q)) = 1 := by
      rw [om_nsmul, ← hw, show w ^ 4 = (w ^ 2) ^ 2 by ring, hsq]; norm_num
    have h4' := om_eq_one _ h4
    rw [nsmul_eq_mul, mul_one] at h4'
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp h4'
    have : q ∣ 2 := hp.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by norm_num; exact hdvd)
    exact hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  · intro h
    have h1 : star w + w = 2 := by linear_combination 2 * h
    have hz : (w - 1) * star (w - 1) = 0 := by
      rw [star_sub, star_one]
      linear_combination hww - h1
    have hw1 : w - 1 = 0 := by
      rcases mul_eq_zero.mp hz with h' | h'
      · exact h'
      · have := congrArg star h'; rwa [star_star, star_zero] at this
    have := om_eq_one (1 : ZMod q) (sub_eq_zero.mp hw1)
    exact one_ne_zero this

theorem part4 [Fact (Nat.Prime q)] (hq : q ≠ 2) (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (hn : 1 ≤ n)
    (hthr : weThreshold (wignerSeed n q) (shiftGroup n q) 2 (stabQ n q) = 1) :
    ∃ ψ₃ : Qudits n q → ℂ, IsUnitVec ψ₃ ∧ proj ψ₃ ∉ stabPureQ n q ∧
      weNorm (wignerSeed n q) (shiftGroup n q) 2 (proj ψ₃) ≤
        weThreshold (wignerSeed n q) (shiftGroup n q) 2 (stabQ n q) := by
  set i0 : Fin n := ⟨0, hn⟩
  set ι : Qudits n q := Pi.single i0 (1 : ZMod q) with hιdef
  have hι : ι ≠ 0 := by
    intro h; have := congrFun h i0; simp [ι] at this
  have hιι : zdot ι ι = 1 := by
    unfold zdot; rw [Finset.sum_eq_single i0]
    · simp [ι]
    · intro b _ hb; simp [ι, hb]
    · simp
  have hhalf : (2 : ZMod q)⁻¹ • ι + (2 : ZMod q)⁻¹ • ι = ι := by
    rw [← add_smul, ← two_mul, h2, one_smul]
  refine ⟨psi3 ι, psi3_unit ι hι, ?_, ?_⟩
  · intro hmem
    obtain ⟨P, hP⟩ := stabPure_tr h2 _ hmem
    have hval : (pointOp ((ι, (2 : ZMod q)⁻¹ • ι) : PhaseSpace n q) * proj (psi3 ι)).trace =
        (1 / 2 : ℂ) * (omegaPow q (-1) + omegaPow q 1) := by
      rw [tr_psi3 ι hι, point_apply h2, point_apply h2, point_apply h2, point_apply h2, hhalf]
      have n1 : ¬ ((0 : Qudits n q) + 0 = ι) := by rw [add_zero]; exact Ne.symm hι
      have n2 : ¬ (ι + ι = ι) := by intro h; apply hι; simpa using h
      rw [if_neg n1, if_neg n2, if_pos (zero_add ι), if_pos (add_zero ι), zero_sub, sub_zero,
        zdot_neg_r, hιι]
      ring
    have := hP ((ι, (2 : ZMod q)⁻¹ • ι) : PhaseSpace n q)
    rw [hval] at this
    obtain ⟨b0, b1⟩ := omega1_bad (q := q) hq
    split_ifs at this
    · exact b1 this
    · exact b0 this
  · rw [hthr]
    have htr1 : (proj (psi3 ι)).trace = 1 := by
      have := tr_psi3 ι hι 1
      rw [one_mul] at this
      rw [this]; simp [Matrix.one_apply, Ne.symm hι, hι]; norm_num
    have hent : ∀ (x s t : Qudits n q), pointOp ((0, x) : PhaseSpace n q) s t =
        if s + t = x + x then 1 else 0 := by
      intro x s t; rw [point_apply h2, zdot_zero_l, om_zero]
    have hb : ∀ x : Qudits n q, 0 ≤ (pointOp ((0, x) : PhaseSpace n q) * proj (psi3 ι)).trace.re ∧
        (pointOp ((0, x) : PhaseSpace n q) * proj (psi3 ι)).trace.re ≤ 2 := by
      intro x
      rw [tr_psi3 ι hι, hent, hent, hent, hent]
      constructor <;> split_ifs <;> norm_num
    have hM := shift_le_one h2 _ htr1 hb
    unfold weNorm
    exact Real.rpow_le_one (weMoment_nonneg2 _ _ _) hM (by positivity)

end final

/-! ## Theorem 4: sums of point operators, completeness, Parseval -/

section t4a
variable {n q : ℕ} [NeZero q]

theorem sum_ite_irr {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℂ) :
    ∑ i, (if c then f i else 0) = if c then ∑ i, f i else 0 := by
  split_ifs <;> simp

theorem charsum_comm (w : Qudits n q) :
    ∑ z : Qudits n q, omegaPow q (zdot z w) = if w = 0 then (q : ℂ) ^ n else 0 := by
  rw [← char_sum w]; exact Finset.sum_congr rfl (fun z _ => by rw [zdot_comm])

theorem sum_point (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) :
    ∑ u : PhaseSpace n q, pointOp u = ((q : ℂ) ^ n) • (1 : Matrix (Qudits n q) (Qudits n q) ℂ) := by
  ext s t
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply]
  simp only [point_apply h2]
  rw [Finset.sum_comm]
  simp only [sum_ite_irr, charsum_comm, sub_eq_zero]
  by_cases hst : s = t
  · subst hst
    simp only [if_true, smul_eq_mul, mul_one]
    have : ∀ x : Qudits n q, (s + s = x + x) ↔ x = s := fun x => by rw [two_ne h2, eq_comm]
    simp only [this]
    rw [Finset.sum_ite_eq']; simp
  · simp [hst]

theorem complete_point (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (a b c e : Qudits n q) :
    ∑ u : PhaseSpace n q, pointOp u a b * pointOp u c e =
      if b = c ∧ a = e then (q : ℂ) ^ n else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e2 : ∀ x : Qudits n q, ∑ z : Qudits n q,
      pointOp ((z, x) : PhaseSpace n q) a b * pointOp ((z, x) : PhaseSpace n q) c e =
      if a + b = x + x then (if c + e = x + x then
        (if a - b + (c - e) = 0 then (q : ℂ) ^ n else 0) else 0) else 0 := by
    intro x
    simp only [point_apply h2]
    by_cases h1 : a + b = x + x
    · by_cases h3 : c + e = x + x
      · simp only [if_pos h1, if_pos h3]
        rw [← charsum_comm]
        exact Finset.sum_congr rfl (fun z _ => by rw [← om_add, ← zdot_add_r])
      · simp [h1, h3]
    · simp [h1]
  simp only [e2]
  by_cases hc : b = c ∧ a = e
  · obtain ⟨rfl, rfl⟩ := hc
    rw [if_pos (show b = b ∧ a = a from ⟨rfl, rfl⟩)]
    rw [Finset.sum_eq_single ((2 : ZMod q)⁻¹ • (a + b))]
    · have hx : a + b = (2 : ZMod q)⁻¹ • (a + b) + (2 : ZMod q)⁻¹ • (a + b) := by
        rw [← two_smul (ZMod q), smul_smul, h2, one_smul]
      rw [if_pos hx, if_pos (by rw [add_comm]; exact hx), if_pos (by abel)]
    · intro x _ hx
      have : ¬ (a + b = x + x) := by
        intro h; apply hx; rw [h, ← two_smul (ZMod q) x, smul_smul, mul_comm, h2, one_smul]
      rw [if_neg this]
    · simp
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h1 : a + b = x + x
    · by_cases h3 : c + e = x + x
      · rw [if_pos h1, if_pos h3, if_neg]
        intro h4
        apply hc
        have hbc : b = c := by
          have : b + b = c + c := by
            funext i
            have k1 := congrFun h1 i
            have k3 := congrFun h3 i
            have k4 := congrFun h4 i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at k1 k3 k4 ⊢
            linear_combination k1 - k3 - k4
          exact (two_ne h2).mp this
        refine ⟨hbc, ?_⟩
        subst hbc
        have := congrArg (· - b) (h1.trans h3.symm)
        simpa using this
      · rw [if_pos h1, if_neg h3]
    · rw [if_neg h1]

theorem parseval (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ρ : Matrix (Qudits n q) (Qudits n q) ℂ) :
    ∑ u : PhaseSpace n q, (pointOp u * ρ).trace ^ 2 = ((q : ℂ) ^ n) * (ρ * ρ).trace := by
  have e : ∀ u : PhaseSpace n q, (pointOp u * ρ).trace ^ 2 =
      ∑ a : Qudits n q, ∑ b : Qudits n q, ∑ c : Qudits n q, ∑ e : Qudits n q,
        (pointOp u a b * pointOp u c e) * (ρ b a * ρ e c) := by
    intro u
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun e _ => by ring))))
  simp only [e]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := PhaseSpace n q) (s := Finset.univ)]
  simp only [← Finset.sum_mul, complete_point h2]
  simp only [ite_mul, zero_mul]
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [and_self, if_true]; ring
    · intro e _ he; rw [if_neg (by rintro ⟨_, h⟩; apply he; rw [h])]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro e _; rw [if_neg (by rintro ⟨h, _⟩; apply hc; rw [h])]
  · simp

theorem tr_herm_real (A ρ : Matrix (Qudits n q) (Qudits n q) ℂ) (hA : Aᴴ = A) (hρ : ρᴴ = ρ) :
    (A * ρ).trace.im = 0 := by
  have h : star (A * ρ).trace = (A * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hρ, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

end t4a

/-! ## Theorem 4, parts (1) and (2) -/

section t4b
variable {n q : ℕ} [NeZero q]

theorem sum_tr_point (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ρ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hρ : ρ.trace = 1) : ∑ u : PhaseSpace n q, (pointOp u * ρ).trace.re = (q : ℝ) ^ n := by
  have h : ∑ u : PhaseSpace n q, (pointOp u * ρ).trace = (q : ℂ) ^ n := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_point h2, Matrix.smul_mul, one_mul,
      Matrix.trace_smul, hρ, smul_eq_mul, mul_one]
  have := congrArg Complex.re h
  rw [Complex.re_sum] at this
  rw [this]
  norm_cast

theorem sum_sq_tr_point (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ρ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hρ : ρᴴ = ρ) : ∑ u : PhaseSpace n q, (pointOp u * ρ).trace.re ^ 2 = (q : ℝ) ^ n * (ρ ^ 2).trace.re := by
  have hp := parseval h2 ρ
  have hre : ∀ u : PhaseSpace n q, ((pointOp u * ρ).trace ^ 2).re = (pointOp u * ρ).trace.re ^ 2 := by
    intro u
    have him := tr_herm_real _ _ (point_herm h2 u) hρ
    rw [sq, Complex.mul_re, him, sq]; ring
  have := congrArg Complex.re hp
  rw [Complex.re_sum] at this
  simp only [hre] at this
  rw [this, sq ρ]
  have : ((q : ℂ) ^ n) = (((q : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

theorem t4_part1 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ρ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hρ : IsState ρ) :
    weMoment (wignerSeed n q) (cliffordQ n q) 3 ρ =
      1 - 3 / (q : ℝ) ^ n + 3 / (q : ℝ) ^ n * (ρ ^ 2).trace.re -
        (q : ℝ) ^ n * ∑ u : PhaseSpace n q, wigner ρ u ^ 3 := by
  rw [cliff_moment3 h2 ρ hρ.2]
  unfold wigner
  rw [card_qudits_r]
  have hd : ((q : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  have hs1 := sum_tr_point h2 ρ hρ.2
  have hs2 := sum_sq_tr_point h2 ρ hρ.1.isHermitian
  set d : ℝ := (q : ℝ) ^ n with hdd
  set t : PhaseSpace n q → ℝ := fun u => (pointOp u * ρ).trace.re with ht
  have e1 : ∑ u : PhaseSpace n q, (1 - t u) ^ 3 =
      d ^ 2 - 3 * ∑ u, t u + 3 * ∑ u, t u ^ 2 - ∑ u, t u ^ 3 := by
    have : ∀ u, (1 - t u) ^ 3 = 1 - 3 * t u + 3 * t u ^ 2 - t u ^ 3 := fun u => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_phase_r]
  have e3 : ∑ u : PhaseSpace n q, (d⁻¹ * t u) ^ 3 = d⁻¹ ^ 3 * ∑ u, t u ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
  show (d ^ 2)⁻¹ * ∑ u : PhaseSpace n q, (1 - t u) ^ 3 =
    1 - 3 / d + 3 / d * (ρ ^ 2).trace.re - d * ∑ u : PhaseSpace n q, (d⁻¹ * t u) ^ 3
  rw [e1, e3, hs1, hs2]
  field_simp
  try ring

theorem cliff_momentR (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (α : ℝ) (hα : 0 ≤ α)
    (ρ : Matrix (Qudits n q) (Qudits n q) ℂ) (hρ : ρ.trace = 1) :
    weMomentR (wignerSeed n q) (cliffordQ n q) α ρ = (((q : ℝ) ^ n) ^ 2)⁻¹ *
      ∑ u : PhaseSpace n q, (1 - (pointOp u * ρ).trace.re) ^ α := by
  have hg : Continuous (fun M : Matrix (Qudits n q) (Qudits n q) ℂ => (1 - (M * ρ).trace.re) ^ α) :=
    (Real.continuous_rpow_const hα).comp (continuous_const.sub (Complex.continuous_re.comp
      ((continuous_id.matrix_mul continuous_const).matrix_trace)))
  have h := cliff_avg h2 _ hg
  rw [card_phase_r] at h
  have hq : (((q : ℝ) ^ n) ^ 2) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
  unfold weMomentR
  rw [eq_inv_mul_iff_mul_eq₀ hq, ← h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun U => ?_))
  simp only
  rw [wexp_seed U ρ hρ]

theorem rpow_le_self' (x α : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hα : 1 ≤ α) : x ^ α ≤ x := by
  rcases h0.lt_or_eq with hx | hx
  · have := Real.rpow_le_rpow_of_exponent_ge hx h1 hα
    rwa [Real.rpow_one] at this
  · rw [← hx, Real.zero_rpow (by linarith)]

theorem stab_sum_le (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (α : ℝ) (hα : 1 ≤ α)
    (σ : Matrix (Qudits n q) (Qudits n q) ℂ) (hσ : σ ∈ stabQ n q) :
    ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) ^ α ≤ ((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n := by
  have hK := stabQ_Kset h2 hσ
  calc ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) ^ α
      ≤ ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) := by
        apply Finset.sum_le_sum; intro u _
        exact rpow_le_self' _ _ (by linarith [(hK.2 u).2]) (by linarith [(hK.2 u).1]) hα
    _ = ((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n := by
        rw [Finset.sum_sub_distrib, sum_tr_point h2 σ hK.1, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, card_phase_r]

theorem zero_sum_eq (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (α : ℝ) (hα : 1 ≤ α) :
    ∑ u : PhaseSpace n q, (1 - (pointOp u * proj (zeroKet n q)).trace.re) ^ α =
      ((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n := by
  rw [Fintype.sum_prod_type]
  have e : ∀ (z x : Qudits n q), (1 - (pointOp ((z, x) : PhaseSpace n q) * proj (zeroKet n q)).trace.re) ^ α =
      if x = 0 then 0 else 1 := by
    intro z x
    rw [point_zeroKet h2]
    split_ifs
    · simp [Real.zero_rpow (show α ≠ 0 by linarith)]
    · simp
  simp only [e, sum_ite_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_qudits_r]
  ring

theorem t4_part2 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (α : ℝ) (hα : 1 ≤ α) :
    weThresholdR (wignerSeed n q) (cliffordQ n q) α (stabQ n q) = (1 - 1 / (q : ℝ) ^ n) ^ α⁻¹ := by
  have hd : (0 : ℝ) < (q : ℝ) ^ n := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have hval : (((q : ℝ) ^ n) ^ 2)⁻¹ * (((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n) = 1 - 1 / (q : ℝ) ^ n := by
    field_simp
  have hz1 : (proj (zeroKet n q)).trace = 1 := (stabQ_Kset h2 zero_mem_stabQ).1
  unfold weThresholdR
  apply IsGreatest.csSup_eq
  refine ⟨⟨proj (zeroKet n q), zero_mem_stabQ, ?_⟩, ?_⟩
  · show weNormR (wignerSeed n q) (cliffordQ n q) α (proj (zeroKet n q)) = _
    unfold weNormR
    rw [cliff_momentR h2 α (by linarith) _ hz1, zero_sum_eq h2 α hα, hval]
  · rintro _ ⟨σ, hσ, rfl⟩
    show weNormR (wignerSeed n q) (cliffordQ n q) α σ ≤ _
    have hK := stabQ_Kset h2 hσ
    unfold weNormR
    rw [cliff_momentR h2 α (by linarith) _ hK.1]
    apply Real.rpow_le_rpow
    · apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun u _ => Real.rpow_nonneg (by linarith [(hK.2 u).2]) _)
    · rw [← hval]
      exact mul_le_mul_of_nonneg_left (stab_sum_le h2 α hα σ hσ) (by positivity)
    · have : 0 < α := by linarith
      positivity

end t4b

/-! ## Theorem 4, part (3): structure of point operators -/

section t4c
variable {n q : ℕ} [NeZero q]

theorem P_apply (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (s t : Qudits n q) :
    pointOp (0 : PhaseSpace n q) s t = if s + t = 0 then 1 else 0 := by
  rw [show (0 : PhaseSpace n q) = ((0, 0) : PhaseSpace n q) from rfl, point_apply h2, zdot_zero_l,
    om_zero, add_zero]

theorem P_conj_apply (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (M : Matrix (Qudits n q) (Qudits n q) ℂ)
    (s t : Qudits n q) :
    (pointOp (0 : PhaseSpace n q) * M * pointOp (0 : PhaseSpace n q)) s t = M (-s) (-t) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-t)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (-s)]
    · simp [P_apply h2]
    · intro r _ hr; rw [P_apply h2, if_neg (by intro h; apply hr; rw [← sub_eq_zero]; rw [← h]; abel),
        zero_mul]
    · simp
  · intro r _ hr; rw [P_apply h2, if_neg (by intro h; apply hr; rw [← sub_eq_zero]; rw [← h]; abel),
      mul_zero]
  · simp

theorem P_T_P (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (z x : Qudits n q) :
    pointOp (0 : PhaseSpace n q) * weylT z x * pointOp (0 : PhaseSpace n q) = weylT (-z) (-x) := by
  ext s t
  rw [P_conj_apply h2, T_apply, T_apply]
  have hiff : (-s = -t + x) ↔ (s = t + -x) := by
    constructor
    · intro h; rw [← neg_neg s, h]; abel
    · intro h; rw [h]; abel
  by_cases h : s = t + -x
  · rw [if_pos (hiff.mpr h), if_pos h]
    congr 1
    simp only [zdot_neg_l, zdot_neg_r, neg_neg]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

theorem P_sq (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) :
    pointOp (0 : PhaseSpace n q) * pointOp (0 : PhaseSpace n q) = 1 := point0_sq h2

theorem point_eq_TPT (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (u : PhaseSpace n q) :
    pointOp u = weylT u.1 u.2 * pointOp (0 : PhaseSpace n q) * weylT (-u.1) (-u.2) := by
  have h := conj_T h2 (-u.1) (-u.2) 0 0
  rw [star_T h2, neg_neg, neg_neg, zero_sub, zero_sub, neg_neg, neg_neg] at h
  rw [← h]; rfl

theorem T_mul_ex (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (v w : PhaseSpace n q) :
    ∃ c : ℂ, c ≠ 0 ∧ weylT v.1 v.2 * weylT w.1 w.2 = c • weylT (v + w).1 (v + w).2 :=
  ⟨_, om_ne_zero _, T_mul h2 v.1 v.2 w.1 w.2⟩

theorem point_sq (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (u : PhaseSpace n q) :
    pointOp u * pointOp u = 1 := by
  rw [point_eq_TPT h2 u]
  have e : weylT u.1 u.2 * pointOp (0 : PhaseSpace n q) * weylT (-u.1) (-u.2) *
      (weylT u.1 u.2 * pointOp (0 : PhaseSpace n q) * weylT (-u.1) (-u.2)) =
      weylT u.1 u.2 * pointOp (0 : PhaseSpace n q) * (weylT (-u.1) (-u.2) * weylT u.1 u.2) *
        pointOp (0 : PhaseSpace n q) * weylT (-u.1) (-u.2) := by simp only [mul_assoc]
  have e2 : weylT (-u.1) (-u.2) * weylT u.1 u.2 = 1 := by
    rw [← star_T h2]; exact T_unit h2 u.1 u.2
  rw [e, e2, mul_one, mul_assoc (weylT u.1 u.2), P_sq h2, mul_one]
  rw [← star_T h2]; exact T_unit' h2 u.1 u.2

theorem point_mul_ex (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (u v : PhaseSpace n q) :
    ∃ c : ℂ, c ≠ 0 ∧ pointOp u * pointOp v = c • weylT ((u - v) + (u - v)).1 ((u - v) + (u - v)).2 := by
  rw [point_eq_TPT h2 u, point_eq_TPT h2 v]
  obtain ⟨c1, hc1, e1⟩ := T_mul_ex h2 (-u) v
  obtain ⟨c2, hc2, e2⟩ := T_mul_ex h2 u (u - v)
  obtain ⟨c3, hc3, e3⟩ := T_mul_ex h2 (u + (u - v)) (-v)
  refine ⟨c1 * c2 * c3, mul_ne_zero (mul_ne_zero hc1 hc2) hc3, ?_⟩
  have hP : pointOp (0 : PhaseSpace n q) * weylT (-u + v).1 (-u + v).2 * pointOp (0 : PhaseSpace n q) =
      weylT (u - v).1 (u - v).2 := by
    rw [P_T_P h2]
    congr 1 <;> simp [neg_add, sub_eq_add_neg, add_comm]
  calc weylT u.1 u.2 * pointOp (0 : PhaseSpace n q) * weylT (-u.1) (-u.2) *
        (weylT v.1 v.2 * pointOp (0 : PhaseSpace n q) * weylT (-v.1) (-v.2))
      = weylT u.1 u.2 * (pointOp (0 : PhaseSpace n q) * (weylT (-u).1 (-u).2 * weylT v.1 v.2) *
          pointOp (0 : PhaseSpace n q)) * weylT (-v).1 (-v).2 := by simp only [mul_assoc]; rfl
    _ = c1 • (weylT u.1 u.2 * weylT (u - v).1 (u - v).2 * weylT (-v).1 (-v).2) := by
        rw [e1, Matrix.mul_smul, Matrix.smul_mul, hP, Matrix.mul_smul, Matrix.smul_mul]
    _ = c1 • (c2 • (weylT (u + (u - v)).1 (u + (u - v)).2 * weylT (-v).1 (-v).2)) := by
        rw [e2, Matrix.smul_mul]
    _ = (c1 * c2 * c3) • weylT ((u - v) + (u - v)).1 ((u - v) + (u - v)).2 := by
        rw [e3, smul_smul, smul_smul]
        congr 2 <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
          Prod.snd_neg] <;> abel

end t4c

/-! ## Theorem 4, part (3): the equality case -/

section t4d
variable {n q : ℕ} [NeZero q]

theorem tr_proj_dot (M : Matrix (Qudits n q) (Qudits n q) ℂ) (ψ : Qudits n q → ℂ) :
    (M * proj ψ).trace = star ψ ⬝ᵥ (M *ᵥ ψ) := by
  rw [tr_proj']; simp [dotProduct, Matrix.mulVec]

theorem proj_herm (ψ : Qudits n q → ℂ) : (proj ψ)ᴴ = proj ψ := by
  ext i j; simp [proj, Matrix.vecMulVec_apply, mul_comm]

theorem proj_tr (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ) : (proj ψ).trace = 1 := by
  unfold proj; rw [Matrix.trace_vecMulVec, dotProduct_comm]; exact hψ

theorem proj_sq (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ) : proj ψ * proj ψ = proj ψ := by
  unfold proj; rw [Matrix.vecMulVec_mul_vecMulVec, hψ, one_smul]

theorem herm_unit_expect (A : Matrix (Qudits n q) (Qudits n q) ℂ) (hA : Aᴴ = A) (hA2 : A * A = 1)
    (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ) :
    (A * proj ψ).trace.re ≤ 1 ∧ ((A * proj ψ).trace.re = 1 → A *ᵥ ψ = ψ) := by
  set m := star ψ ⬝ᵥ (A *ᵥ ψ) with hm
  have htr : (A * proj ψ).trace = m := tr_proj_dot A ψ
  have him : m.im = 0 := by rw [← htr]; exact tr_herm_real _ _ hA (proj_herm ψ)
  set w := A *ᵥ ψ - ψ with hw
  have h1 : star (A *ᵥ ψ) ⬝ᵥ (A *ᵥ ψ) = 1 := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, hA2,
      Matrix.one_mulVec]; exact hψ
  have h3 : star (A *ᵥ ψ) ⬝ᵥ ψ = m := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hA]
  have hww : star w ⬝ᵥ w = 2 - 2 * m := by
    rw [hw, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h3, ← hm]
    have : star ψ ⬝ᵥ ψ = 1 := hψ
    rw [this]; ring
  have hnn : 0 ≤ star w ⬝ᵥ w := dotProduct_star_self_nonneg w
  have hre : 0 ≤ (star w ⬝ᵥ w).re := (Complex.nonneg_iff.mp hnn).1
  rw [hww] at hre
  simp only [Complex.sub_re, Complex.mul_re] at hre
  norm_num at hre
  rw [htr]
  refine ⟨by linarith, fun h => ?_⟩
  have hm1 : m = 1 := Complex.ext (by simpa using h) (by simpa using him)
  have : star w ⬝ᵥ w = 0 := by rw [hww, hm1]; ring
  have hw0 : w = 0 := dotProduct_star_self_eq_zero.mp this
  exact sub_eq_zero.mp hw0

theorem eq_case (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ)
    (hle : ∑ u : PhaseSpace n q, (1 - (pointOp u * proj ψ).trace.re) ^ 3 ≤
      ((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n) :
    ∀ u : PhaseSpace n q, (pointOp u * proj ψ).trace.re = 0 ∨ (pointOp u * proj ψ).trace.re = 1 := by
  set t : PhaseSpace n q → ℝ := fun u => (pointOp u * proj ψ).trace.re with ht
  have hle1 : ∀ u, t u ≤ 1 := fun u =>
    (herm_unit_expect _ (point_herm h2 u) (point_sq h2 u) ψ hψ).1
  have hs1 : ∑ u, t u = (q : ℝ) ^ n := sum_tr_point h2 _ (proj_tr ψ hψ)
  have hs2 : ∑ u, t u ^ 2 = (q : ℝ) ^ n := by
    have := sum_sq_tr_point h2 (proj ψ) (proj_herm ψ)
    rw [sq (proj ψ), proj_sq ψ hψ, proj_tr ψ hψ, Complex.one_re, mul_one] at this
    exact this
  have e1 : ∑ u : PhaseSpace n q, (1 - t u) ^ 3 =
      ((q : ℝ) ^ n) ^ 2 - 3 * ∑ u, t u + 3 * ∑ u, t u ^ 2 - ∑ u, t u ^ 3 := by
    have : ∀ u, (1 - t u) ^ 3 = 1 - 3 * t u + 3 * t u ^ 2 - t u ^ 3 := fun u => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_phase_r]
  have hle' : ∑ u : PhaseSpace n q, (1 - t u) ^ 3 ≤ ((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n := hle
  rw [e1, hs1, hs2] at hle'
  have hsum : ∑ u : PhaseSpace n q, t u ^ 2 * (1 - t u) ≤ 0 := by
    have : ∑ u : PhaseSpace n q, t u ^ 2 * (1 - t u) = ∑ u, t u ^ 2 - ∑ u, t u ^ 3 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [this, hs2]; linarith
  have hnn : ∀ u ∈ Finset.univ, 0 ≤ t u ^ 2 * (1 - t u) := fun u _ =>
    mul_nonneg (sq_nonneg _) (by linarith [hle1 u])
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hsum (Finset.sum_nonneg hnn))
  intro u
  have := hz u (Finset.mem_univ u)
  rcases mul_eq_zero.mp this with h | h
  · left; exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  · right; linarith

end t4d

/-! ## Theorem 4, part (3): the stabilizer subspace of a vector -/

section t4e
variable {n q : ℕ} [NeZero q]

/-- `{w | T_w ψ ∝ ψ}` -/
def stabSet (ψ : Qudits n q → ℂ) : Set (PhaseSpace n q) :=
  {w | ∃ c : ℂ, weylT w.1 w.2 *ᵥ ψ = c • ψ}

theorem stabSet_zero (ψ : Qudits n q → ℂ) : (0 : PhaseSpace n q) ∈ stabSet ψ :=
  ⟨1, by rw [show (0 : PhaseSpace n q).1 = 0 from rfl, show (0 : PhaseSpace n q).2 = 0 from rfl, T_zero,
    Matrix.one_mulVec, one_smul]⟩

theorem stabSet_add (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) {a b : PhaseSpace n q}
    (ha : a ∈ stabSet ψ) (hb : b ∈ stabSet ψ) : a + b ∈ stabSet ψ := by
  obtain ⟨ca, hca⟩ := ha
  obtain ⟨cb, hcb⟩ := hb
  have e := T_mul h2 a.1 a.2 b.1 b.2
  set k := omegaPow q ((2 : ZMod q)⁻¹ * (zdot a.1 b.2 - zdot a.2 b.1)) with hk
  refine ⟨(star k) * (cb * ca), ?_⟩
  have h1 : (weylT a.1 a.2 * weylT b.1 b.2) *ᵥ ψ = (cb * ca) • ψ := by
    rw [← Matrix.mulVec_mulVec, hcb, Matrix.mulVec_smul, hca, smul_smul]
  rw [e, Matrix.smul_mulVec] at h1
  have h3 : weylT (a + b).1 (a + b).2 *ᵥ ψ = star k • (k • (weylT (a.1 + b.1) (a.2 + b.2) *ᵥ ψ)) := by
    rw [smul_smul, om_star_mul, one_smul]; rfl
  rw [h3, h1, smul_smul]

theorem stabSet_nsmul (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) {a : PhaseSpace n q}
    (ha : a ∈ stabSet ψ) (m : ℕ) : m • a ∈ stabSet ψ := by
  induction m with
  | zero => rw [zero_smul]; exact stabSet_zero ψ
  | succ k ih => rw [succ_nsmul]; exact stabSet_add h2 ψ ih ha

/-- the stabilizer subspace -/
def stabSub (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) :
    Submodule (ZMod q) (PhaseSpace n q) where
  carrier := stabSet ψ
  add_mem' := fun ha hb => stabSet_add h2 ψ ha hb
  zero_mem' := stabSet_zero ψ
  smul_mem' := fun c a ha => by
    show c • a ∈ stabSet ψ
    rw [zmod_smul_eq]; exact stabSet_nsmul h2 ψ ha c.val

theorem eig_ne_zero (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) (hψ : ψ ≠ 0)
    (a : PhaseSpace n q) (c : ℂ) (h : weylT a.1 a.2 *ᵥ ψ = c • ψ) : c ≠ 0 := by
  intro hc
  apply hψ
  have : (star (weylT a.1 a.2) * weylT a.1 a.2) *ᵥ ψ = 0 := by
    rw [← Matrix.mulVec_mulVec, h, hc, zero_smul, Matrix.mulVec_zero]
  rwa [T_unit h2, Matrix.one_mulVec] at this

theorem T_comm_ab (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (a b : PhaseSpace n q) :
    weylT a.1 a.2 * weylT b.1 b.2 = omegaPow q (symp a b) • (weylT b.1 b.2 * weylT a.1 a.2) := by
  rw [T_mul h2, T_mul h2, smul_smul, ← om_add]
  rw [show b.1 + a.1 = a.1 + b.1 by abel, show b.2 + a.2 = a.2 + b.2 by abel]
  congr 2
  unfold symp
  rw [zdot_comm b.1 a.2, zdot_comm b.2 a.1]
  linear_combination (zdot a.1 b.2 - zdot a.2 b.1) * h2

theorem stabSet_iso (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) (hψ : ψ ≠ 0)
    {a b : PhaseSpace n q} (ha : a ∈ stabSet ψ) (hb : b ∈ stabSet ψ) : symp a b = 0 := by
  obtain ⟨ca, hca⟩ := ha
  obtain ⟨cb, hcb⟩ := hb
  have hca0 := eig_ne_zero h2 ψ hψ a ca hca
  have hcb0 := eig_ne_zero h2 ψ hψ b cb hcb
  have e := congrArg (fun M => M *ᵥ ψ) (T_comm_ab h2 a b)
  rw [← Matrix.mulVec_mulVec, hcb, Matrix.mulVec_smul, hca, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hca, Matrix.mulVec_smul, hcb, smul_smul, smul_smul, smul_smul] at e
  obtain ⟨i, hi⟩ : ∃ i, ψ i ≠ 0 := by
    by_contra h; push_neg at h; exact hψ (funext h)
  have ei := congrFun e i
  simp only [Pi.smul_apply, smul_eq_mul] at ei
  have : omegaPow q (symp a b) = 1 := by
    have hne : cb * ca * ψ i ≠ 0 := mul_ne_zero (mul_ne_zero hcb0 hca0) hi
    have : (omegaPow q (symp a b) - 1) * (cb * ca * ψ i) = 0 := by linear_combination -ei
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  exact om_eq_one _ this

theorem two_ne_ps (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) {a b : PhaseSpace n q} (h : a + a = b + b) :
    a = b := by
  have h1 : a.1 + a.1 = b.1 + b.1 := congrArg Prod.fst h
  have h3 : a.2 + a.2 = b.2 + b.2 := congrArg Prod.snd h
  exact Prod.ext ((two_ne h2).mp h1) ((two_ne h2).mp h3)

end t4e

/-! ## Theorem 4, part (3): symplectic linear algebra -/

section t4f
variable {n q : ℕ} [NeZero q]

theorem symp_add_r (u v v' : PhaseSpace n q) : symp u (v + v') = symp u v + symp u v' := by
  unfold symp; simp only [Prod.fst_add, Prod.snd_add, zdot_add_r]; ring

theorem symp_sub_l (u u' v : PhaseSpace n q) : symp (u - u') v = symp u v - symp u' v := by
  unfold symp; simp only [Prod.fst_sub, Prod.snd_sub, zdot_sub_l]; ring

theorem symp_sub_r (u v v' : PhaseSpace n q) : symp u (v - v') = symp u v - symp u v' := by
  unfold symp; simp only [Prod.fst_sub, Prod.snd_sub, zdot_sub_r]; ring

theorem zdot_smul_r (c : ZMod q) (z t : Qudits n q) : zdot z (c • t) = c * zdot z t := by
  rw [zdot_comm, zdot_smul_l, zdot_comm]

theorem symp_smul_l (c : ZMod q) (u v : PhaseSpace n q) : symp (c • u) v = c * symp u v := by
  unfold symp; simp only [Prod.smul_fst, Prod.smul_snd, zdot_smul_l]; ring

theorem symp_smul_r (c : ZMod q) (u v : PhaseSpace n q) : symp u (c • v) = c * symp u v := by
  unfold symp; simp only [Prod.smul_fst, Prod.smul_snd, zdot_smul_r]; ring

theorem symp_zero_l (v : PhaseSpace n q) : symp 0 v = 0 := by
  unfold symp; simp [zdot_zero_l]

theorem symp_zero_r (v : PhaseSpace n q) : symp v 0 = 0 := by
  unfold symp; simp [zdot_zero_r]

theorem symp_sum_l {ι : Type} (s : Finset ι) (f : ι → PhaseSpace n q) (v : PhaseSpace n q) :
    symp (∑ i ∈ s, f i) v = ∑ i ∈ s, symp (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_l]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_l, ih]

theorem symp_sum_r {ι : Type} (s : Finset ι) (f : ι → PhaseSpace n q) (v : PhaseSpace n q) :
    symp v (∑ i ∈ s, f i) = ∑ i ∈ s, symp v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_r]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_r, ih]

theorem symp_nondeg (a : PhaseSpace n q) (h : ∀ v, symp a v = 0) : a = 0 := by
  have h1 : ∀ j, a.1 j = 0 := by
    intro j
    have := h ((0, Pi.single j 1) : PhaseSpace n q)
    unfold symp zdot at this
    simpa [Pi.single_apply] using this
  have h3 : ∀ j, a.2 j = 0 := by
    intro j
    have := h ((Pi.single j 1, 0) : PhaseSpace n q)
    unfold symp zdot at this
    simpa [Pi.single_apply] using this
  exact Prod.ext (funext h1) (funext h3)

/-- `v ↦ ([g_i, v])_i` -/
def dualMap (g : Fin n → PhaseSpace n q) : PhaseSpace n q →ₗ[ZMod q] (Fin n → ZMod q) where
  toFun v := fun i => symp (g i) v
  map_add' v w := by funext i; simp [symp_add_r]
  map_smul' c v := by funext i; simp [symp_smul_r]

theorem dualMap_surj [Fact (Nat.Prime q)] (g : Fin n → PhaseSpace n q)
    (hg : LinearIndependent (ZMod q) g) : Function.Surjective (dualMap g) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  set c : Fin n → ZMod q := fun i => f (fun j => if i = j then 1 else 0) with hc
  have hfx : ∀ y : Fin n → ZMod q, f y = ∑ i, y i * c i := by
    intro y; rw [LinearMap.pi_apply_eq_sum_univ f y]; simp [hc, smul_eq_mul]
  have hv : ∀ v, symp (∑ i, c i • g i) v = 0 := by
    intro v
    have hmem : dualMap g v ∈ LinearMap.ker f := hf (LinearMap.mem_range_self _ v)
    rw [LinearMap.mem_ker, hfx] at hmem
    rw [symp_sum_l]
    simp only [symp_smul_l]
    rw [← hmem]
    exact Finset.sum_congr rfl (fun i _ => by simp [dualMap, mul_comm])
  have h0 := symp_nondeg _ hv
  have hc0 := Fintype.linearIndependent_iff.mp hg c h0
  apply hf0
  exact LinearMap.ext (fun y => by rw [hfx, LinearMap.zero_apply]; simp [hc0])

theorem dual_exists [Fact (Nat.Prime q)] (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1)
    (g : Fin n → PhaseSpace n q) (hg : LinearIndependent (ZMod q) g)
    (hiso : ∀ i j, symp (g i) (g j) = 0) :
    ∃ hh : Fin n → PhaseSpace n q, (∀ i j, symp (g i) (hh j) = if i = j then 1 else 0) ∧
      (∀ i j, symp (hh i) (hh j) = 0) := by
  have hs := dualMap_surj g hg
  choose h' hh' using fun j : Fin n => hs (fun i => if i = j then 1 else 0)
  have hgh' : ∀ i j, symp (g i) (h' j) = if i = j then 1 else 0 := by
    intro i j; have := congrFun (hh' j) i; simpa [dualMap] using this
  set cc : Fin n → Fin n → ZMod q := fun i k => (2 : ZMod q)⁻¹ * symp (h' i) (h' k) with hcc
  refine ⟨fun j => h' j - ∑ k, cc j k • g k, fun i j => ?_, fun i j => ?_⟩
  · rw [symp_sub_r, symp_sum_r]
    simp only [symp_smul_r, hiso, mul_zero, Finset.sum_const_zero, sub_zero]
    exact hgh' i j
  · simp only [symp_sub_l, symp_sub_r, symp_sum_l, symp_sum_r, symp_smul_l, symp_smul_r, hiso,
      mul_zero, Finset.sum_const_zero, sub_zero]
    have e1 : ∀ k, symp (g k) (h' j) = if k = j then 1 else 0 := fun k => hgh' k j
    have e2 : ∀ l, symp (h' i) (g l) = -(if l = i then 1 else 0) := by
      intro l; rw [symp_anti, hgh' l i]
    simp only [e1, e2, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hcc]
    simp only
    rw [symp_anti (h' i) (h' j)]
    linear_combination (-(symp (h' i) (h' j))) * h2

end t4f

/-! ## Theorem 4, part (3): the Clifford unitary attached to a stabilizer vector -/

section t4g
variable {n q : ℕ} [NeZero q]

def hvec (hh : Fin n → PhaseSpace n q) (x : Qudits n q) : PhaseSpace n q := ∑ j, x j • hh j

def gvec (g : Fin n → PhaseSpace n q) (z : Qudits n q) : PhaseSpace n q := ∑ i, z i • g i

theorem hvec_add (hh : Fin n → PhaseSpace n q) (x y : Qudits n q) :
    hvec hh (x + y) = hvec hh x + hvec hh y := by
  simp only [hvec, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem hvec_zero (hh : Fin n → PhaseSpace n q) : hvec hh 0 = 0 := by
  simp [hvec]

theorem hvec_sub (hh : Fin n → PhaseSpace n q) (x y : Qudits n q) :
    hvec hh (y - x) = hvec hh y - hvec hh x := by
  simp only [hvec, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem gvec_add (g : Fin n → PhaseSpace n q) (z z' : Qudits n q) :
    gvec g (z + z') = gvec g z + gvec g z' := by
  simp only [gvec, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem symp_g_hvec (g hh : Fin n → PhaseSpace n q)
    (hgh : ∀ i j, symp (g i) (hh j) = if i = j then 1 else 0) (i : Fin n) (x : Qudits n q) :
    symp (g i) (hvec hh x) = x i := by
  unfold hvec
  rw [symp_sum_r]
  simp only [symp_smul_r, hgh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem symp_gvec_hvec (g hh : Fin n → PhaseSpace n q)
    (hgh : ∀ i j, symp (g i) (hh j) = if i = j then 1 else 0) (z x : Qudits n q) :
    symp (gvec g z) (hvec hh x) = zdot z x := by
  unfold gvec
  rw [symp_sum_l]
  simp only [symp_smul_l, symp_g_hvec g hh hgh]
  rfl

theorem symp_hvec_hvec (hh : Fin n → PhaseSpace n q) (hhh : ∀ i j, symp (hh i) (hh j) = 0)
    (x y : Qudits n q) : symp (hvec hh x) (hvec hh y) = 0 := by
  unfold hvec
  rw [symp_sum_l]
  simp only [symp_smul_l, symp_sum_r, symp_smul_r, hhh, mul_zero, Finset.sum_const_zero]

theorem dot_mul (M N : Matrix (Qudits n q) (Qudits n q) ℂ) (v u : Qudits n q → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (N *ᵥ u) = star v ⬝ᵥ ((star M * N) *ᵥ u) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose]

theorem vanish (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ)
    (g0 w : PhaseSpace n q) (hg0 : g0 ∈ stabSet ψ) (hne : symp g0 w ≠ 0) :
    star ψ ⬝ᵥ (weylT w.1 w.2 *ᵥ ψ) = 0 := by
  obtain ⟨c, hc⟩ := hg0
  have hcc : star c * c = 1 := by
    have h := dot_mul (weylT g0.1 g0.2) (weylT g0.1 g0.2) ψ ψ
    rw [T_unit h2, Matrix.one_mulVec, hc, star_smul, smul_dotProduct, dotProduct_smul] at h
    have h' : star ψ ⬝ᵥ ψ = 1 := hψ
    rw [h', smul_eq_mul, smul_eq_mul, mul_one] at h
    rw [← h, mul_comm]
  set m := star ψ ⬝ᵥ (weylT w.1 w.2 *ᵥ ψ) with hm
  have hX1 : star (weylT g0.1 g0.2 *ᵥ ψ) ⬝ᵥ ((weylT w.1 w.2 * weylT g0.1 g0.2) *ᵥ ψ) = m := by
    rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, hcc, one_mul]
  have hX2 : star (weylT g0.1 g0.2 *ᵥ ψ) ⬝ᵥ ((weylT w.1 w.2 * weylT g0.1 g0.2) *ᵥ ψ) =
      omegaPow q (symp w g0) * m := by
    rw [T_comm_ab h2 w g0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      dot_mul, T_unit h2, Matrix.one_mulVec]
  have hom : omegaPow q (symp w g0) ≠ 1 := by
    intro h
    apply hne
    have := om_eq_one _ h
    rw [symp_anti] at this
    exact neg_eq_zero.mp this
  have : (omegaPow q (symp w g0) - 1) * m = 0 := by
    rw [sub_mul, one_mul, ← hX2, hX1, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hom
  · exact h

/-- the unitary with columns `T_{h(x)} ψ` -/
noncomputable def Umat (hh : Fin n → PhaseSpace n q) (ψ : Qudits n q → ℂ) :
    Matrix (Qudits n q) (Qudits n q) ℂ :=
  Matrix.of fun s x => (weylT (hvec hh x).1 (hvec hh x).2 *ᵥ ψ) s

theorem Umat_col (hh : Fin n → PhaseSpace n q) (ψ : Qudits n q → ℂ) (x : Qudits n q) :
    (fun s => Umat hh ψ s x) = weylT (hvec hh x).1 (hvec hh x).2 *ᵥ ψ := rfl

theorem Umat_orth (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ)
    (g hh : Fin n → PhaseSpace n q) (hgS : ∀ i, g i ∈ stabSet ψ)
    (hgh : ∀ i j, symp (g i) (hh j) = if i = j then 1 else 0) :
    star (Umat hh ψ) * Umat hh ψ = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e : ∑ s, star (Umat hh ψ) x s * Umat hh ψ s y =
      star (weylT (hvec hh x).1 (hvec hh x).2 *ᵥ ψ) ⬝ᵥ (weylT (hvec hh y).1 (hvec hh y).2 *ᵥ ψ) := by
    simp only [Matrix.star_apply, dotProduct, Pi.star_apply]; rfl
  rw [e, dot_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, T_unit h2, Matrix.one_mulVec]; exact hψ
  · rw [if_neg hxy, star_T h2, T_mul h2, Matrix.smul_mulVec, dotProduct_smul]
    obtain ⟨i, hi⟩ : ∃ i, (y - x) i ≠ 0 := by
      by_contra h; push_neg at h; apply hxy; funext i; have := h i
      simp only [Pi.sub_apply, sub_eq_zero] at this; exact this.symm
    have hv := vanish h2 ψ hψ (g i) (hvec hh y - hvec hh x) (hgS i)
      (by rw [← hvec_sub, symp_g_hvec g hh hgh]; exact hi)
    have e2 : (-(hvec hh x).1 + (hvec hh y).1) = (hvec hh y - hvec hh x).1 := by
      simp only [Prod.fst_sub]; abel
    have e3 : (-(hvec hh x).2 + (hvec hh y).2) = (hvec hh y - hvec hh x).2 := by
      simp only [Prod.snd_sub]; abel
    rw [e2, e3, hv, smul_zero]

end t4g

/-! ## Theorem 4, part (3): the unitary is Clifford -/

section t4h
variable {n q : ℕ} [NeZero q]

theorem Umat_X (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (hh : Fin n → PhaseSpace n q)
    (hhh : ∀ i j, symp (hh i) (hh j) = 0) (ψ : Qudits n q → ℂ) (y : Qudits n q) :
    Umat hh ψ * weylX y = weylT (hvec hh y).1 (hvec hh y).2 * Umat hh ψ := by
  ext s x
  have lhs : (Umat hh ψ * weylX y) s x = Umat hh ψ s (x + y) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x + y)]
    · simp [weylX]
    · intro r _ hr; simp [weylX, hr]
    · simp
  have rhs : (weylT (hvec hh y).1 (hvec hh y).2 * Umat hh ψ) s x =
      ((weylT (hvec hh y).1 (hvec hh y).2 * weylT (hvec hh x).1 (hvec hh x).2) *ᵥ ψ) s := by
    rw [← Matrix.mulVec_mulVec]; rfl
  rw [lhs, rhs, T_mul h2]
  have hph : (2 : ZMod q)⁻¹ * (zdot (hvec hh y).1 (hvec hh x).2 - zdot (hvec hh y).2 (hvec hh x).1) = 0 := by
    have := symp_hvec_hvec hh hhh y x
    unfold symp at this; rw [this, mul_zero]
  rw [hph, om_zero, one_smul]
  show (weylT (hvec hh (x + y)).1 (hvec hh (x + y)).2 *ᵥ ψ) s = _
  rw [hvec_add]
  simp only [Prod.fst_add, Prod.snd_add, add_comm]

theorem Umat_Z (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (g hh : Fin n → PhaseSpace n q)
    (hgh : ∀ i j, symp (g i) (hh j) = if i = j then 1 else 0) (ψ : Qudits n q → ℂ) (z : Qudits n q)
    (c : ℂ) (hc : weylT (gvec g z).1 (gvec g z).2 *ᵥ ψ = c • ψ) :
    weylT (gvec g z).1 (gvec g z).2 * Umat hh ψ = c • (Umat hh ψ * weylZ z) := by
  ext s x
  have rhs : (Umat hh ψ * weylZ z) s x = Umat hh ψ s x * omegaPow q (zdot z x) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [weylZ]
    · intro r _ hr; simp [weylZ, hr]
    · simp
  have lhs : (weylT (gvec g z).1 (gvec g z).2 * Umat hh ψ) s x =
      ((weylT (gvec g z).1 (gvec g z).2 * weylT (hvec hh x).1 (hvec hh x).2) *ᵥ ψ) s := by
    rw [← Matrix.mulVec_mulVec]; rfl
  rw [Matrix.smul_apply, rhs, lhs, T_comm_ab h2 (gvec g z) (hvec hh x), Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, symp_gvec_hvec g hh hgh]
  simp only [Pi.smul_apply, smul_eq_mul]
  show omegaPow q (zdot z x) * (c * (weylT (hvec hh x).1 (hvec hh x).2 *ᵥ ψ) s) =
    c * ((weylT (hvec hh x).1 (hvec hh x).2 *ᵥ ψ) s * omegaPow q (zdot z x))
  ring

theorem T_pow (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (a : PhaseSpace n q) (m : ℕ) :
    weylT a.1 a.2 ^ m = weylT (m • a).1 (m • a).2 := by
  induction m with
  | zero => simp only [pow_zero, zero_smul]; exact T_zero.symm
  | succ k ih =>
    rw [pow_succ, ih, T_mul h2]
    have hz : (2 : ZMod q)⁻¹ * (zdot (k • a).1 a.2 - zdot (k • a).2 a.1) = 0 := by
      rw [show (k • a).1 = ((k : ZMod q)) • a.1 by rw [Prod.smul_fst, Nat.cast_smul_eq_nsmul],
        show (k • a).2 = ((k : ZMod q)) • a.2 by rw [Prod.smul_snd, Nat.cast_smul_eq_nsmul],
        zdot_smul_l, zdot_smul_l, zdot_comm a.2 a.1, sub_self, mul_zero]
    rw [hz, om_zero, one_smul, succ_nsmul]; rfl

theorem eig_root [Fact (Nat.Prime q)] (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ)
    (hψ : ψ ≠ 0) (a : PhaseSpace n q) (c : ℂ) (hc : weylT a.1 a.2 *ᵥ ψ = c • ψ) :
    ∃ b : ZMod q, c = omegaPow q b := by
  have hp : Nat.Prime q := Fact.out
  haveI : Fact (1 < q) := ⟨hp.one_lt⟩
  have hpow : ∀ m : ℕ, (weylT a.1 a.2 ^ m) *ᵥ ψ = c ^ m • ψ := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hq1 : c ^ q = 1 := by
    have := hpow q
    rw [T_pow h2, show q • a = 0 by rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_self, zero_smul]] at this
    rw [show (0 : PhaseSpace n q).1 = 0 from rfl, show (0 : PhaseSpace n q).2 = 0 from rfl, T_zero,
      Matrix.one_mulVec] at this
    obtain ⟨i, hi⟩ : ∃ i, ψ i ≠ 0 := by
      by_contra h; push_neg at h; exact hψ (funext h)
    have hi' := congrFun this i
    simp only [Pi.smul_apply, smul_eq_mul] at hi'
    have : (c ^ q - 1) * ψ i = 0 := by linear_combination -hi'
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hi
  have hprim : IsPrimitiveRoot (omegaPow q 1) q := by
    have := Complex.isPrimitiveRoot_exp q hp.ne_zero
    unfold omegaPow
    rw [ZMod.val_one]
    convert this using 2
    push_cast; ring
  obtain ⟨i, _, hi⟩ := hprim.eq_pow_of_pow_eq_one hq1
  exact ⟨(i : ZMod q), by rw [← hi, ← om_nsmul, nsmul_eq_mul, mul_one]⟩

end t4h

/-! ## Theorem 4, part (3): binary Wigner function ⇒ stabilizer state -/

section t4i
variable {n q : ℕ} [NeZero q]

theorem Umat_conj_mem [Fact (Nat.Prime q)] (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1)
    (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ) (hψ0 : ψ ≠ 0) (g hh : Fin n → PhaseSpace n q)
    (hgS : ∀ i, g i ∈ stabSet ψ) (hgh : ∀ i j, symp (g i) (hh j) = if i = j then 1 else 0)
    (hhh : ∀ i j, symp (hh i) (hh j) = 0) (z x : Qudits n q) :
    ∃ (a : ZMod q) (w : PhaseSpace n q),
      Umat hh ψ * weylT z x * star (Umat hh ψ) = omegaPow q a • weylT w.1 w.2 := by
  set U := Umat hh ψ with hUdef
  have hU1 : star U * U = 1 := Umat_orth h2 ψ hψ g hh hgS hgh
  have hU2 : U * star U = 1 := mul_eq_one_comm.mp hU1
  have hX : U * weylX x * star U = weylT (hvec hh x).1 (hvec hh x).2 := by
    rw [Umat_X h2 hh hhh ψ x, mul_assoc, hU2, mul_one]
  have hgm : gvec g z ∈ stabSet ψ := by
    have : gvec g z ∈ stabSub h2 ψ :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hgS i))
    exact this
  obtain ⟨c, hc⟩ := hgm
  have hc0 : c ≠ 0 := eig_ne_zero h2 ψ hψ0 _ c hc
  obtain ⟨b, hb⟩ := eig_root h2 ψ hψ0 _ c hc
  have hZ : U * weylZ z * star U = omegaPow q (-b) • weylT (gvec g z).1 (gvec g z).2 := by
    have e := Umat_Z h2 g hh hgh ψ z c hc
    have e2 : U * weylZ z = c⁻¹ • (weylT (gvec g z).1 (gvec g z).2 * U) := by
      rw [e, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hinv : c⁻¹ = omegaPow q (-b) := by
      rw [hb]; apply inv_eq_of_mul_eq_one_left; rw [← om_add, neg_add_cancel, om_zero]
    rw [e2, Matrix.smul_mul, mul_assoc, hU2, mul_one, hinv]
  have hT : U * weylT z x * star U = omegaPow q (-(2 : ZMod q)⁻¹ * zdot z x) •
      ((U * weylZ z * star U) * (U * weylX x * star U)) := by
    have e : U * (weylZ z * weylX x) * star U = (U * weylZ z * star U) * (U * weylX x * star U) := by
      calc U * (weylZ z * weylX x) * star U = U * weylZ z * 1 * weylX x * star U := by
            simp only [mul_one, mul_assoc]
        _ = _ := by rw [← hU1]; simp only [mul_assoc]
    rw [T_def, Matrix.mul_smul, Matrix.smul_mul, e]
  rw [hT, hZ, hX, Matrix.smul_mul, T_mul h2, smul_smul, smul_smul, ← om_add, ← om_add]
  exact ⟨_, gvec g z + hvec hh x, rfl⟩

theorem Umat_unitary (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ)
    (g hh : Fin n → PhaseSpace n q) (hgS : ∀ i, g i ∈ stabSet ψ)
    (hgh : ∀ i j, symp (g i) (hh j) = if i = j then 1 else 0) :
    Umat hh ψ ∈ unitaryGroup (Qudits n q) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (Umat_orth h2 ψ hψ g hh hgS hgh)

theorem Umat_cliff [Fact (Nat.Prime q)] (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1)
    (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ) (hψ0 : ψ ≠ 0) (g hh : Fin n → PhaseSpace n q)
    (hgS : ∀ i, g i ∈ stabSet ψ) (hgh : ∀ i j, symp (g i) (hh j) = if i = j then 1 else 0)
    (hhh : ∀ i j, symp (hh i) (hh j) = 0) :
    (⟨Umat hh ψ, Umat_unitary h2 ψ hψ g hh hgS hgh⟩ : unitaryGroup (Qudits n q) ℂ) ∈ cliffordQ n q := by
  set Uu : unitaryGroup (Qudits n q) ℂ := ⟨Umat hh ψ, Umat_unitary h2 ψ hψ g hh hgS hgh⟩ with hUu
  have fwd : ∀ h ∈ hwSet n q, Uu * h * Uu⁻¹ ∈ hwSet n q := by
    intro h hmem
    obtain ⟨a, z, x, hax⟩ := hmem
    obtain ⟨a', w, hw⟩ := Umat_conj_mem h2 ψ hψ hψ0 g hh hgS hgh hhh z x
    refine ⟨a + a', w.1, w.2, ?_⟩
    show Umat hh ψ * (h : Matrix (Qudits n q) (Qudits n q) ℂ) * star (Umat hh ψ) = _
    rw [hax, Matrix.mul_smul, Matrix.smul_mul, hw, smul_smul, ← om_add]
  have hmaps : Set.MapsTo (fun h => Uu * h * Uu⁻¹) (hwSet n q) (hwSet n q) := fun h hh => fwd h hh
  have hinj : Set.InjOn (fun h => Uu * h * Uu⁻¹) (hwSet n q) := by
    intro a _ b _ hab
    exact mul_left_cancel (mul_right_cancel hab)
  have hbij := (hw_finite.injOn_iff_bijOn_of_mapsTo hmaps).mp hinj
  rw [cliffordQ, Subgroup.mem_set_normalizer_iff]
  intro h
  refine ⟨fwd h, fun hk => ?_⟩
  obtain ⟨h', hh', he⟩ := hbij.surjOn hk
  have : h' = h := mul_left_cancel (mul_right_cancel he)
  rw [← this]; exact hh'

theorem Umat_zero (hh : Fin n → PhaseSpace n q) (ψ : Qudits n q → ℂ) :
    Umat hh ψ *ᵥ zeroKet n q = ψ := by
  funext s
  simp only [Matrix.mulVec, dotProduct, zeroKet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  show (weylT (hvec hh 0).1 (hvec hh 0).2 *ᵥ ψ) s = ψ s
  rw [hvec_zero, show (0 : PhaseSpace n q).1 = 0 from rfl, show (0 : PhaseSpace n q).2 = 0 from rfl,
    T_zero, Matrix.one_mulVec]

theorem stab_of_binary [Fact (Nat.Prime q)] (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1)
    (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ)
    (hbin : ∀ u : PhaseSpace n q, (pointOp u * proj ψ).trace.re = 0 ∨ (pointOp u * proj ψ).trace.re = 1) :
    proj ψ ∈ stabPureQ n q := by
  classical
  have hp : Nat.Prime q := Fact.out
  have hψ0 : ψ ≠ 0 := by
    intro h; have : star ψ ⬝ᵥ ψ = 1 := hψ; rw [h] at this; simp at this
  set t : PhaseSpace n q → ℝ := fun u => (pointOp u * proj ψ).trace.re with ht
  set S : Finset (PhaseSpace n q) := Finset.univ.filter (fun u => t u = 1) with hS
  have hfix : ∀ u ∈ S, pointOp u *ᵥ ψ = ψ := by
    intro u hu
    have hu' : t u = 1 := (Finset.mem_filter.mp hu).2
    exact (herm_unit_expect _ (point_herm h2 u) (point_sq h2 u) ψ hψ).2 hu'
  have hcard : (S.card : ℝ) = (q : ℝ) ^ n := by
    have h1 : ∑ u, t u = (q : ℝ) ^ n := sum_tr_point h2 _ (proj_tr ψ hψ)
    have h3 : ∑ u, t u = ∑ u, (if t u = 1 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rcases hbin u with h | h
      · have : ¬ t u = 1 := by simp only [ht]; rw [h]; norm_num
        rw [if_neg this]; exact h
      · rw [if_pos h]; exact h
    rw [← h1, h3, Finset.sum_boole]
  have hcardN : S.card = q ^ n := by exact_mod_cast hcard
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hcardN]; exact pow_pos hp.pos n
  obtain ⟨u0, hu0⟩ := hSne
  -- the map into the stabilizer set
  have hmapS : ∀ u ∈ S, (u - u0) + (u - u0) ∈ stabSet ψ := by
    intro u hu
    obtain ⟨c, hc0, hcm⟩ := point_mul_ex h2 u u0
    refine ⟨c⁻¹, ?_⟩
    have e : (pointOp u * pointOp u0) *ᵥ ψ = ψ := by
      rw [← Matrix.mulVec_mulVec, hfix u0 hu0, hfix u hu]
    rw [hcm, Matrix.smul_mulVec] at e
    calc weylT (u - u0 + (u - u0)).1 (u - u0 + (u - u0)).2 *ᵥ ψ
        = c⁻¹ • (c • (weylT (u - u0 + (u - u0)).1 (u - u0 + (u - u0)).2 *ᵥ ψ)) := by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • ψ := by rw [e]
  set G := stabSub h2 ψ with hG
  have hcardG : q ^ n ≤ Fintype.card G := by
    rw [← hcardN, Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn (fun u => (u - u0) + (u - u0)) ?_ ?_
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact hmapS u hu
    · intro a _ b _ hab
      have := two_ne_ps h2 hab
      simpa using this
  have hfin : n ≤ Module.finrank (ZMod q) G := by
    rw [Module.card_eq_pow_finrank (K := ZMod q) (V := G), ZMod.card] at hcardG
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcardG
  set b := Module.finBasis (ZMod q) G with hb
  set g : Fin n → PhaseSpace n q := fun i => ((b (Fin.castLE hfin i) : G) : PhaseSpace n q) with hgdef
  have hgS : ∀ i, g i ∈ stabSet ψ := fun i => (b (Fin.castLE hfin i)).2
  have hgli : LinearIndependent (ZMod q) g := by
    have h1 := b.linearIndependent.comp (Fin.castLE hfin) (Fin.castLE_injective hfin)
    exact h1.map' G.subtype (Submodule.ker_subtype G)
  have hgg : ∀ i j, symp (g i) (g j) = 0 := fun i j => stabSet_iso h2 ψ hψ0 (hgS i) (hgS j)
  obtain ⟨hh, hgh, hhh⟩ := dual_exists h2 g hgli hgg
  refine ⟨⟨Umat hh ψ, Umat_unitary h2 ψ hψ g hh hgS hgh⟩,
    Umat_cliff h2 ψ hψ hψ0 g hh hgS hgh hhh, ?_⟩
  show proj ψ = Umat hh ψ * proj (zeroKet n q) * star (Umat hh ψ)
  symm
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Umat_zero, Matrix.star_eq_conjTranspose (Umat hh ψ),
    ← Matrix.star_mulVec, Umat_zero]

end t4i

/-! ## Theorem 4, part (3) assembly -/

section t4j
variable {n q : ℕ} [NeZero q]

theorem stab_sum3_le (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (σ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hσ : σ ∈ stabQ n q) :
    ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) ^ 3 ≤ ((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n := by
  have hK := stabQ_Kset h2 hσ
  calc ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) ^ 3
      ≤ ∑ u : PhaseSpace n q, (1 - (pointOp u * σ).trace.re) := by
        apply Finset.sum_le_sum; intro u _
        exact pow_le_of_le_one (by linarith [(hK.2 u).2]) (by linarith [(hK.2 u).1]) (by norm_num)
    _ = ((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n := by
        rw [Finset.sum_sub_distrib, sum_tr_point h2 σ hK.1, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, card_phase_r]

theorem zero_sum3 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) :
    ∑ u : PhaseSpace n q, (1 - (pointOp u * proj (zeroKet n q)).trace.re) ^ 3 =
      ((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n := by
  rw [Fintype.sum_prod_type]
  have e : ∀ (z x : Qudits n q), (1 - (pointOp ((z, x) : PhaseSpace n q) * proj (zeroKet n q)).trace.re) ^ 3 =
      if x = 0 then 0 else 1 := by
    intro z x
    rw [point_zeroKet h2]
    split_ifs <;> simp
  simp only [e, sum_ite_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_qudits_r]
  ring

theorem norm3_le (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) (σ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hσ : σ ∈ stabQ n q) :
    weNorm (wignerSeed n q) (cliffordQ n q) 3 σ ≤
      ((((q : ℝ) ^ n) ^ 2)⁻¹ * (((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n)) ^ ((3 : ℕ) : ℝ)⁻¹ := by
  have hK := stabQ_Kset h2 hσ
  have hd : (0 : ℝ) < (q : ℝ) ^ n := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  unfold weNorm
  rw [cliff_moment3 h2 _ hK.1]
  apply Real.rpow_le_rpow
  · apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun u _ => pow_nonneg (by linarith [(hK.2 u).2]) 3)
  · exact mul_le_mul_of_nonneg_left (stab_sum3_le h2 σ hσ) (by positivity)
  · positivity

theorem thr3 (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1) :
    weThreshold (wignerSeed n q) (cliffordQ n q) 3 (stabQ n q) =
      ((((q : ℝ) ^ n) ^ 2)⁻¹ * (((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n)) ^ ((3 : ℕ) : ℝ)⁻¹ := by
  have hz1 : (proj (zeroKet n q)).trace = 1 := (stabQ_Kset h2 zero_mem_stabQ).1
  unfold weThreshold
  apply IsGreatest.csSup_eq
  refine ⟨⟨proj (zeroKet n q), zero_mem_stabQ, ?_⟩, ?_⟩
  · show weNorm (wignerSeed n q) (cliffordQ n q) 3 (proj (zeroKet n q)) = _
    unfold weNorm
    rw [cliff_moment3 h2 _ hz1, zero_sum3 h2]
  · rintro _ ⟨σ, hσ, rfl⟩
    exact norm3_le h2 σ hσ

theorem t4_part3 [Fact (Nat.Prime q)] (h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1)
    (ψ : Qudits n q → ℂ) (hψ : IsUnitVec ψ) :
    (weThreshold (wignerSeed n q) (cliffordQ n q) 3 (stabQ n q) <
        weNorm (wignerSeed n q) (cliffordQ n q) 3 (proj ψ) ↔ proj ψ ∉ stabPureQ n q) := by
  have hd : (0 : ℝ) < (q : ℝ) ^ n := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have hbdd : BddAbove ((fun σ => weNorm (wignerSeed n q) (cliffordQ n q) 3 σ) '' stabQ n q) := by
    refine ⟨((((q : ℝ) ^ n) ^ 2)⁻¹ * (((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n)) ^ ((3 : ℕ) : ℝ)⁻¹, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact norm3_le h2 σ hσ
  constructor
  · intro hlt hmem
    have hle : weNorm (wignerSeed n q) (cliffordQ n q) 3 (proj ψ) ≤
        weThreshold (wignerSeed n q) (cliffordQ n q) 3 (stabQ n q) := by
      unfold weThreshold
      exact le_csSup hbdd ⟨proj ψ, subset_convexHull ℝ _ hmem, rfl⟩
    linarith
  · intro hnot
    by_contra hle
    push_neg at hle
    apply hnot
    apply stab_of_binary h2 ψ hψ
    apply eq_case h2 ψ hψ
    rw [thr3 h2] at hle
    unfold weNorm at hle
    rw [cliff_moment3 h2 _ (proj_tr ψ hψ)] at hle
    have hM0 : 0 ≤ (((q : ℝ) ^ n) ^ 2)⁻¹ * (((q : ℝ) ^ n) ^ 2 - (q : ℝ) ^ n) := by
      apply mul_nonneg (by positivity)
      have : (1 : ℝ) ≤ (q : ℝ) ^ n := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
        exact one_le_pow₀ this
      nlinarith
    have hMψ : 0 ≤ (((q : ℝ) ^ n) ^ 2)⁻¹ *
        ∑ u : PhaseSpace n q, (1 - (pointOp u * proj ψ).trace.re) ^ 3 := by
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun u _ => pow_nonneg (by
        linarith [(herm_unit_expect _ (point_herm h2 u) (point_sq h2 u) ψ hψ).1]) 3)
    have h3 := (Real.rpow_le_rpow_iff hMψ hM0 (by positivity)).mp hle
    exact le_of_mul_le_mul_left h3 (by positivity)

end t4j

end WitnessExpansion

open WitnessExpansion
/-- **Theorem 4** (WE 3-criterion with Clifford group for odd-prime-dimensional qudit magic),
arXiv:2606.27105v1, p. 9. For `q` an odd prime and `d = q^n`: for every `n`-qudit state `ρ`,
`‖ρ‖³_{Ã_{0_{2n}},Cl_{n,q},3} = 1 − 3/d + (3/d)Tr(ρ²) − d Σ_{u∈V} W_ρ(u)³` (45) with
`W_ρ(u) = Tr(A_uρ)/d` (46); the stabilizer threshold is `C_{Ã_{0_{2n}},Cl_{n,q},α} = (1 − 1/d)^{1/α}`
for every `α ≥ 1` (47); and for every pure state `ψ = |ψ⟩⟨ψ|`,
`‖ψ‖_{Ã,Cl_{n,q},3} > C_{Ã,Cl_{n,q},3} ⇔ ψ ∉ Σ_{n,q}` (48). -/
theorem solution (n q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (∀ ρ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ →
      weMoment (wignerSeed n q) (cliffordQ n q) 3 ρ =
        1 - 3 / (q : ℝ) ^ n + 3 / (q : ℝ) ^ n * (ρ ^ 2).trace.re -
          (q : ℝ) ^ n * ∑ u : PhaseSpace n q, wigner ρ u ^ 3) ∧
    (∀ α : ℝ, 1 ≤ α →
      weThresholdR (wignerSeed n q) (cliffordQ n q) α (stabQ n q) = (1 - 1 / (q : ℝ) ^ n) ^ α⁻¹) ∧
    (∀ ψ : Qudits n q → ℂ, IsUnitVec ψ →
      (weThreshold (wignerSeed n q) (cliffordQ n q) 3 (stabQ n q) <
          weNorm (wignerSeed n q) (cliffordQ n q) 3 (proj ψ) ↔ proj ψ ∉ stabPureQ n q)) := by
  have hp : Nat.Prime q := Fact.out
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  exact ⟨fun ρ hρ => t4_part1 h2 ρ hρ, fun α hα => t4_part2 h2 α hα, fun ψ hψ => t4_part3 h2 ψ hψ⟩
