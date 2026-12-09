-- Prove2me | solution 1 for DPVerify.gate_bounds
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T02:56:25.312576+00:00
-- url     : https://prove2.me/submissions/64099357-630a-4f9e-98cc-ab3a2b8faf9b

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_6d.hex_88.Def_DPVerify_gate
import Definitions.hex_43.hex_3b.Def_DPVerify_gridMean
import Theorems.hex_54.hex_91.Thm_DPVerify_integral_bound

open DPVerify
open scoped BigOperators

private noncomputable def gateSlopeAux (κ u x : ℝ) : ℝ :=
  (2 * κ ^ 2 * x * u ^ 2) / ((u ^ 2 + κ ^ 2 * x ^ 2) ^ 2)

private noncomputable def major (κ u x : ℝ) : ℝ :=
  (2 * κ ^ 2 * x) / (u ^ 2 + κ ^ 2 * x ^ 2)

private lemma denomNode (κ u x : ℝ) (hu : 0 < u) : 0 < u ^ 2 + κ ^ 2 * x ^ 2 := by
  positivity

private lemma gateDeriv (κ u x : ℝ) (hd : u ^ 2 + κ ^ 2 * x ^ 2 ≠ 0) :
    HasDerivAt (fun y : ℝ => gate κ y u) (gateSlopeAux κ u x) x := by
  have hn : HasDerivAt (fun y : ℝ => κ ^ 2 * y ^ 2) (κ ^ 2 * (2 * x)) x := by
    simpa [id_eq] using (((hasDerivAt_id x).pow 2).const_mul (κ ^ 2))
  have he := hn.const_add (u ^ 2)
  change HasDerivAt (fun y : ℝ => κ ^ 2 * y ^ 2 / (u ^ 2 + κ ^ 2 * y ^ 2)) _ x
  refine (hn.div he hd).congr_deriv ?_
  unfold gateSlopeAux
  field_simp [hd]
  <;> ring

private lemma slopeBound (κ u x : ℝ) (hx : 0 ≤ x) :
    gateSlopeAux κ u x ≤ major κ u x := by
  unfold gateSlopeAux major
  let d := u ^ 2 + κ ^ 2 * x ^ 2
  have hnon : 0 ≤ d := by dsimp [d]; positivity
  change (2 * κ ^ 2 * x * u ^ 2) / d ^ 2 ≤ (2 * κ ^ 2 * x) / d
  rcases hnon.eq_or_lt with h | h
  · simp [← h]
  · have h1 : u ^ 2 ≤ d := by dsimp [d]; exact le_add_of_nonneg_right (by positivity)
    have h2 : (2 * κ ^ 2 * x) * u ^ 2 ≤ (2 * κ ^ 2 * x) * d :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    apply (div_le_div_iff₀ (pow_pos h 2) h).mpr
    calc
      (2 * κ ^ 2 * x * u ^ 2) * d ≤ (2 * κ ^ 2 * x * d) * d :=
        mul_le_mul_of_nonneg_right h2 h.le
      _ = (2 * κ ^ 2 * x) * d ^ 2 := by ring

private lemma gateFactor (κ : ℝ) (hκ : 0 < κ) (u x : ℝ) :
    gate κ x u = x * (x / (u ^ 2 / κ ^ 2 + x ^ 2)) := by
  have hk : κ ^ 2 ≠ 0 := by positivity
  unfold gate
  have he : u ^ 2 + κ ^ 2 * x ^ 2 = κ ^ 2 * (u ^ 2 / κ ^ 2 + x ^ 2) := by
    field_simp [hk]
    <;> ring
  rw [he, mul_div_mul_left _ _ hk, pow_two, mul_div_assoc]

private lemma majorFactor (κ : ℝ) (hκ : 0 < κ) (u x : ℝ) :
    major κ u x = 2 * (x / (u ^ 2 / κ ^ 2 + x ^ 2)) := by
  have hk : κ ^ 2 ≠ 0 := by positivity
  unfold major
  have he : u ^ 2 + κ ^ 2 * x ^ 2 = κ ^ 2 * (u ^ 2 / κ ^ 2 + x ^ 2) := by
    field_simp [hk]
    <;> ring
  rw [he, ← mul_div_assoc]
  rw [show 2 * κ ^ 2 * x = κ ^ 2 * (2 * x) by ring]
  exact mul_div_mul_left _ _ hk

private lemma gridConstMul (L : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    gridMean L (fun u => c * f u) = c * gridMean L f := by
  unfold gridMean
  rw [← Finset.mul_sum]
  ring

private lemma gridMono (L : ℕ) (f g : ℝ → ℝ)
    (h : ∀ u, f u ≤ g u) : gridMean L f ≤ gridMean L g := by
  unfold gridMean
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h _) (by positivity)

private lemma nodePositive (L k : ℕ) (hL : 1 ≤ L) (hk : k ∈ Finset.Icc 1 L) :
    0 < (k : ℝ) / L := by
  have hLn : 0 < L := hL
  have hkn : 0 < k := (Finset.mem_Icc.mp hk).1
  apply div_pos <;> exact_mod_cast ‹0 < _›

private lemma gateMono (κ u p q : ℝ) (hu : 0 < u) (hq : 0 ≤ q) (hqp : q ≤ p) :
    gate κ q u ≤ gate κ p u := by
  unfold gate
  apply (div_le_div_iff₀ (denomNode κ u q hu) (denomNode κ u p hu)).mpr
  have hsq : q ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hq hqp 2
  have hn := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ κ ^ 2 * u ^ 2 by positivity)
  calc
    κ ^ 2 * q ^ 2 * (u ^ 2 + κ ^ 2 * p ^ 2)
      = κ ^ 2 * u ^ 2 * q ^ 2 + κ ^ 4 * (q * p) ^ 2 := by ring
    _ ≤ κ ^ 2 * u ^ 2 * p ^ 2 + κ ^ 4 * (q * p) ^ 2 :=
      add_le_add_left hn _
    _ = κ ^ 2 * p ^ 2 * (u ^ 2 + κ ^ 2 * q ^ 2) := by ring

private lemma gridDiff (L : ℕ) (κ p q : ℝ) (hL : 1 ≤ L)
    (hq : 0 ≤ q) (hqp : q ≤ p) :
    gridMean L (fun u => |gate κ p u - gate κ q u|) =
      gridMean L (gate κ p) - gridMean L (gate κ q) := by
  unfold gridMean
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact abs_of_nonneg (sub_nonneg.mpr (gateMono κ _ p q (nodePositive L k hL hk) hq hqp))

private lemma gridDeriv (L : ℕ) (hL : 1 ≤ L) (κ x : ℝ) :
    HasDerivAt (fun v => gridMean L (gate κ v))
      (gridMean L (fun u => gateSlopeAux κ u x)) x := by
  unfold gridMean
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k hk
  exact gateDeriv κ _ x (denomNode κ _ x (nodePositive L k hL hk)).ne'

private lemma gridSlopeContinuous (L : ℕ) (hL : 1 ≤ L) (κ : ℝ) :
    Continuous (fun x => gridMean L (fun u => gateSlopeAux κ u x)) := by
  unfold gridMean
  apply continuous_const.mul
  apply continuous_finsetSum
  intro k hk
  unfold gateSlopeAux
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact pow_ne_zero _ (denomNode κ _ x (nodePositive L k hL hk)).ne'

private lemma gridSlopeBound (L : ℕ) (hL : 1 ≤ L) (κ : ℝ) (hκ : 0 < κ) (x : ℝ) (hx : 0 ≤ x) :
    gridMean L (fun u => gateSlopeAux κ u x) ≤ 2 * Real.pi * κ := by
  have h0 := gridMono L _ _ (fun u => slopeBound κ u x hx)
  have h1 := (DPVerify.integral_bound κ hκ L hL).1 x hx
  have he : gridMean L (fun u => major κ u x) =
      2 * gridMean L (fun u => x / (u ^ 2 / κ ^ 2 + x ^ 2)) := by
    simp only [majorFactor κ hκ, gridConstMul]
  rw [he] at h0
  linarith [mul_le_mul_of_nonneg_left (h1.1.trans h1.2) (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma gridPath (L : ℕ) (hL : 1 ≤ L) (κ p q : ℝ)
    (hq : 0 ≤ q) (hqp : q ≤ p) :
    gridMean L (fun u => |gate κ p u - gate κ q u|) =
      ∫ x in q..p, gridMean L (fun u => gateSlopeAux κ u x) := by
  rw [gridDiff L κ p q hL hq hqp]
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => gridDeriv L hL κ x) ((gridSlopeContinuous L hL κ).intervalIntegrable _ _)

private lemma gridLipschitz (L : ℕ) (hL : 1 ≤ L) (κ : ℝ) (hκ : 0 < κ) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    gridMean L (fun u => |gate κ p u - gate κ q u|) ≤ 2 * Real.pi * κ * |p - q| := by
  have step (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      gridMean L (fun u => |gate κ b u - gate κ a u|) ≤ 2 * Real.pi * κ * (b - a) := by
    rw [gridPath L hL κ b a ha hab]
    calc
      _ ≤ ∫ x in a..b, 2 * Real.pi * κ :=
        intervalIntegral.integral_mono_on hab
          ((gridSlopeContinuous L hL κ).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          (fun x hx => gridSlopeBound L hL κ hκ x (ha.trans hx.1))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rcases le_total q p with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using step q p hq h
  · rw [abs_sub_comm p q, abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [abs_sub_comm (gate κ p _) (gate κ q _)] using step p q hp h

theorem solution (κ : ℝ) (hκ : 0 < κ) (L : ℕ) (hL : 1 ≤ L) :
    (∀ p : ℝ, 0 ≤ p →
      gridMean L (gate κ p) ≤ ∫ u in (0 : ℝ)..1, gate κ p u ∧
      ∫ u in (0 : ℝ)..1, gate κ p u = κ * p * Real.arctan (1 / (κ * p)) ∧
      κ * p * Real.arctan (1 / (κ * p)) ≤ κ * p * Real.pi) ∧
    (∀ p q : ℝ, 0 ≤ q → q ≤ p →
      gridMean L (fun u => |gate κ p u - gate κ q u|) =
        ∫ x in q..p, gridMean L (fun u => 2 * κ ^ 2 * x * u ^ 2 / (u ^ 2 + κ ^ 2 * x ^ 2) ^ 2)) ∧
    (∀ x u : ℝ, (u ≠ 0 ∨ x ≠ 0) →
      HasDerivAt (fun y => gate κ y u)
        (2 * κ ^ 2 * x * u ^ 2 / (u ^ 2 + κ ^ 2 * x ^ 2) ^ 2) x) ∧
    (∀ x u : ℝ, 0 ≤ x →
      2 * κ ^ 2 * x * u ^ 2 / (u ^ 2 + κ ^ 2 * x ^ 2) ^ 2 ≤
        2 * κ ^ 2 * x / (u ^ 2 + κ ^ 2 * x ^ 2)) ∧
    (∀ x : ℝ, 0 < x →
      ∫ u in (0 : ℝ)..1, 2 * κ ^ 2 * x / (u ^ 2 + κ ^ 2 * x ^ 2) =
        2 * κ * Real.arctan (1 / (κ * x)) ∧
      2 * κ * Real.arctan (1 / (κ * x)) ≤ 2 * Real.pi * κ) ∧
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      gridMean L (fun u => |gate κ p u - gate κ q u|) ≤ 2 * Real.pi * κ * |p - q|) := by
  have H := DPVerify.integral_bound κ hκ L hL
  refine ⟨?_, ?_, ?_, ?_, ?_, gridLipschitz L hL κ hκ⟩
  · intro p hp
    rcases hp.eq_or_lt with he | hp
    · subst p
      simp [gate, gridMean]
    have K := H.1 p hp.le
    have I := H.2 p hp
    have hg : gate κ p = fun u => p * (p / (u ^ 2 / κ ^ 2 + p ^ 2)) := by
      funext u
      exact gateFactor κ hκ u p
    rw [hg, gridConstMul, intervalIntegral.integral_const_mul]
    refine ⟨mul_le_mul_of_nonneg_left K.1 hp.le, ?_, ?_⟩
    · rw [I.1]
      ring
    · calc
        κ * p * Real.arctan (1 / (κ * p)) =
            p * (κ * Real.arctan (1 / (κ * p))) := by ring
        _ ≤ p * (κ * Real.pi) := mul_le_mul_of_nonneg_left I.2 hp.le
        _ = κ * p * Real.pi := by ring
  · exact fun p q hq hqp => gridPath L hL κ p q hq hqp
  · intro x u hu
    apply gateDeriv
    rcases hu with hu | hx
    · positivity
    · positivity
  · exact fun x u hx => slopeBound κ u x hx
  · intro x hx
    have I := H.2 x hx
    change (∫ u in (0 : ℝ)..1, major κ u x) = _ ∧ _
    simp only [majorFactor κ hκ, intervalIntegral.integral_const_mul, I.1]
    constructor
    · ring
    · calc
        2 * κ * Real.arctan (1 / (κ * x)) =
           2 * (κ * Real.arctan (1 / (κ * x))) := by ring
        _ ≤ 2 * (κ * Real.pi) := mul_le_mul_of_nonneg_left I.2 (by norm_num)
        _ = 2 * Real.pi * κ := by ring

#print axioms solution
