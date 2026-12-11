-- Prove2me | solution 1 for SqueezeSense.theorem_20
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T20:18:34.913936+00:00
-- url     : https://prove2.me/submissions/4a42d897-53f0-460f-92a1-4e19577d1d52
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols
import Theorems.hex_ca.hex_79.Thm_SqueezeSense_theorem_49
import Theorems.hex_25.hex_95.Thm_SqueezeSense_theorem_58

open MeasureTheory ProbabilityTheory Filter Topology
open SqueezeSense

namespace Thm20

/-! ### Monotonicity of `IsGaussProtocol` in the sensing time -/

lemma valid_mono {α : Type} {z S S' : ℝ} (hSS' : S ≤ S') :
    ∀ (G : GTree α) (t : ℝ), G.Valid z S t → G.Valid z S' t
  | .stop a, _, _ => trivial
  | .coin next, t, h => fun y => valid_mono hSS' (next y) t (h y)
  | .exp e next, t, h =>
      ⟨h.1, le_trans h.2.1 hSS', fun y => valid_mono hSS' (next y) (t + e.dur) (h.2.2 y)⟩

lemma isGaussProtocol_mono {α : Type} {z S S' : ℝ} {sig : (ℕ → ℝ) → ℝ → ℝ} {G : GTree α}
    (h : IsGaussProtocol z S sig G) (hSS' : S ≤ S') : IsGaussProtocol z S' sig G :=
  ⟨valid_mono hSS' G 0 h.1, h.2.1, h.2.2⟩

/-! ### The scalar inequality `exp (2u) (1-u) ≥ 1` on `[0, 0.78]` -/

lemma exp_two_mul_mul_one_sub_ge_one (u : ℝ) (h0 : 0 ≤ u) (hu : u ≤ 0.78) :
    1 ≤ Real.exp (2*u) * (1 - u) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ => (1 - u) * Real.exp (2*u)) (Real.exp (2*x) * (1 - 2*x)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => (1:ℝ) - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1:ℝ)
    have hc : HasDerivAt (fun u : ℝ => (2:ℝ)*u) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2:ℝ)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (2*u)) (Real.exp (2*x) * 2) x :=
      (Real.hasDerivAt_exp (2*x)).comp x hc
    have hm : HasDerivAt ((fun u : ℝ => (1:ℝ) - u) * fun u : ℝ => Real.exp (2*u))
        (-1 * Real.exp (2*x) + (1 - x) * (Real.exp (2*x) * 2)) x := h1.mul h2
    have hfun : ((fun u : ℝ => (1:ℝ) - u) * fun u : ℝ => Real.exp (2*u))
        = fun u : ℝ => (1 - u) * Real.exp (2*u) := rfl
    rw [hfun] at hm
    rw [show -1 * Real.exp (2*x) + (1 - x) * (Real.exp (2*x) * 2) = Real.exp (2*x) * (1 - 2*x) by ring] at hm
    exact hm
  have hdiff : Differentiable ℝ fun u : ℝ => (1 - u) * Real.exp (2*u) := by
    intro x
    exact (hderiv x).differentiableAt
  have hcont : Continuous fun u : ℝ => (1 - u) * Real.exp (2*u) := hdiff.continuous
  have hmono : MonotoneOn (fun u : ℝ => (1 - u) * Real.exp (2*u)) (Set.Icc 0 (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn hdiff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    have := (hderiv x).deriv
    rw [this]
    have h2x : 0 ≤ 1 - 2*x := by linarith [hx.2]
    positivity
  have hanti : AntitoneOn (fun u : ℝ => (1 - u) * Real.exp (2*u)) (Set.Icc (1/2) 0.78) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn hdiff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    have := (hderiv x).deriv
    rw [this]
    have h2x : 1 - 2*x ≤ 0 := by linarith [hx.1]
    have := Real.exp_pos (2*x)
    nlinarith
  have h178 : (1:ℝ) ≤ (1 - 0.78) * Real.exp (2*0.78) := by
    have hexp156 : (50/11 : ℝ) ≤ Real.exp 1.56 := by
      have hsplit : Real.exp (1.56:ℝ) = Real.exp 1.5 * Real.exp 0.06 := by
        rw [← Real.exp_add]; norm_num
      have he : (2.7182:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsqrt : (1.64:ℝ) ≤ Real.sqrt (Real.exp 1) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt (Real.exp_pos 1))]
        nlinarith
      have h15 : Real.exp (1.5:ℝ) = Real.exp 1 * Real.sqrt (Real.exp 1) := by
        rw [show (1.5:ℝ) = 1 + 1/2 by norm_num, Real.exp_add, Real.exp_half]
      have h006 : (1.06:ℝ) ≤ Real.exp 0.06 := by
        have := Real.add_one_le_exp (0.06:ℝ); linarith
      rw [hsplit, h15]
      have h16 : (2.7182 * 1.64 : ℝ) ≤ Real.exp 1 * Real.sqrt (Real.exp 1) :=
        mul_le_mul he hsqrt (by norm_num) (by linarith)
      have h17 : (2.7182 * 1.64 * 1.06 : ℝ) ≤ Real.exp 1 * Real.sqrt (Real.exp 1) * Real.exp 0.06 :=
        mul_le_mul h16 h006 (by norm_num) (by positivity)
      norm_num at h17 ⊢
      linarith
    have h2 : (2*0.78:ℝ) = 1.56 := by norm_num
    rw [h2]
    nlinarith
  rcases le_or_gt u (1/2) with h | h
  · have := hmono (a := (0:ℝ)) (b := u) ⟨le_refl 0, by norm_num⟩ ⟨h0, h⟩ (by linarith)
    simpa [mul_comm] using this
  · have h1 := hanti (a := u) (b := (0.78:ℝ)) ⟨le_of_lt h, hu⟩ ⟨by norm_num, le_refl 0.78⟩ (by linarith)
    linarith

end Thm20

namespace Thm20

/-- `exp (-(1/4)) ≤ 0.78`. -/
lemma exp_neg_quarter_le : Real.exp (-(1/4:ℝ)) ≤ 0.78 := by
  have h14 : (50/39:ℝ) ≤ Real.exp (1/4) := by
    have h4 : Real.exp (1/4:ℝ)^4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he : (2.7182:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    by_contra hlt
    push_neg at hlt
    have hp : Real.exp (1/4:ℝ)^4 < (50/39:ℝ)^4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    rw [h4] at hp
    norm_num at hp
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  rw [div_le_iff₀ (Real.exp_pos (1/4 : ℝ))]
  nlinarith [h14]

/-- The key scalar inequality: `exp (-(4 T u)) ≤ (1-u)^(2T)` when `u ≤ e^{-1/4}`. -/
lemma exp_neg_le_pow (u : ℝ) (T : ℕ) (h0 : 0 ≤ u) (hu : u ≤ Real.exp (-(1/4:ℝ))) :
    Real.exp (-(4 * (T:ℝ) * u)) ≤ (1 - u) ^ (2 * T) := by
  have h78 : u ≤ 0.78 := le_trans hu exp_neg_quarter_le
  have hkey : 1 ≤ Real.exp (2*u) * (1 - u) := exp_two_mul_mul_one_sub_ge_one u h0 h78
  have hpos : (0:ℝ) < Real.exp (2*u) := Real.exp_pos _
  have hkey2 : Real.exp (-(2*u)) ≤ 1 - u := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
    linarith [hkey]
  calc Real.exp (-(4 * (T:ℝ) * u)) = (Real.exp (-(2*u)))^(2*T) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ (1 - u)^(2*T) := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hkey2 (2*T)

end Thm20

namespace Thm20

/-- **Theorem 20** by reduction: G2 from `theorem_49`, G3 from `theorem_58`. -/
theorem thm20 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T)
    (p q : PMF (Fin T → Bool)) (hne : p ≠ q) (hpq : MatchingMarginals (T - c) p q)
    (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    (∀ (S : ℝ) (G : GTree Bool), IsGaussProtocol z S (pulsedSig φ) G →
      Solves19 T (pulsedSig φ) p q G → (T : ℝ) * (2 / 3 * Real.exp (Real.exp (-25 * z ^ 2) / 30 * ((T : ℝ) - (c - 1))) /
        (l1Dist p q * ∑ r ∈ Finset.range c, (T.choose r : ℝ)) - 1) ≤ S) ∧
    ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol z S (pulsedSig φ) G ∧
      Solves19 T (pulsedSig φ) p q G ∧
      S ≤ 12 * T * Real.exp (4 * T * Real.exp (-z ^ 2 / 4)) / l1Dist p q ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro S G hG hSol
    have h49 := SqueezeSense.theorem_49 T hT z hz c hc p q hpq hne φ hφ S G hG hSol
    have key : 2 / 3 * Real.exp (Real.exp (-25 * z ^ 2) / 30 * ((T : ℝ) - (c - 1))) /
        (l1Dist p q * ∑ r ∈ Finset.range c, (T.choose r : ℝ))
        = 2 / (3 * l1Dist p q) * (∑ r ∈ Finset.range c, (T.choose r : ℝ))⁻¹ *
          Real.exp (Real.exp (-25 * z ^ 2) * ((T : ℝ) - c + 1) / 30) := by
      by_cases hl : l1Dist p q = 0
      · simp [hl]
      · by_cases hSsum : (∑ r ∈ Finset.range c, (T.choose r : ℝ)) = 0
        · simp [hSsum]
        · field_simp
          ring
    rw [key]
    exact h49
  · obtain ⟨hG, hSol, hS⟩ := (SqueezeSense.theorem_58).1 T hT z hz p q hne φ hφ
    set u : ℝ := Real.exp (-z ^ 2 / 4) with hu
    have hu0 : 0 ≤ u := le_of_lt (Real.exp_pos _)
    have hu1 : u ≤ Real.exp (-(1/4:ℝ)) := by
      rw [hu, Real.exp_le_exp]
      have hz2 : (1:ℝ) ≤ z^2 := by nlinarith
      nlinarith
    refine ⟨12 * T * Real.exp (4 * T * u) / l1Dist p q ^ 2, SqueezeSense.tableV z p q, ?_, hSol, le_refl _⟩
    refine isGaussProtocol_mono hG ?_
    have hexp := exp_neg_le_pow u T hu0 hu1
    by_cases hl : l1Dist p q = 0
    · simp [hl] at hS ⊢
      simpa using hS
    · have hl2 : (0:ℝ) < l1Dist p q ^ 2 := by positivity
      have h1u : (0:ℝ) < 1 - u := by
        have := exp_neg_quarter_le
        linarith
      have hp1 : (0:ℝ) < (1 - u) ^ (2 * T) := by positivity
      have hexp' : Real.exp (-(4 * (T:ℝ) * u)) = 1 / Real.exp (4 * (T:ℝ) * u) := by
        rw [Real.exp_neg, inv_eq_one_div]
      have hle : (1:ℝ) / Real.exp (4 * (T:ℝ) * u) ≤ (1 - u) ^ (2 * T) := by
        rw [← hexp']; exact hexp
      have hb : l1Dist p q ^ 2 / Real.exp (4 * (T:ℝ) * u) ≤ (1 - u) ^ (2 * T) * l1Dist p q ^ 2 := by
        calc l1Dist p q ^ 2 / Real.exp (4 * (T:ℝ) * u)
            = (1 / Real.exp (4 * (T:ℝ) * u)) * l1Dist p q ^ 2 := by ring
          _ ≤ (1 - u) ^ (2 * T) * l1Dist p q ^ 2 :=
              mul_le_mul_of_nonneg_right hle (by positivity)
      have hstep : 12 * (T:ℝ) / ((1 - u) ^ (2 * T) * l1Dist p q ^ 2)
          ≤ 12 * (T:ℝ) / (l1Dist p q ^ 2 / Real.exp (4 * (T:ℝ) * u)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hb
      have heq : 12 * (T:ℝ) / (l1Dist p q ^ 2 / Real.exp (4 * (T:ℝ) * u))
          = 12 * T * Real.exp (4 * T * u) / l1Dist p q ^ 2 := by
        field_simp
      calc ((SqueezeSense.nTableV z p q * T : ℕ) : ℝ)
          ≤ 12 * (T:ℝ) / ((1 - u) ^ (2 * T) * l1Dist p q ^ 2) := hS
        _ ≤ 12 * (T:ℝ) / (l1Dist p q ^ 2 / Real.exp (4 * (T:ℝ) * u)) := hstep
        _ = 12 * T * Real.exp (4 * T * u) / l1Dist p q ^ 2 := heq


end Thm20

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (c : ℕ) (hc : 1 ≤ c ∧ c ≤ T)
    (p q : PMF (Fin T → Bool)) (hne : p ≠ q) (hpq : MatchingMarginals (T - c) p q)
    (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    (∀ (S : ℝ) (G : GTree Bool), IsGaussProtocol z S (pulsedSig φ) G →
      Solves19 T (pulsedSig φ) p q G → (T : ℝ) * (2 / 3 * Real.exp (Real.exp (-25 * z ^ 2) / 30 * ((T : ℝ) - (c - 1))) /
        (l1Dist p q * ∑ r ∈ Finset.range c, (T.choose r : ℝ)) - 1) ≤ S) ∧
    ∃ (S : ℝ) (G : GTree Bool), IsGaussProtocol z S (pulsedSig φ) G ∧
      Solves19 T (pulsedSig φ) p q G ∧
      S ≤ 12 * T * Real.exp (4 * T * Real.exp (-z ^ 2 / 4)) / l1Dist p q ^ 2 := by
  exact Thm20.thm20 T hT z hz c hc p q hne hpq φ hφ
