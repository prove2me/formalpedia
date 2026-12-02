-- Prove2me | solution 1 for UnitaryProducts.norm_le_add_of_abs_re_inner_deriv_le_off_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:14.857131+00:00
-- url     : https://prove2.me/submissions/0f0213bd-9d7c-4a6e-9131-68f9aa6c5938

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_aa.hex_a9.Thm_UnitaryProducts_norm_sub_le_mul_sub_off_countable

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {y y' : ℝ → E} {a b C : ℝ} (S : Set ℝ) (hS : S.Countable) (hab : a ≤
      b) (hC : 0 ≤ C)
    (hyc : ContinuousOn y (Icc a b))
    (hy : ∀ t ∈ Ioo a b, t ∉ S → HasDerivWithinAt y (y' t) (Icc a b) t)
    (hre : ∀ t ∈ Ioo a b, t ∉ S → |(inner ℂ (y t) (y' t) : ℂ).re| ≤ C * ‖y t‖) :
    ‖y b‖ ≤ ‖y a‖ + C * (b - a) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Step 1: g = √(‖y‖² + ε²) is differentiable even where y = 0, with
  -- g' = Re⟨y, y'⟩ / g, of absolute value at most C.
  set Q : ℝ → ℝ := fun t ↦ ‖y t‖ ^ 2 + ε ^ 2 with hQ
  have hQpos : ∀ t, 0 < Q t := fun t ↦ by positivity
  have hnormle : ∀ t, ‖y t‖ ≤ Real.sqrt (Q t) := fun t ↦
    Real.le_sqrt_of_sq_le (by simp only [hQ]; linarith [sq_nonneg ε])
  set g : ℝ → ℝ := fun t ↦ Real.sqrt (Q t) with hg
  have hgd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivWithinAt g
      (1 / (2 * Real.sqrt (Q t)) * (2 * (inner ℂ (y t) (y' t) : ℂ).re)) (Icc a b) t := by
    intro t ht hn
    have hq : HasDerivWithinAt (fun s ↦ (inner ℂ (y s) (y s) : ℂ))
        ((inner ℂ (y t) (y' t) : ℂ) + (inner ℂ (y' t) (y t) : ℂ)) (Icc a b) t :=
      (hy t ht hn).inner ℂ (hy t ht hn)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hq
    have hc : (inner ℂ (y' t) (y t) : ℂ) = (starRingEnd ℂ) (inner ℂ (y t) (y' t) : ℂ) :=
      (inner_conj_symm _ _).symm
    have hval : (Complex.reCLM ((inner ℂ (y t) (y' t) : ℂ) + (inner ℂ (y' t) (y t) : ℂ)))
        = 2 * (inner ℂ (y t) (y' t) : ℂ).re := by
      rw [Complex.reCLM_apply, hc, Complex.add_re, Complex.conj_re]
      ring
    have hself : ∀ s : ℝ, (Complex.reCLM ∘ fun s ↦ (inner ℂ (y s) (y s) : ℂ)) s = ‖y s‖ ^ 2 :=
      fun s ↦ by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (y s)
    have h3 : HasDerivWithinAt (fun s ↦ ‖y s‖ ^ 2) (2 * (inner ℂ (y t) (y' t) : ℂ).re)
        (Icc a b) t :=
      (h2.congr_deriv hval).congr (fun s _ ↦ (hself s).symm) (hself t).symm
    have h4 : HasDerivWithinAt Q (2 * (inner ℂ (y t) (y' t) : ℂ).re) (Icc a b) t :=
      h3.add_const _
    exact (Real.hasDerivAt_sqrt (ne_of_gt (hQpos t))).comp_hasDerivWithinAt t h4
  have hbound : ∀ t ∈ Ioo a b, t ∉ S →
      ‖1 / (2 * Real.sqrt (Q t)) * (2 * (inner ℂ (y t) (y' t) : ℂ).re)‖ ≤ C := by
    intro t ht hn
    have hs : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr (hQpos t)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * Real.sqrt (Q t))),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc 1 / (2 * Real.sqrt (Q t)) * (2 * |(inner ℂ (y t) (y' t) : ℂ).re|)
        ≤ 1 / (2 * Real.sqrt (Q t)) * (2 * (C * ‖y t‖)) := by gcongr; exact hre t ht hn
      _ = C * (‖y t‖ / Real.sqrt (Q t)) := by field_simp
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left ((div_le_one hs).mpr (hnormle t)) hC
      _ = C := mul_one C
  -- Step 2: the mean-value inequality off S gives g(b) ≤ g(a) + C(b - a), and
  -- ‖y b‖ ≤ g(b), g(a) ≤ ‖y a‖ + ε; then let ε → 0.
  have hgc : ContinuousOn g (Icc a b) :=
    (hyc.norm.pow 2 |>.add continuousOn_const).sqrt
  have hmvt := (le_abs_self (g b - g a)).trans (norm_sub_le_mul_sub_off_countable S hS hab hgc
    (fun t ht hn ↦ (hgd t ht hn).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hbound)
  have hga : g a ≤ ‖y a‖ + ε := by
    have h1 : Q a ≤ (‖y a‖ + ε) ^ 2 := by
      simp only [hQ]; linarith [(by positivity : (0:ℝ) ≤ 2 * ‖y a‖ * ε)]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  linarith [hnormle b]
end UnitaryProducts
