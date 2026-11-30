-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:54.139125+00:00
-- url     : https://prove2.me/submissions/b2dd0790-33d7-4cde-85b1-75687d31394d

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_UmatUpper
import Theorems.hex_6b.hex_35.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_gauss_re
import Theorems.hex_eb.hex_10.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_gauss_im
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
private theorem coe_uel_eq_umat (x : Fin N → Fin N → ℕ × ℕ) :
    ((uel x : SpecialLinearGroup (Fin N) GaussianInt) : Matrix (Fin N) (Fin N) GaussianInt) = umat x :=
  rfl
end PositivityTheory.KB.MomentRationality.Cz.Pk
end
end

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (s0 : Fin N → ℝ) : ∃ F : Finset (SpecialLinearGroup (Fin N) GaussianInt),
    (∀ c ∈ F, ((c : Matrix (Fin N) (Fin N) GaussianInt).map GaussianInt.toComplex).BlockTriangular id ∧
      ∀ i j, i ≤ j → ‖(((c : Matrix (Fin N) (Fin N) GaussianInt) i j : GaussianInt) : ℂ)‖ ≤
        2 * Real.exp (s0 i - s0 j)) ∧
    ENNReal.ofReal (Real.exp (2 * Phi s0)) ≤ F.card := by
  classical
  set K : Fin N → Fin N → ℕ := fun i j => ⌈Real.exp (s0 i - s0 j)⌉₊ with hK
  set S : Finset (Fin N → Fin N → ℕ × ℕ) := Fintype.piFinset fun i => Fintype.piFinset fun j =>
    if i < j then Finset.range (K i j) ×ˢ Finset.range (K i j) else {((0 : ℕ), (0 : ℕ))} with hS
  have hmem : ∀ x ∈ S, ∀ i j, x i j ∈
      (if i < j then Finset.range (K i j) ×ˢ Finset.range (K i j) else {((0 : ℕ), (0 : ℕ))}) := by
    intro x hx i j
    exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hx i) j
  have hsmall : ∀ i j (n : ℕ), n < K i j → (n : ℝ) ≤ Real.exp (s0 i - s0 j) := by
    intro i j n hn
    have h1 : (n : ℝ) + 1 ≤ (K i j : ℝ) := by exact_mod_cast hn
    have h2 : (K i j : ℝ) < Real.exp (s0 i - s0 j) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith
  refine ⟨S.image uel, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    rw [coe_uel_eq_umat]
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp [Matrix.map_apply, umat_upper x hij]
    · intro i j hij
      rcases hij.lt_or_eq with h | rfl
      · have hx' := hmem x hx i j
        rw [if_pos h, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx'
        have e : umat x i j = ⟨((x i j).1 : ℤ), ((x i j).2 : ℤ)⟩ := by simp [umat, h.ne, h]
        rw [e]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [gauss_re, gauss_im]
        have a1 := hsmall i j _ hx'.1
        have a2 := hsmall i j _ hx'.2
        show |((((x i j).1 : ℤ)) : ℝ)| + |(((x i j).2 : ℤ) : ℝ)| ≤ _
        rw [Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _)]
        linarith
      · norm_num [umat]
  · rw [Finset.card_image_of_injOn]
    · rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      rw [hS]
      simp only [Fintype.card_piFinset, apply_ite Finset.card, Finset.card_product, Finset.card_range,
        Finset.card_singleton]
      push_cast
      unfold Phi
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
      intro i _
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le)
      intro j _
      split_ifs with h
      · rw [show 2 * (s0 i - s0 j) = (s0 i - s0 j) + (s0 i - s0 j) by ring, Real.exp_add]
        have hc := Nat.le_ceil (Real.exp (s0 i - s0 j))
        exact mul_le_mul hc hc (Real.exp_pos _).le (Nat.cast_nonneg _)
      · simp
    · intro x hx y hy hxy
      funext i j
      have hx' := hmem x hx i j
      have hy' := hmem y hy i j
      by_cases h : i < j
      · have e := congrArg
          (fun g : SpecialLinearGroup (Fin N) GaussianInt => (g : Matrix (Fin N) (Fin N) GaussianInt) i j) hxy
        simp only [coe_uel_eq_umat, umat, h.ne, h, if_false, if_true] at e
        have e1 := congrArg Zsqrtd.re e
        have e2 := congrArg Zsqrtd.im e
        simp only [Nat.cast_inj] at e1 e2
        exact Prod.ext e1 e2
      · rw [if_neg h, Finset.mem_singleton] at hx' hy'
        rw [hx', hy']
end PositivityTheory.KB.MomentRationality.Cz.Pk
