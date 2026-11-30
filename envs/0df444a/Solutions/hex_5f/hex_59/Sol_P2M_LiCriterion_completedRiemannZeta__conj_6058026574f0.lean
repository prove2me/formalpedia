-- Prove2me | solution 1 for P2M_LiCriterion_completedRiemannZeta__conj_6058026574f0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:58:44.600124+00:00
-- url     : https://prove2.me/submissions/d5ac94fc-c738-4ef4-94e7-6e3db54f559e

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
section
open Complex
open scoped ComplexConjugate
namespace LiCriterion
section CompletedZetaConj
open MeasureTheory
private lemma mellin_conj_real (f : ℝ → ℂ) (hf : ∀ t, conj (f t) = f t) (s : ℂ) :
    conj (mellin f s) = mellin f (conj s) := by
  change
    conj (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) * f t) =
      ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (conj s - 1) * f t
  have hconj :
      conj (∫ (t : ℝ) in Set.Ioi 0, (t : ℂ) ^ (s - 1) * f t) =
        ∫ (t : ℝ) in Set.Ioi 0, conj ((t : ℂ) ^ (s - 1) * f t) := by
    simpa using
      (integral_conj
        (μ := (volume.restrict (Set.Ioi (0 : ℝ))))
        (f := fun t : ℝ => (t : ℂ) ^ (s - 1) * f t)).symm
  have harg : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) → (t : ℂ).arg ≠ Real.pi := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have harg0 : (t : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg ht0
    simpa [harg0] using (Real.pi_ne_zero.symm)
  calc
    conj (∫ (t : ℝ) in Set.Ioi 0, (t : ℂ) ^ (s - 1) * f t)
        = ∫ (t : ℝ) in Set.Ioi 0, conj ((t : ℂ) ^ (s - 1) * f t) := hconj
    _ = ∫ (t : ℝ) in Set.Ioi 0, (t : ℂ) ^ (conj s - 1) * f t := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      have ht' : (t : ℂ).arg ≠ Real.pi := harg t ht
      have hcpow : conj ((t : ℂ) ^ (s - 1)) = (t : ℂ) ^ (conj s - 1) := by
        have h := Complex.cpow_conj (x := (t : ℂ)) (n := s - 1) ht'
        have htconj : conj (t : ℂ) = (t : ℂ) := by simp
        have h' : (t : ℂ) ^ (conj (s - 1)) = conj ((t : ℂ) ^ (s - 1)) := by
          simpa [htconj] using h
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h'.symm
      calc
        conj ((t : ℂ) ^ (s - 1) * f t)
            = conj ((t : ℂ) ^ (s - 1)) * conj (f t) := by simp [map_mul]
        _ = (t : ℂ) ^ (conj s - 1) * f t := by simp [hf t, hcpow]
private lemma conj_indicator {s : Set ℝ} {f : ℝ → ℂ} (hf : ∀ x, conj (f x) = f x) (x : ℝ) :
    conj (s.indicator f x) = s.indicator f x := by
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem, hx, hf]
  · simp [Set.indicator_of_notMem, hx]
private lemma hurwitzEvenFEPair_f_modif_conj (a : UnitAddCircle) (x : ℝ) :
    conj ((HurwitzZeta.hurwitzEvenFEPair a).f_modif x)
      = (HurwitzZeta.hurwitzEvenFEPair a).f_modif x := by
  classical
  simp [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, conj_indicator]
private lemma conj_two : (starRingEnd ℂ) (2 : ℂ) = (2 : ℂ) := by
  simpa using (map_natCast (starRingEnd ℂ) 2)
private lemma conj_inv_two : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  calc
    (starRingEnd ℂ) ((2 : ℂ)⁻¹) = ((starRingEnd ℂ) (2 : ℂ))⁻¹ := by
      simp
    _ = (2 : ℂ)⁻¹ := by
      rw [conj_two]
private lemma completedHurwitzZetaEven₀_conj (a : UnitAddCircle) (s : ℂ) :
    HurwitzZeta.completedHurwitzZetaEven₀ a (conj s)
      = conj (HurwitzZeta.completedHurwitzZetaEven₀ a s) := by
  have hf : ∀ t : ℝ,
      conj ((HurwitzZeta.hurwitzEvenFEPair a).f_modif t)
        = (HurwitzZeta.hurwitzEvenFEPair a).f_modif t :=
    fun t => hurwitzEvenFEPair_f_modif_conj (a := a) t
  -- Unfold the `Λ₀` / Mellin definitions; then use `mellin_conj_real`.
  unfold HurwitzZeta.completedHurwitzZetaEven₀ WeakFEPair.Λ₀
  simp only [div_eq_mul_inv]
  have hsarg : conj (s * (2 : ℂ)⁻¹) = conj s * (2 : ℂ)⁻¹ := by
    have hinv : conj ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := conj_inv_two
    have hmul : conj (s * (2 : ℂ)⁻¹) = conj s * conj ((2 : ℂ)⁻¹) :=
      map_mul (starRingEnd ℂ) s ((2 : ℂ)⁻¹)
    simp [hinv]
  have hm :
      conj (mellin (HurwitzZeta.hurwitzEvenFEPair a).f_modif (s * (2 : ℂ)⁻¹)) =
        mellin (HurwitzZeta.hurwitzEvenFEPair a).f_modif (conj (s * (2 : ℂ)⁻¹)) :=
    mellin_conj_real (f := (HurwitzZeta.hurwitzEvenFEPair a).f_modif) hf (s * (2 : ℂ)⁻¹)
  rw [map_mul, conj_inv_two]
  simpa [hsarg] using congrArg (fun z => z * (2 : ℂ)⁻¹) hm.symm
end CompletedZetaConj
end LiCriterion
end

set_option autoImplicit false
open Complex
open scoped ComplexConjugate
open LiCriterion
open MeasureTheory
namespace LiCriterion
theorem _root_.solution (s : ℂ) :
    completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
  simpa [completedRiemannZeta₀] using
    (completedHurwitzZetaEven₀_conj (a := (0 : UnitAddCircle)) s)
end LiCriterion
