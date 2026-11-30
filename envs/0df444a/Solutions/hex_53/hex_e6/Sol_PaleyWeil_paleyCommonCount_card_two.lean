-- Prove2me | solution 1 for PaleyWeil.paleyCommonCount_card_two
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:05:16.514207+00:00
-- url     : https://prove2.me/submissions/f8afcf37-9f12-4aca-99f6-74f757728319

import Theorems.hex_4d.hex_f0.Thm_PaleyWeil_sum_paleyPlusProduct
import Mathlib
import Definitions.hex_f3.hex_e1.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659LowMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Finset
end Finset
namespace PaleyWeil
end PaleyWeil


open Finset
open PaleyWeil


lemma sum_chi_shift (a : PaleyWeil.PaleyField) :
    ∑ x : PaleyWeil.PaleyField, quadraticChar PaleyWeil.PaleyField (x - a) = 0 := by
  have hc : ringChar PaleyWeil.PaleyField ≠ 2 := by
    rw [show ringChar PaleyWeil.PaleyField = 2659 from ZMod.ringChar_zmod_n 2659]; norm_num
  rw [← quadraticChar_sum_zero hc]
  exact Equiv.sum_comp (Equiv.subRight a) (fun y => quadraticChar PaleyWeil.PaleyField y)

lemma sum_chi_pair (a b : PaleyWeil.PaleyField) (hab : a ≠ b) :
    ∑ x : PaleyWeil.PaleyField, quadraticChar PaleyWeil.PaleyField (x - a) *
      quadraticChar PaleyWeil.PaleyField (x - b) = -1 := by
  set χ := quadraticChar PaleyWeil.PaleyField with hχ
  have hc : ringChar PaleyWeil.PaleyField ≠ 2 := by
    rw [show ringChar PaleyWeil.PaleyField = 2659 from ZMod.ringChar_zmod_n 2659]; norm_num
  set d : PaleyWeil.PaleyField := a - b with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hab
  have h1 : ∑ x, χ (x - a) * χ (x - b) = ∑ y, χ y * χ (y + d) := by
    rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => χ (x - a) * χ (x - b))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [hd, add_sub_assoc]
  have h2 : ∀ y : PaleyWeil.PaleyField, χ y * χ (y + d) = if y = 0 then 0 else χ (1 + d * y⁻¹) := by
    intro y
    split_ifs with h
    · rw [h, MulChar.map_zero, zero_mul]
    · have : y + d = y * (1 + d * y⁻¹) := by field_simp
      rw [this, map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one h, one_mul]
  have h3 : ∑ y : PaleyWeil.PaleyField, χ (1 + d * y⁻¹) = 0 := by
    let e : PaleyWeil.PaleyField ≃ PaleyWeil.PaleyField :=
      (Equiv.inv _).trans ((Equiv.mulLeft₀ d hd0).trans (Equiv.addLeft 1))
    have := Equiv.sum_comp e (fun z => χ z)
    simp only [e, Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_addLeft, Equiv.mulLeft₀_apply] at this
    rw [this]; exact quadraticChar_sum_zero hc
  rw [h1, Finset.sum_congr rfl (fun y _ => h2 y)]
  have h4 : ∑ y : PaleyWeil.PaleyField, (if y = 0 then (0:ℤ) else χ (1 + d * y⁻¹))
      = ∑ y : PaleyWeil.PaleyField, (χ (1 + d * y⁻¹) - if y = 0 then 1 else 0) := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with h <;> simp [h]
  rw [h4, Finset.sum_sub_distrib, h3]
  simp

lemma chi_neg (a b : PaleyWeil.PaleyField) :
    quadraticChar PaleyWeil.PaleyField (b - a) = - quadraticChar PaleyWeil.PaleyField (a - b) := by
  have hm : quadraticChar PaleyWeil.PaleyField (-1) = -1 := by
    have hc : ringChar PaleyWeil.PaleyField ≠ 2 := by
      rw [show ringChar PaleyWeil.PaleyField = 2659 from ZMod.ringChar_zmod_n 2659]; norm_num
    rw [quadraticChar_neg_one hc, show Fintype.card PaleyWeil.PaleyField = 2659 from ZMod.card 2659]
    decide
  rw [show b - a = (-1) * (a - b) by ring, map_mul, hm, neg_one_mul]

theorem _root_.solution (H : Finset PaleyField) (hH : H.card = 2) :
    paleyCommonCount H = 664  := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hH
  have h := PaleyWeil.sum_paleyPlusProduct {a, b}
  rw [Finset.card_pair hab] at h
  have hL : ∑ x : PaleyWeil.PaleyField, PaleyWeil.paleyPlusProduct {a, b} x = 2658 := by
    have e : ∀ x, PaleyWeil.paleyPlusProduct {a, b} x = 1 + quadraticChar PaleyWeil.PaleyField (x - a)
        + quadraticChar PaleyWeil.PaleyField (x - b)
        + quadraticChar PaleyWeil.PaleyField (x - a) * quadraticChar PaleyWeil.PaleyField (x - b) := by
      intro x
      unfold PaleyWeil.paleyPlusProduct PaleyWeil.paleySign
      rw [Finset.prod_pair hab]; ring
    simp only [e, Finset.sum_add_distrib, sum_chi_shift, sum_chi_pair a b hab, Finset.sum_const,
      Finset.card_univ, show Fintype.card PaleyWeil.PaleyField = 2659 from ZMod.card 2659]
    norm_num
  have hI : PaleyWeil.paleyInternalCorrection {a, b} = 2 := by
    unfold PaleyWeil.paleyInternalCorrection PaleyWeil.paleyPlusProduct PaleyWeil.paleySign
    rw [Finset.sum_pair hab, Finset.prod_pair hab, Finset.prod_pair hab]
    simp only [sub_self, quadraticChar_zero, add_zero, one_mul, mul_one]
    rw [chi_neg a b]; ring
  rw [hL, hI] at h
  omega


