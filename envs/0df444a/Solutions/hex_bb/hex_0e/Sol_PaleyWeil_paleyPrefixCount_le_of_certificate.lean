-- Prove2me | solution 1 for PaleyWeil.paleyPrefixCount_le_of_certificate
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:14:12.084371+00:00
-- url     : https://prove2.me/submissions/846083ed-50f8-4d25-96d9-2af14c888a9c

import Theorems.hex_cd.hex_8f.Thm_PaleyWeil_sum_paleyElementaryMoment_interval
import Theorems.hex_52.hex_bd.Thm_PaleyWeil_paleyElementaryMoment_histogram
import Theorems.hex_53.hex_e6.Thm_PaleyWeil_paleyCommonCount_card_two
import Theorems.hex_4a.hex_80.Thm_PaleyWeil_paleyCommonCount_card_three
import Theorems.hex_65.hex_af.Thm_PaleyWeil_sum_paleyInternalIncidence
import Definitions.hex_7e.hex_00.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659Histogram
import Definitions.hex_12.hex_a6.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659MomentTotals
import Mathlib
import Definitions.hex_f3.hex_e1.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659LowMoments
import Definitions.hex_a6.hex_c4.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659PopulationMajorant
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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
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
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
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


set_option maxRecDepth 100000 in
theorem _root_.solution (h failures limit : ℕ)
    (denominator : ℤ) (coefficient : Fin (h + 4) → ℤ)
    (hh : h ≤ 33) (hden : 0 < denominator)
    (hpoint : ∀ inside : Fin 2, ∀ positives : Fin (h + 1),
      positives.val ≤ h - inside.val →
      denominator * (if inside.val = 0 ∧ h - failures ≤ positives.val then 1 else 0) ≤
        ∑ i : Fin (h + 4), coefficient i *
          paleyHistogramFeature h inside.val positives.val i.val)
    (hcheck : (∑ i : Fin (h + 4), signedIntegerEndpoint (coefficient i)
      (paleyMomentLower h i.val) (paleyMomentUpper h i.val)) <
        denominator * ((limit : ℤ) + 1))
    (H : Finset PaleyField) (hH : H.card = h) : paleyPrefixCount H failures ≤ limit  := by
  classical
  have hq : Fintype.card PaleyWeil.PaleyField = 2659 := ZMod.card 2659
  have hchar : ringChar PaleyWeil.PaleyField ≠ 2 := by
    rw [show ringChar PaleyWeil.PaleyField = 2659 from ZMod.ringChar_zmod_n 2659]; norm_num
  have hone : ∀ A : Finset PaleyWeil.PaleyField, A.card = 1 → PaleyWeil.paleyCommonCount A = 1329 := by
    intro A hA
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
    unfold PaleyWeil.paleyCommonCount
    simp only [Finset.mem_singleton, forall_eq]
    unfold PaleyWeil.paleySign
    have h0 : ∑ x : PaleyWeil.PaleyField, quadraticChar PaleyWeil.PaleyField (x - a) = 0 := by
      rw [← quadraticChar_sum_zero hchar]
      exact Equiv.sum_comp (Equiv.subRight a) (fun y => quadraticChar PaleyWeil.PaleyField y)
    have hpt : ∀ x : PaleyWeil.PaleyField, (2:ℤ) * (if quadraticChar PaleyWeil.PaleyField (x - a) = 1 then 1 else 0)
        = 1 + quadraticChar PaleyWeil.PaleyField (x - a) - (if x = a then 1 else 0) := by
      intro x
      by_cases hx : x = a
      · simp [hx]
      · rcases quadraticChar_dichotomy (sub_ne_zero.2 hx) with h | h <;> simp [h, hx]
    have := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hpt x)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, h0, Finset.sum_boole] at this
    simp only [Finset.sum_const, Finset.card_univ, hq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [show (2659 • (1:ℤ)) + 0 - 1 = 2658 by norm_num] at this
    exact_mod_cast (by omega : ((Finset.univ.filter (fun x : PaleyWeil.PaleyField => quadraticChar PaleyWeil.PaleyField (x - a) = 1)).card : ℤ) = 1329)
  have hcommon : ∀ j : ℕ, (∑ x : PaleyWeil.PaleyField, (Nat.choose (PaleyWeil.paleyPositiveCount H x) j : ℤ))
      = ∑ A ∈ H.powersetCard j, (PaleyWeil.paleyCommonCount A : ℤ) := by
    intro j
    have hx : ∀ x : PaleyWeil.PaleyField, (Nat.choose (PaleyWeil.paleyPositiveCount H x) j : ℤ)
        = ∑ A ∈ H.powersetCard j, (if (∀ a ∈ A, PaleyWeil.paleySign a x = 1) then (1:ℤ) else 0) := by
      intro x
      unfold PaleyWeil.paleyPositiveCount
      rw [← Finset.card_powersetCard, Finset.sum_boole]
      congr 2
      ext A
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun a ha => (h1 ha).1, h2⟩, fun a ha => (h1 ha).2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun a ha => ⟨h1 ha, h3 a ha⟩, h2⟩
    simp only [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.sum_boole]
    rfl
  have hbounds : ∀ i : Fin (h + 4),
      PaleyWeil.paleyMomentLower h i.val ≤ ∑ x : PaleyWeil.PaleyField, PaleyWeil.paleyMomentFeature H i.val x ∧
      ∑ x : PaleyWeil.PaleyField, PaleyWeil.paleyMomentFeature H i.val x ≤ PaleyWeil.paleyMomentUpper h i.val := by
    intro i
    have hi := i.isLt
    unfold PaleyWeil.paleyMomentFeature PaleyWeil.paleyMomentLower PaleyWeil.paleyMomentUpper
    by_cases h0 : i.val = 0
    · have : ∑ x : PaleyWeil.PaleyField, (if x ∈ H then (0:ℤ) else 1) = 2659 - (h:ℤ) := by
        have e : ∀ x : PaleyWeil.PaleyField, (if x ∈ H then (0:ℤ) else 1) = 1 - (if x ∈ H then 1 else 0) := by
          intro x; split_ifs <;> simp
        simp only [e, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, hq]
        simp [hH]
      simp only [h0, if_true]
      rw [this]; exact ⟨le_refl _, le_refl _⟩
    by_cases h1 : i.val = 1
    · have : ∑ x : PaleyWeil.PaleyField, (if x ∈ H then (1:ℤ) else 0) = (h:ℤ) := by
        simp [Finset.sum_boole, hH]
      simp only [h1, if_true, one_ne_zero, if_false]
      rw [this]; exact ⟨le_refl _, le_refl _⟩
    by_cases h2 : i.val = 2
    · have : ∑ x : PaleyWeil.PaleyField, (if x ∈ H then (PaleyWeil.paleyPositiveCount H x : ℤ) else 0)
          = (Nat.choose h 2 : ℤ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← hH]
        exact PaleyWeil.sum_paleyInternalIncidence H
      simp only [h2, if_true, if_false, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega]
      rw [this]; exact ⟨le_refl _, le_refl _⟩
    simp only [h0, h1, h2, if_false]
    by_cases h5 : i.val ≤ 5
    · simp only [h5, if_true]
      rw [hcommon]
      have hc : ∀ A ∈ H.powersetCard (i.val - 2),
          PaleyWeil.paleyCodegreeLower (i.val - 2) ≤ (PaleyWeil.paleyCommonCount A : ℤ) ∧
          (PaleyWeil.paleyCommonCount A : ℤ) ≤ PaleyWeil.paleyCodegreeUpper (i.val - 2) := by
        intro A hA
        have hAc := (Finset.mem_powersetCard.1 hA).2
        have : i.val - 2 = 1 ∨ i.val - 2 = 2 ∨ i.val - 2 = 3 := by omega
        unfold PaleyWeil.paleyCodegreeLower PaleyWeil.paleyCodegreeUpper
        rcases this with e | e | e
        · rw [e, hone A (by omega)]; norm_num
        · rw [e, PaleyWeil.paleyCommonCount_card_two A (by omega)]; norm_num
        · have := PaleyWeil.paleyCommonCount_card_three A (by omega)
          rw [e]; norm_num; omega
      constructor
      · have := Finset.card_nsmul_le_sum (H.powersetCard (i.val - 2)) _ _ (fun A hA => (hc A hA).1)
        simpa [Finset.card_powersetCard, nsmul_eq_mul, hH] using this
      · have := Finset.sum_le_card_nsmul (H.powersetCard (i.val - 2)) _ _ (fun A hA => (hc A hA).2)
        simpa [Finset.card_powersetCard, nsmul_eq_mul, hH] using this
    · simp only [h5, if_false]
      have := PaleyWeil.sum_paleyElementaryMoment_interval H (i.val - 3) (by omega) (by omega)
      rw [hH] at this
      exact this
  have hfeat : ∀ (x : PaleyWeil.PaleyField) (i : Fin (h + 4)),
      PaleyWeil.paleyMomentFeature H i.val x
        = PaleyWeil.paleyHistogramFeature h (PaleyWeil.paleyInside H x) (PaleyWeil.paleyPositiveCount H x) i.val := by
    intro x i
    have hi := i.isLt
    unfold PaleyWeil.paleyMomentFeature PaleyWeil.paleyHistogramFeature
    by_cases h0 : i.val = 0
    · simp only [h0, if_true]; unfold PaleyWeil.paleyInside; split_ifs <;> simp
    by_cases h1 : i.val = 1
    · simp only [h1, if_true, one_ne_zero, if_false]; unfold PaleyWeil.paleyInside; split_ifs <;> simp
    by_cases h2 : i.val = 2
    · simp only [h2, if_true, if_false, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega]
      unfold PaleyWeil.paleyInside; split_ifs <;> simp
    simp only [h0, h1, h2, if_false]
    by_cases h5 : i.val ≤ 5
    · simp only [h5, if_true]
    · simp only [h5, if_false]
      rw [PaleyWeil.paleyElementaryMoment_histogram H (i.val - 3) (by omega) x, hH]
  have hpt : ∀ x : PaleyWeil.PaleyField,
      denominator * (if (x ∉ H ∧ H.card - failures ≤ PaleyWeil.paleyPositiveCount H x) then 1 else 0)
        ≤ ∑ i : Fin (h + 4), coefficient i * PaleyWeil.paleyMomentFeature H i.val x := by
    intro x
    have hin : PaleyWeil.paleyInside H x < 2 := by
      unfold PaleyWeil.paleyInside; split_ifs <;> omega
    have hpos : PaleyWeil.paleyPositiveCount H x ≤ h - PaleyWeil.paleyInside H x := by
      unfold PaleyWeil.paleyPositiveCount PaleyWeil.paleyInside
      split_ifs with hx
      · have : H.filter (fun a => PaleyWeil.paleySign a x = 1) ⊆ H.erase x := by
          intro a ha
          rw [Finset.mem_filter] at ha
          rw [Finset.mem_erase]
          refine ⟨?_, ha.1⟩
          rintro rfl
          simp [PaleyWeil.paleySign] at ha
        have := Finset.card_le_card this
        rw [Finset.card_erase_of_mem hx, hH] at this
        exact this
      · rw [Nat.sub_zero, ← hH]; exact Finset.card_filter_le _ _
    have := hpoint ⟨PaleyWeil.paleyInside H x, hin⟩ ⟨PaleyWeil.paleyPositiveCount H x, by omega⟩ hpos
    simp only at this
    simp only [hfeat]
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine if_congr ?_ rfl rfl
    rw [hH]
    unfold PaleyWeil.paleyInside
    by_cases hx : x ∈ H <;> simp [hx]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.sum_comm] at hsum
  have hend : ∑ i : Fin (h + 4), ∑ x : PaleyWeil.PaleyField, coefficient i * PaleyWeil.paleyMomentFeature H i.val x
      ≤ ∑ i : Fin (h + 4), PaleyWeil.signedIntegerEndpoint (coefficient i)
        (PaleyWeil.paleyMomentLower h i.val) (PaleyWeil.paleyMomentUpper h i.val) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.mul_sum]
    unfold PaleyWeil.signedIntegerEndpoint
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (hbounds i).2 hc
    · exact mul_le_mul_of_nonpos_left (hbounds i).1 (le_of_lt (not_le.1 hc))
  have hfin : denominator * (PaleyWeil.paleyPrefixCount H failures : ℤ) < denominator * ((limit:ℤ)+1) :=
    lt_of_le_of_lt (hsum.trans hend) hcheck
  have := lt_of_mul_lt_mul_left hfin hden.le
  omega


