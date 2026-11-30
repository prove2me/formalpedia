-- Prove2me | solution 1 for PaleyWeil.paleyUnaryBound_33_3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:05:36.814137+00:00
-- url     : https://prove2.me/submissions/1cf380ef-aff5-442f-8b21-a596c0f32c57

import Theorems.hex_bb.hex_0e.Thm_PaleyWeil_paleyPrefixCount_le_of_certificate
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


/-! Generated exact certificates for Paley2659 unary prefix populations.

Source: analysis/exact-no-quartic-prefix-certificates.json
SHA256: dc3ad7df3e611e464a1f7c632fda6cf4741ab8f9fa4fecbec6468ba3c73aa95f
Only the ordinary moments of degrees 1, 2, 3 and the proved signed Weil
intervals are used. No ordinary quartic codegree bound is assumed.
Every finite comparison below is checked by the Lean kernel with `decide`.
The original campaign checkpoint is preserved unchanged.
-/
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Finset
open PaleyWeil


def chooseF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial
lemma choose_chooseF (n k : ℕ) : Nat.choose n k = chooseF n k := Nat.choose_eq_descFactorial_div_factorial n k
def momentF (n p j : ℕ) : ℤ :=
  if j ≤ n then
    ∑ i ∈ Finset.range (n - j + 1),
      (chooseF p i : ℤ) * (if n - j - i ≤ n - p then (-1 : ℤ) ^ (n - p - (n - j - i)) * (chooseF (n - p) (n - j - i) : ℤ) else 0)
  else 0
lemma moment_eq (n p j : ℕ) : PaleyWeil.signedHistogramMoment n p j = momentF n p j := by
  unfold PaleyWeil.signedHistogramMoment momentF PaleyWeil.signedHistogramPolynomial
  split_ifs with h
  swap
  · rfl
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.coeff_X_add_one_pow, ← choose_chooseF]
  congr 1
  have : (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) := by
    rw [map_neg, map_one, sub_eq_add_neg]
  rw [this, Polynomial.coeff_X_add_C_pow, ← choose_chooseF]
  split_ifs with h2
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
def featF (h inside positives i : ℕ) : ℤ :=
  if i = 0 then 1 - (inside : ℤ)
  else if i = 1 then (inside : ℤ)
  else if i = 2 then (inside : ℤ) * (positives : ℤ)
  else if i ≤ 5 then (chooseF positives (i - 2) : ℤ)
  else momentF (h - inside) positives (i - 3)
lemma feat_eq (h a p i : ℕ) : PaleyWeil.paleyHistogramFeature h a p i = featF h a p i := by
  unfold PaleyWeil.paleyHistogramFeature featF
  simp only [moment_eq, choose_chooseF]
def lowerF (h i : ℕ) : ℤ :=
  if i = 0 then 2659 - (h : ℤ)
  else if i = 1 then (h : ℤ)
  else if i = 2 then (chooseF h 2 : ℤ)
  else if i ≤ 5 then (chooseF h (i - 2) : ℤ) * PaleyWeil.paleyCodegreeLower (i - 2)
  else (chooseF h (i - 3) : ℤ) * (PaleyWeil.paleyCharacterCenter (i - 3) - PaleyWeil.paleyCharacterRadius (i - 3))
def upperF (h i : ℕ) : ℤ :=
  if i = 0 then 2659 - (h : ℤ)
  else if i = 1 then (h : ℤ)
  else if i = 2 then (chooseF h 2 : ℤ)
  else if i ≤ 5 then (chooseF h (i - 2) : ℤ) * PaleyWeil.paleyCodegreeUpper (i - 2)
  else (chooseF h (i - 3) : ℤ) * (PaleyWeil.paleyCharacterCenter (i - 3) + PaleyWeil.paleyCharacterRadius (i - 3))
lemma lower_eq (h i : ℕ) : PaleyWeil.paleyMomentLower h i = lowerF h i := by
  unfold PaleyWeil.paleyMomentLower lowerF; simp only [choose_chooseF]
lemma upper_eq (h i : ℕ) : PaleyWeil.paleyMomentUpper h i = upperF h i := by
  unfold PaleyWeil.paleyMomentUpper upperF; simp only [choose_chooseF]

theorem _root_.solution (H : Finset PaleyField) (hH : H.card = 33) :
    paleyPrefixCount H 3 ≤ 112  := by
  refine PaleyWeil.paleyPrefixCount_le_of_certificate 33 3 112 392
    ![511, 512, 0, -62, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
    (by norm_num) (by norm_num) ?_ ?_ H hH
  · simp only [feat_eq]
    decide +kernel
  · simp only [lower_eq, upper_eq]
    decide +kernel


