-- Prove2me | solution 1 for PaleyWeil.paleyElementaryMoment_histogram
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:04:51.471134+00:00
-- url     : https://prove2.me/submissions/adaa8755-869e-4287-bafc-decf335c47bf

import Theorems.hex_48.hex_a8.Thm_PaleyWeil_paley_sign_polynomial
import Definitions.hex_7e.hex_00.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659Histogram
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
import Mathlib.RingTheory.Polynomial.Vieta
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
namespace Polynomial
end Polynomial


open Finset Polynomial
open PaleyWeil


theorem _root_.solution (H : Finset PaleyField) (j : ℕ)
    (hj : j ≤ H.card) (x : PaleyField) :
    paleyElementaryMoment H j x =
      signedHistogramMoment (H.card - paleyInside H x) (paleyPositiveCount H x) j  := by
  classical
  have h := PaleyWeil.paley_sign_polynomial H x
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff (H.card - j)) h

  have hv : (∏ a ∈ H, (X + C (PaleyWeil.paleySign a x) : Polynomial ℤ)).coeff (H.card - j)
      = PaleyWeil.paleyElementaryMoment H j x := by
    rw [Finset.prod_X_add_C_coeff _ _ (Nat.sub_le _ _), Nat.sub_sub_self hj]
    rfl
  rw [hv] at hc
  rw [hc, Polynomial.coeff_mul_X_pow']
  have hle : PaleyWeil.paleyInside H x ≤ H.card := by
    unfold PaleyWeil.paleyInside
    split_ifs with hx
    · exact Finset.card_pos.2 ⟨x, hx⟩
    · omega
  unfold PaleyWeil.signedHistogramMoment
  by_cases hin : PaleyWeil.paleyInside H x ≤ H.card - j
  · rw [if_pos hin, if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hin, if_neg (by omega)]


