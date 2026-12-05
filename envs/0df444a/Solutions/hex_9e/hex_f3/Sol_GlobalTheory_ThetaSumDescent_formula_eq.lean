-- Prove2me | solution 1 for GlobalTheory.ThetaSumDescent.formula_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:14.638337+00:00
-- url     : https://prove2.me/submissions/7570382a-ffb5-4ff4-9513-b6a317dd129d

import Mathlib
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOneClassSeriesDescends
import Definitions.hex_c2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueLinearInPolynomial
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.CoverDescent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaSumDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
theorem solution {V F S Qt J : Type} [Field F] [CommRing S] [Algebra F S] [Fintype Qt] [Fintype J]
    (k N : F) (w : Qt → F) (G : Qt → J → (V →₀ ℕ) → S) (d : ℕ) (P : MvPolynomial V F) (hP : P.IsHomogeneous d)
    (s : Finset (V →₀ ℕ)) (hs : P.support ⊆ s) :
    algebraMap F S (k * (N ^ P.totalDegree)⁻¹) *
        ∑ᶠ q, algebraMap F S (w q) * ∑ j, ∑ mo ∈ P.support, algebraMap F S (P.coeff mo) * G q j mo =
      ∑ q, ∑ mo ∈ s, algebraMap F S (w q * P.coeff mo) * (algebraMap F S (k * (N ^ d)⁻¹) * ∑ j, G q j mo) := by
  by_cases h0 : P = 0
  · subst h0
    simp
  rw [hP.totalDegree h0, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_subset hs fun mo _ hmo => by simp [MvPolynomial.notMem_support_iff.1 hmo],
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mo _ => ?_
  rw [← Finset.mul_sum, map_mul _ (w q)]
  ring
