-- Prove2me | solution 1 for GRHReadable.New.Selmer.isNegligible_denominatorError
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:16:35.635125+00:00
-- url     : https://prove2.me/submissions/2021269f-4a66-4e25-911f-0e20e7b9df41

import Mathlib
import Definitions.hex_b4.hex_4e.Def_GRHReadableT169
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185
import Theorems.hex_89.hex_a7.Thm_GRHReadable_New_Selmer_denominatorError_eq_natCast
import Theorems.hex_1b.hex_f3.Thm_GRHReadable_New_Selmer_isNegligible_padicValNat_oddClassBound
import Theorems.hex_86.hex_e5.Thm_GRHReadable_New_Selmer_sum_padicValNat_mul_log_le

section
-- module Solutions.GRHReadable.New.Congruences.FitTwistsExist
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# All data have regular families of m-fold twists

This file states the conclusion of the Selmer group argument.

* `New.exists_isRegularFamily`: for all data `D` there is a family of `m`-fold twists, one for each
  prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, that is regular (`New.Data.IsRegularFamily`): for the
  first `m` powers of its members the inverse ratios of `L`-values have height at most `D.x₁`, and
  the logarithms of the denominators of the projections to lifts sum over the primes to at most
  `D.denominatorBudget`.
* `New.Selmer.exists_mFoldTwist_hasDenominatorsLe`: the twist for one prime and one isomorphism.
* `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`: the lifts are spanned by forms that
  lift one of finitely many eigensystems, which do not depend on the twist.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `New.Data.IsNegligible`: nonnegative reals `e l` with `∑ e l log l ≤ x ^ C` over every finite set
  of primes, where `x = D.x` is the length of the prime sum, the smallest scale of the data.
* `New.Selmer.IsMainSummand`: an `ℓ`-adic Galois representation satisfies the local and global
  conditions `IsMainSummandLike` and, up to a twist and a string of characters, gives the traces of
  the representations attached to the lifts of a Hecke eigensystem, for all twists of a descent
  pair.
* `New.Selmer.DenominatorLe`: an operator `Λ` on a space `Z` of forms, with determinant of norm at
  least `exp (-(dim Z · r · β))` at `ι`, clears the denominators of the orthogonal projection to
  `Z`. Here `r` is the rank of the source of the lift.

## Relation to the literature

For each prime ℓ and each identification of the complex numbers with the algebraic closure of the
ℓ-adic numbers, there is a twist whose first m powers have few congruences. For these twists, the
denominators of projections to theta lifts and the divisibility of ratios of Hecke values sum over
all ℓ to a total that the heights afford. It is known that denominators of projections to lifts give
Selmer classes and that twisting lowers Selmer ranks. Related work: Prasanna, Integrality of a ratio
of Petersson norms, 2006 (after Ribet, 1976; Wiles); Klosin, Congruences among modular forms on
U(2,2) and the Bloch–Kato conjecture, 2009; Mazur–Rubin, Ranks of twists of elliptic curves, 2010.
-/

open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real

/-- The error term `denominatorError D l` of the bound for the denominators of projections to lifts
is finite: it is an explicit combination of the `l`-adic valuations of `oddClassBound D`, the bound
for odd Galois cohomology classes, and `D.chosenGroupOrder`, the order of a product of general
linear groups over residue fields. These terms are negligible with the exponent `4000`: with weights
`log l` they sum to at most `D.x ^ 4000` over every finite set of primes. -/
lemma New.Selmer.isNegligible_denominatorError_oai {P : Parameters} (D : Data P) :
    D.IsNegligible 4000 fun l : ℕ ↦ (denominatorError D l).toReal := by
  refine ⟨fun l ↦ ENNReal.toReal_nonneg, fun T hT ↦ ?_⟩
  -- every term is a multiple of the valuation of `oddClassBound D` or of `D.chosenGroupOrder`
  let c : ℝ := 8 * D.f * D.t + 2 + ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap)
  calc ∑ l ∈ T, (denominatorError D l).toReal * log l
      = D.t * ∑ l ∈ T, (padicValNat l (oddClassBound D) : ℝ) * log l +
          c * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [denominatorError_eq_natCast, ENNReal.toReal_natCast]
        push_cast [c]
        ring
    _ ≤ D.t * D.x ^ 2000 + c * log D.chosenGroupOrder := by
        grw [(isNegligible_padicValNat_oddClassBound D).sum_mul_log_le T hT,
          sum_padicValNat_mul_log_le T hT le_rfl]
    _ ≤ D.x ^ 4000 := D.le_of_hasLogBound
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.isNegligible_denominatorError_oai := @GRHReadable.New.Selmer.isNegligible_denominatorError_oai
