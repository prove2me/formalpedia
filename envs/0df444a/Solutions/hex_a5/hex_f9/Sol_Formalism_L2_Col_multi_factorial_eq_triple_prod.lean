-- Prove2me | solution 1 for Formalism.L2.Col.multi_factorial_eq_triple_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:47.032217+00:00
-- url     : https://prove2.me/submissions/a14f9965-8194-4fbc-8f16-51b8365d7e7c

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (m : (ι × Fin n × Fin n) →₀ ℕ) : mfact m = ∏ τ : ι, ∏ s : Fin n, ∏ a : Fin n, (m (τ, a, s)).factorial := by
  unfold mfact
  rw [Finset.prod_subset (Finset.subset_univ m.support) (by
    intro k _ hk
    rw [Finsupp.notMem_support_iff.1 hk, Nat.factorial_zero]), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Fintype.prod_prod_type, Finset.prod_comm]
end Formalism.L2.Col
