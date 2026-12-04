-- Prove2me | solution 1 for Formalism.L2.Col.degree_weight_cast_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:18.168789+00:00
-- url     : https://prove2.me/submissions/bcd5b199-0eda-4c6d-86bc-1ed0b7261549

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Theorems.hex_0e.hex_c4.Thm_Formalism_L2_Col_natural_weight_cast_eq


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
open Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution {n κ : ℕ} (h : κ + 1 = n) (lam : DomWeight n) : (dW lam : ℝ) = (wt (plus (castW h lam)) : ℝ) := by
  subst h
  unfold dW wt
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  exact_mod_cast natural_weight_cast_eq lam i
end Formalism.L2.Col
