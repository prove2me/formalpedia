-- Prove2me | solution 1 for Formalism.L2.Col.det_shift_eq_last_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:23.267212+00:00
-- url     : https://prove2.me/submissions/79162067-2c3e-4c66-be8e-a2081db3cf2f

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
open Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution {n κ : ℕ} (h : κ + 1 = n) (lam : DomWeight n) : lam.detShift = castW h lam (Fin.last κ) := by
  subst h
  unfold DomWeight.detShift
  rw [dif_pos (Nat.succ_pos κ)]
  rfl
end Formalism.L2.Col
