-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.fockB_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:12.705162+00:00
-- url     : https://prove2.me/submissions/6ad870c3-1163-405c-b80a-1b7f98157117

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum
variable {K : Type} [Field K] {N n : ℕ} (hN : N = n + 1) (G' : Matrix (Fin n) (Fin n) K) (g : K)
namespace GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum
theorem _root_.solution {σ : Type} (f : MvPolynomial σ ℝ) : 0 ≤ fockB f f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
end GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum
