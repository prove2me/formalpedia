-- Prove2me | solution 1 for Formalism.L2.Col.triangular_number_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:42.868962+00:00
-- url     : https://prove2.me/submissions/cefd0c26-f304-4b80-953a-2629168fee1e

import Mathlib
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
import Theorems.hex_cd.hex_9c.Thm_Formalism_FrobeniusOrbits_Cond_two_dvd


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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.HermitianLattices.TraceIntegrality
namespace Formalism.L2.Col
theorem _root_.solution (κ : ℕ) : (((κ + 1) * κ / 2 : ℕ) : ℝ) = ((κ : ℝ) + 1) * (κ : ℝ) / 2 := by
  have h2 : 2 ∣ (κ + 1) * κ := by
    rw [mul_comm]
    exact (Nat.even_mul_succ_self κ).two_dvd
  rw [Nat.cast_div h2 (by norm_num)]
  push_cast
  ring
end Formalism.L2.Col
