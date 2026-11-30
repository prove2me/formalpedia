-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.rank_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:06.245902+00:00
-- url     : https://prove2.me/submissions/221253b1-df8c-48f8-a8ca-740bf50adcf6

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_88.hex_2e.Thm_Formalism_MainNotions_product_first_zeroth_parts_rank_nat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (W : FreeT D u) :
    ((D.mem u).A.du : ℚ) = (D.duS u : ℚ) * (1 - 1 / (((D.mem u).A.T : ℚ) - 1)) ^ D.R.f := by
  have h := rank_nat W
  have h2 : 2 ≤ (D.mem u).A.T := (D.mem u).A.T_prime.two_le
  have hq : ((D.mem u).A.du : ℚ) * (((D.mem u).A.T : ℚ) - 1) ^ D.R.f =
      (D.duS u : ℚ) * (((D.mem u).A.T : ℚ) - 1 - 1) ^ D.R.f := by
    have := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast [Nat.cast_sub (show 1 ≤ (D.mem u).A.T by omega), Nat.cast_sub (show 1 ≤ (D.mem u).A.T - 1 by omega)] at this
    exact this
  have h1 : (((D.mem u).A.T : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ ((D.mem u).A.T : ℚ) := by exact_mod_cast h2
    intro h0; linarith
  have e : (1 - 1 / (((D.mem u).A.T : ℚ) - 1)) = (((D.mem u).A.T : ℚ) - 1 - 1) / (((D.mem u).A.T : ℚ) - 1) := by
    field_simp
  rw [e, div_pow, ← mul_div_assoc, ← hq, mul_div_assoc, div_self (pow_ne_zero _ h1), mul_one]
end Formalism.MainNotions.product_first_zeroth_parts
