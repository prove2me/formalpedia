-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.AQ_half_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:00:08.119651+00:00
-- url     : https://prove2.me/submissions/af5f1185-1616-44dd-90da-223269fb8852

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (D : D7) (Cb2 : ℝ) (h : 0 ≤ Cb2) :
    (((AQ D Cb2 + 1) / 2 : ℕ) : ℝ) ≤ Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 + 1 := by
  have h1 : (AQ D Cb2 + 1) / 2 ≤ AQ D Cb2 := by omega
  have h2 : (AQ D Cb2 : ℝ) < Cb2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 + 1 := by
    unfold AQ
    exact Nat.ceil_lt_add_one (mul_nonneg h (sq_nonneg _))
  calc (((AQ D Cb2 + 1) / 2 : ℕ) : ℝ) ≤ (AQ D Cb2 : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2.le
end Formalism.MainNotions.TheoremBConstants
