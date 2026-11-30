-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.alfProd_inv_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:31:44.440271+00:00
-- url     : https://prove2.me/submissions/83340767-91a9-48ba-833e-d7f902eb3d93

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Theorems.hex_86.hex_f0.Thm_Formalism_MainNotions_TheoremBConstants_rdE_le
import Theorems.hex_e4.hex_b8.Thm_Formalism_MainNotions_TheoremBConstants_alfProd_inv_le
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
theorem _root_.solution (D : D7) (Ch b : ℝ) (hCh : 0 ≤ Ch) (hb : 2 ≤ b) (hka : 0 < kaRe D)
    (hk2 : (kaRe D)⁻¹ ≤ b ^ Ch) (n : ℕ) (hn : n ≤ D.R.rS + 1) :
    (((∏ i : Fin n, alf D i) ^ 2) ^ 2)⁻¹ ≤ b ^ ((3 + Ch) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hRd := rdE_le D b Ch hb hka hk2
  have hRd1 : (1 : ℝ) ≤ b ^ (3 + Ch) := Real.one_le_rpow (by linarith) (by linarith)
  have h := alfProd_inv_le D (b ^ (3 + Ch)) hRd1 hRd n hn
  calc _ ≤ (b ^ (3 + Ch)) ^ ((2 * D.R.rS + 2) ^ 2) := h
    _ = b ^ ((3 + Ch) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        push_cast
        try ring
end Formalism.MainNotions.TheoremBConstants
