-- Prove2me | solution 1 for GlobalTheory.CapFrame.inv_apply_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:55:32.401598+00:00
-- url     : https://prove2.me/submissions/7a222055-01cc-4d4f-b644-0da3b8aec908

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_6e.hex_25.Thm_GlobalTheory_CapFrame_Hpk_mul_apply
import Theorems.hex_5f.hex_0e.Thm_GlobalTheory_CapFrame_mul_Hpk_apply
import Theorems.hex_07.hex_58.Thm_GlobalTheory_CapFrame_inv_eq_U

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace GlobalTheory.CapFrame
theorem _root_.solution (hU : gᴴ * Hpk k r * g = Hpk k r) (i j) :
    g⁻¹ i j = sgnIx k r i * star (g (dualIx k r j) (dualIx k r i)) * sgnIx k r j := by
  rw [inv_eq_U hU, mul_Hpk_apply, Hpk_mul_apply, Matrix.conjTranspose_apply]
end GlobalTheory.CapFrame
