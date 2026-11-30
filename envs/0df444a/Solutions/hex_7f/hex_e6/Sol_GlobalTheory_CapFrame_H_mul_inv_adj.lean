-- Prove2me | solution 1 for GlobalTheory.CapFrame.H_mul_inv_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:33:41.23155+00:00
-- url     : https://prove2.me/submissions/752b8738-7392-42ba-852e-c849bd859177

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_37.hex_2c.Thm_GlobalTheory_CapFrame_Hpk_mul_self
import Theorems.hex_12.hex_f9.Thm_GlobalTheory_CapFrame_mul_inv_U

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
theorem _root_.solution (hU : gᴴ * Hpk k r * g = Hpk k r) : Hpk k r * (g⁻¹)ᴴ = g * Hpk k r := by
  have h1 : (g⁻¹)ᴴ * gᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, mul_inv_U hU, Matrix.conjTranspose_one]
  have h2 : (g⁻¹)ᴴ * Hpk k r = Hpk k r * g := by
    conv_lhs => rw [← hU]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  calc Hpk k r * (g⁻¹)ᴴ = Hpk k r * ((g⁻¹)ᴴ * Hpk k r) * Hpk k r := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Hpk_mul_self, Matrix.mul_one]
    _ = g * Hpk k r := by rw [h2, ← Matrix.mul_assoc, Hpk_mul_self, Matrix.one_mul]
end GlobalTheory.CapFrame
