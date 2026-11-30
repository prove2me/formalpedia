-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FrameEntries.glev_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:37:54.960234+00:00
-- url     : https://prove2.me/submissions/8fb34534-10b0-427c-b794-74190e9ec491

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Theorems.hex_ae.hex_c3.Thm_Formalism_FourierDecayAlt_P_FrameEntries_mul_inv_uh
import Theorems.hex_4a.hex_af.Thm_Formalism_FourierDecayAlt_P_FrameEntries_inv_mul_uh
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_e9.hex_89.Thm_Formalism_FourierDecayAlt_P_Qx8_mul_inv_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.FrameEntries
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.FrameEntries
theorem _root_.solution {i : Fin (r + 1)} {g : Mx k r} (hg : g ∈ Glev k r i) : g⁻¹ ∈ Glev k r i := by
  simp only [Glev, Set.mem_setOf_eq] at hg ⊢
  obtain ⟨hU, hfix⟩ := hg
  have h1 := mul_inv_uh hU
  have h2 := inv_mul_uh hU
  refine ⟨?_, fun a ha => ?_⟩
  · have hU' : gᴴ * Hpk k r * g = Hpk k r := hU
    show (g⁻¹)ᴴ * Hpk k r * g⁻¹ = Hpk k r
    calc (g⁻¹)ᴴ * Hpk k r * g⁻¹ = (g⁻¹)ᴴ * (gᴴ * Hpk k r * g) * g⁻¹ := by rw [hU']
      _ = (g * g⁻¹)ᴴ * Hpk k r * (g * g⁻¹) := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Hpk k r := by rw [h1, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · obtain ⟨e1, e2⟩ := hfix a ha
    constructor
    · conv_lhs => rw [← e1]
      rw [mulVec_mulVec, h2, one_mulVec]
    · conv_lhs => rw [← e2]
      rw [mulVec_mulVec, h2, one_mulVec]
end Formalism.FourierDecayAlt.P.FrameEntries
