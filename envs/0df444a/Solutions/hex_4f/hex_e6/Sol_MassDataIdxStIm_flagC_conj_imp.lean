-- Prove2me | solution 1 for MassDataIdxStIm.flagC_conj_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:07:55.901134+00:00
-- url     : https://prove2.me/submissions/1d593250-4620-48d6-94ed-eac4d77dba68

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
import Definitions.hex_f0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlagC
import Theorems.hex_3a.hex_37.Thm_MassDataIdxStIm_span_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution (P Pi M : Matrix n n K) (hP : Pi * P = 1) (v : Fin m → n → K) (h : FlagC M v) :
    FlagC (P * M * Pi) (fun b => P *ᵥ v b) := by
  intro b
  have h1 : (P * M * Pi) *ᵥ (P *ᵥ v b) - P *ᵥ v b = P *ᵥ (M *ᵥ v b - v b) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hP, Matrix.mul_one, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
  rw [h1]
  have h2 := span_mulVec P (h b)
  rwa [Set.image_image] at h2
end MassDataIdxStIm
