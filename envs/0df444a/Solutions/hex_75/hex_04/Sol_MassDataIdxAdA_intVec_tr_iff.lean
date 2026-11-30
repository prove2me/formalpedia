-- Prove2me | solution 1 for MassDataIdxAdA.intVec_tr_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:56:56.200449+00:00
-- url     : https://prove2.me/submissions/28a59bc9-f335-46d5-ae4b-2569af6241e8

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
import Theorems.hex_eb.hex_6d.Thm_MassDataIdxAdA_intVec_mulVec
import Theorems.hex_77.hex_02.Thm_MassDataIdxAdA_glK_int
import Theorems.hex_15.hex_3c.Thm_MassDataIdxAdA_glK_inv_int
import Theorems.hex_57.hex_12.Thm_MassDataIdxFrA_intVec_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxAdA
open Matrix
variable {K : Type*} [Field K] (O : ValuationSubring K) {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace MassDataIdxAdA
theorem _root_.solution (c : GL ι O) (w : ι → K) :
    (∀ i, (((glK O c : GL ι K) : Matrix ι ι K)ᵀ *ᵥ w) i ∈ O) ↔ ∀ i, w i ∈ O := by
  constructor
  · intro h i
    have := intVec_mulVec O (M := (((glK O c)⁻¹ : GL ι K) : Matrix ι ι K)ᵀ) (fun a b => glK_inv_int O c b a) h i
    rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one, Matrix.one_mulVec] at this
  · intro h i
    exact intVec_mulVec O (M := (((glK O c : GL ι K) : Matrix ι ι K))ᵀ) (fun a b => glK_int O c b a) h i
end MassDataIdxAdA
