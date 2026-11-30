-- Prove2me | solution 1 for GlobalTheory.Amp.RangeModel.deg_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:55.327854+00:00
-- url     : https://prove2.me/submissions/930a47a4-1197-4c76-ba5a-827d0c2b7f64

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_15.hex_74.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AbsOfRange
import Theorems.hex_be.hex_d9.Thm_GlobalTheory_Amp_RangeModel_vand_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RangeModel
namespace GlobalTheory.Amp.RangeModel
theorem _root_.solution (D : D7) (h : DegVand D) (W : LocW D.R.k D.R.rS) (l₁ l₂) (A₁ A₂ : LocS W)
    (h₁ : GoodS D l₁ A₁) (h₂ : GoodS D l₂ A₂) :
    A₂.deg / A₁.deg = Formalism.MainNotions.S.vand l₂ / Formalism.MainNotions.S.vand l₁ := by
  obtain ⟨P, -, hd, -⟩ := h₁.2.2.2.2.2.2.2.2.2.2
  rw [div_eq_div_iff hd.ne' (vand_pos h₁.1.1).ne', h W l₁ l₂ A₁ A₂ h₁ h₂, mul_comm]
end GlobalTheory.Amp.RangeModel
