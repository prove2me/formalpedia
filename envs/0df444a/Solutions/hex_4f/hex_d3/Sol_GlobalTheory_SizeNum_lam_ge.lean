-- Prove2me | solution 1 for GlobalTheory.SizeNum.lam_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:34:21.41125+00:00
-- url     : https://prove2.me/submissions/f2b730c3-c9ae-4826-9395-b86ecf09e5f6

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHyps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SizeNum
namespace GlobalTheory.SizeNum
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (a : Fin (2 * D.R.rS + D.R.k + 1)) (h : ¬ a.val < D.R.k - 1)
    (h' : a.val - (D.R.k - 1) < D.R.m) :
    lamD D τ a = -((D.hc τ).b ⟨a.val - (D.R.k - 1), h'⟩ : ℝ) := by
  show lamS D.R (D.hc τ) (Fin.cast (dimS_eq D.R) a) = _
  unfold lamS
  rw [dif_neg (show ¬ (Fin.cast (dimS_eq D.R) a).val < D.R.k - 1 from h),
    dif_pos (show (Fin.cast (dimS_eq D.R) a).val - (D.R.k - 1) < D.R.m from h')]
  rfl
end GlobalTheory.SizeNum
