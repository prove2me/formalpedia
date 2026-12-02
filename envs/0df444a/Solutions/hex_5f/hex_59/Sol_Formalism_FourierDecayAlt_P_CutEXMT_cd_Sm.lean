-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXMT.cd_Sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:54.008162+00:00
-- url     : https://prove2.me/submissions/8c2bfed3-6231-48f4-8779-ba0324d7032b

import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
import Theorems.hex_ef.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutEXMT_cd_adj
import Theorems.hex_40.hex_69.Thm_Formalism_FourierDecayAlt_P_CutEXMT_cd_Wm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
namespace Formalism.FourierDecayAlt.P.CutEXMT
theorem _root_.solution (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun Z : Fin n → Fin n → ℂ => Sm (Matrix.of Z) i j) {Z | (Matrix.of Z).det ≠ 0} := by
  have hW : ContDiffOn ℝ ∞ (fun Z : Fin n → Fin n → ℂ => fun a b => Wm (Matrix.of Z) a b)
      {Z | (Matrix.of Z).det ≠ 0} :=
    contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => cd_Wm a b
  exact (cd_adj i j).comp_contDiffOn hW
end Formalism.FourierDecayAlt.P.CutEXMT
