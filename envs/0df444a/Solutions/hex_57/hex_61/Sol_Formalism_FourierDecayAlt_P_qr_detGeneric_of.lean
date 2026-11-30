-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_detGeneric_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:07:34.650685+00:00
-- url     : https://prove2.me/submissions/8109628c-bd99-4716-a1d2-411c2b8548a0

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Theorems.hex_33.hex_ad.Thm_Formalism_FourierDecayAlt_P_FrameEntries_capLft_smul
import Theorems.hex_e8.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx8_loc_capLft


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
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (h : Formalism.FourierDecayAlt.Q.DetHatRegular) : Formalism.FourierDecayAlt.Q.DetGeneric := by
  intro k r z z' f u u' hz hz' hT hT' hf _ Bs Bs' hB hB' hE g hg Y
  rw [h k r z z' f hz hz' hT hT' hf Bs Bs' hB hB' g ⟨hg, Set.mem_univ _⟩ Y,
    Qx8.loc_capLft isOpen_univ Bs hB.1 _ _ _ (fun x hx => (hE x hx.1 Y).2) g ⟨hg, Set.mem_univ _⟩,
    FrameEntries.capLft_smul]
  beta_reduce
  rw [(hE g hg Y).1, Finset.prod_mul_distrib]
  simp only [smul_eq_mul]
  ring
end Formalism.FourierDecayAlt.P
