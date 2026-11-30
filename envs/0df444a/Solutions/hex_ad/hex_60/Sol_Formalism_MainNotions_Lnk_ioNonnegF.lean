-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.ioNonnegF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:02.300891+00:00
-- url     : https://prove2.me/submissions/6073dbab-dbc3-489b-bc9b-e754d241bf91

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_79.hex_59.Thm_Formalism_MainNotions_Lnk_IOsum_nonneg
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : IoNonnegF Fm :=
  ⟨Fm.x1 + 1, fun x hx i => by
    have hx1 : Fm.x1 < x := by linarith
    exact IOsum_nonneg (Fm.Gx x i) Fm.GK Fm.GK_nonneg (Fm.ex x hx1 i).kapI_def
      (fun w => (Fm.fills x hx1 i w).2.2.2.2.2.1)⟩
end Formalism.MainNotions.Lnk
