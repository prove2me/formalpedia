-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.muTu_of_countF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:08:47.854365+00:00
-- url     : https://prove2.me/submissions/7762a8dc-5d35-4aa5-a1bb-5fa731bf55f4

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_d1.hex_32.Thm_Formalism_MainNotions_GlobalTheoryTheory_mL_le_Xpp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : Lnk.CountF Fm) : J.MuTu Fm := by
  obtain ⟨C, x0, hC, h⟩ := h
  refine ⟨2 * C, x0, fun x hx i u => ?_⟩
  have h1 := (h x hx i u).2.1
  have h2 := mL_le_Xpp (Fm.D x i).R (Fm.L x i).sc
  calc _ ≤ C * (Fm.D x i).R.m * (Fm.L x i).sc.L := h1
    _ = C * (((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L) := by ring
    _ ≤ C * (2 * (Fm.L x i).sc.X'' (Fm.D x i).R.n) := mul_le_mul_of_nonneg_left h2 hC
    _ = 2 * C * (Fm.L x i).sc.X'' (Fm.D x i).R.n := by ring
end Formalism.MainNotions.GlobalTheoryTheory
