-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_uF_ne_zero_b4955b87c003
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:18.961355+00:00
-- url     : https://prove2.me/submissions/e736d239-c56c-4690-96b9-91048e57dc6a

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_Xk_ne_zero_a1d1c3274004


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
theorem _root_.solution : uF ≠ 0 := by
  intro h
  have h' := congrArg incl h
  rw [map_zero] at h'
  exact div_ne_zero (Xk_ne_zero 1) (Xk_ne_zero 0) h'
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
