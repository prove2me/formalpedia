-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.mapStar_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:23:49.918144+00:00
-- url     : https://prove2.me/submissions/e90ee12b-efa3-4b95-a676-1bf5fa3ed3d0

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.Krd
theorem _root_.solution {ι : Type} [DecidableEq ι] : (1 : Matrix ι ι ℂ).map star = 1 :=
  Matrix.map_one _ (star_zero _) (star_one _)
end PositivityTheory.SiegelWeilFormula.Krd
