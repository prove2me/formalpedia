-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.mapStar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:10:30.118074+00:00
-- url     : https://prove2.me/submissions/39abca65-fdfa-43dc-a70f-cf898a533333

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
theorem _root_.solution {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) : (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)
end PositivityTheory.SiegelWeilFormula.Krd
