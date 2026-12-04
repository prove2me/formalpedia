-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.eq_jn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:31.117091+00:00
-- url     : https://prove2.me/submissions/8ba66ede-a6fc-4f4d-ad97-ec71ef4457e1

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Theorems.hex_a1.hex_db.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_injective
import Theorems.hex_70.hex_3f.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_mul
import Theorems.hex_23.hex_55.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_nG
import Theorems.hex_f4.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_jG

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
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution (g : GR n) (b : Matrix (Fin n) (Fin n) ℂ) (hb : bᴴ = b) (h : mR g = JJ n * nU b) : g = jG n * nG b :=
  mR_injective (by rw [mR_mul, mR_jG, mR_nG hb, h])
end PositivityTheory.SiegelWeilFormula.KLI
