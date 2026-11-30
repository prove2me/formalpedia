-- Prove2me | solution 1 for GlobalTheory.ProdHaar.continuous_mulP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:49:05.879987+00:00
-- url     : https://prove2.me/submissions/9846c98a-9a32-4672-b53d-6298afb96f6d

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.ProdHaar
open PI
variable {m : ℕ}
namespace GlobalTheory.ProdHaar
theorem _root_.solution : Continuous (mulP (m := m)) := by
  have h1 : Continuous (fun p : MtM m × MtM m => (Matrix.of p.1 : Matrix (Fin m) (Fin m) ℂ)) := continuous_fst
  have h2 : Continuous (fun p : MtM m × MtM m => (Matrix.of p.2 : Matrix (Fin m) (Fin m) ℂ)) := continuous_snd
  exact h1.matrix_mul h2
end GlobalTheory.ProdHaar
