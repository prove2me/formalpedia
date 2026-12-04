-- Prove2me | solution 1 for P2M_GlobalTheory_Cyc__root_ne_one_939f020ee850
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:28:42.851777+00:00
-- url     : https://prove2.me/submissions/e739c3d3-f906-4a4f-8a06-fdda7296c71d

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_b6.hex_48.Thm_P2M_GlobalTheory_Cyc__root_pow_a48c6df03790
import Theorems.hex_80.hex_5b.Thm_P2M_Formalism_BasicNotions_LocAinf___ne_one_c5617a838e7d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}
namespace GlobalTheory.Cyc
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) : AI.εroot s ≠ 1 := fun h =>
  AI.ε_ne_one (by rw [← εroot_pow AI s, h, one_pow])
end GlobalTheory.Cyc
