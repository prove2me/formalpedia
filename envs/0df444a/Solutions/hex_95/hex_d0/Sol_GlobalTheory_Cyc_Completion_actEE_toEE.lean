-- Prove2me | solution 1 for GlobalTheory.Cyc.Completion.actEE_toEE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:40:42.25335+00:00
-- url     : https://prove2.me/submissions/e324fa1a-60b9-42ee-b047-09ea03507015

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries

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
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
open GlobalTheory.Cyc.Completion
open Series
variable (n : ℕ)
variable {l O n}
variable (l O n)
namespace GlobalTheory.Cyc.Completion
theorem _root_.solution (c : ℤ_[l]ˣ) (a : LetA O n) :
    actEE l O n c (toEE l O n a) = toEE l O n (letγ (act l O c) a) := actEE1_toEE l O n c a
end GlobalTheory.Cyc.Completion
