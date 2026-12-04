-- Prove2me | solution 1 for GlobalTheory.Cyc.IsIo.isUnit_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:13:10.333417+00:00
-- url     : https://prove2.me/submissions/158ef167-eb9e-4ef8-be8a-0198295480f6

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
open Series Completion
variable {l}
namespace GlobalTheory.Cyc
namespace IsIo
theorem _root_.solution {e : OCb l} {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} (h : IsIo e io) (he : e ≠ 1) :
    IsUnit (inclW l (io PowerSeries.X)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (io PowerSeries.X).coeff 0 = e - 1 := by
    rw [h]
    change WittVector.constantCoeff (WittVector.teichmuller l e - 1) = _
    rw [map_sub, map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [inclW, WittVector.map_coeff, h0, map_ne_zero_iff _ (IsFractionRing.injective (OCb l) (Cb l))]
  exact sub_ne_zero.2 he
end IsIo
end GlobalTheory.Cyc
