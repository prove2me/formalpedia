-- Prove2me | solution 1 for GlobalTheory.PZ.LTModel.bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:31:58.607209+00:00
-- url     : https://prove2.me/submissions/b9e42c6c-9486-40be-9f76-1ab41d749c9b

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
namespace GlobalTheory.PZ.LTModel
theorem _root_.solution : Function.Bijective (algebraMap ℤ_[2] ↥(OL Kb)) := by
  have hinj : Function.Injective (algebraMap ℤ_[2] ↥Kb.1) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[2] ℚ_[2] ↥Kb.1]
    exact (algebraMap ℚ_[2] ↥Kb.1).injective.comp (IsFractionRing.injective ℤ_[2] ℚ_[2])
  constructor
  · intro a b h
    exact hinj (congrArg Subtype.val h)
  · rintro ⟨⟨x, hx⟩, hi⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hi' : IsIntegral ℤ_[2] (algebraMap ℚ_[2] ↥Kb.1 y) := hi
    have hy : IsIntegral ℤ_[2] y := (isIntegral_algebraMap_iff (algebraMap ℚ_[2] ↥Kb.1).injective).1 hi'
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hy
    exact ⟨a, rfl⟩
end GlobalTheory.PZ.LTModel
