-- Prove2me | solution 1 for GlobalTheory.LN.PelModel.apply_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:05:49.278803+00:00
-- url     : https://prove2.me/submissions/ddbd9e7f-ad48-45cd-8f3d-a45acc0370c8

import Mathlib
import Definitions.hex_93.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PelSt
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecEqOfSecConst
import Definitions.hex_71.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AdmissibleBasePowerSeries
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBasePowerSeriesSpanX
import Theorems.hex_51.hex_cf.Thm_GlobalTheory_LN_PelModel_admissibleBase_powerSeries_span_X
import Theorems.hex_42.hex_af.Thm_GlobalTheory_LN_PelModel_exists_hyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN GlobalTheory.LN.PelModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R]
  (I : Ideal R)
namespace GlobalTheory.LN.PelModel
theorem _root_.solution (h : PelSt) : ∃ (t : SAB GlobalTheory.HostModel.host (Sp (PowerSeries ℚ)))
    (P : PELUnif (Ideal.span {PowerSeries.X}) t), P.TorsionIso := by
  haveI : CharZero (PowerSeries ℚ) := algebraRat.charZero _
  obtain ⟨t, D, A, U, hU⟩ := exists_hyp GlobalTheory.HostModel.host _ _ (admissibleBase_powerSeries_span_X)
  obtain ⟨P, -, -, -, hP⟩ := h _ _ _ _ (admissibleBase_powerSeries_span_X) t D A U hU
  exact ⟨t, P, hP⟩
end GlobalTheory.LN.PelModel
