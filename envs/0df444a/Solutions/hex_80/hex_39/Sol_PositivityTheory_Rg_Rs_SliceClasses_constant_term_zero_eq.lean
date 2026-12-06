-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.constant_term_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:45:05.28869+00:00
-- url     : https://prove2.me/submissions/efa35156-21b6-4d91-b506-18f4c815ce3d

import Definitions.hex_1b.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EContJoin
import Definitions.hex_16.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ConstantTermZeroEq
import Theorems.hex_08.hex_f2.Thm_PositivityTheory_Rg_Rs_SliceClasses_E_L_apply
import Theorems.hex_79.hex_40.Thm_PositivityTheory_Rg_Rs_SliceClasses_aT_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution {N r : ℕ} (f : GA E N → ℂ) : E_L E N r 0 f = f := by
  funext g
  rw [E_L_apply, aT_zero, one_mul]
end PositivityTheory.Rg.Rs.SliceClasses
