-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.measInfXfer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:20.060592+00:00
-- url     : https://prove2.me/submissions/8649c751-de6e-4a34-9712-04b5a429c893

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
import Theorems.hex_8b.hex_0a.Thm_Formalism_L2_SG_Pf_MeasInfW_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (h1 : IsoStep) (h2 : NStep) (h3 : HStep) (h4 : NClosed) (h5 : HClosed) :
    Formalism.L2.SG.Pf.MeasInf.InfTransfer := by
  intro I hb r e f z T hstd muN muH hN hH
  obtain ⟨E, hE⟩ := h1 I hb
  obtain ⟨ν1, hν1, hamb1⟩ := transport I E _ (Ninf I e z)
    (fun s => by rw [hE]; exact h2 I hb r e f z T hstd s) (h4 I r e z) muN hN
  obtain ⟨ν2, hν2, hamb2⟩ := transport I E _ (Hset I (Set.range e ∪ Set.range f ∪ {z}))
    (fun s => by rw [hE]; exact h3 I hb r e f z s) (h5 I _) muH hH
  have hEfun : (E : I.Ginf → HI I) = Formalism.L2.SG.Pf.MeasInf.toInfL I hb := funext hE
  refine ⟨ν1, ν2, hν1, hν2, ?_, ?_⟩
  · rw [hamb1, hEfun]
  · rw [hamb2, hEfun]
end Formalism.L2.SG.Pf.MeasInfW
