-- Prove2me | solution 1 for MassDataVolumesW.inVolumesAt_of_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:01:21.598603+00:00
-- url     : https://prove2.me/submissions/d8ad1a00-e962-43a3-8c2d-673c7f49f8c2

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_46.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcWeil
import Definitions.hex_f1.hex_52.Def_Formalism_PeriodIntegrals_VolFromSW
import Definitions.hex_c8.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_Assembly
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_76.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepFrameStd
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_4d.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_InVolumesAtOfSWW
import Theorems.hex_e2.hex_07.Thm_MassDataVolumesW_covol_eq_covolBy_w
import Theorems.hex_64.hex_df.Thm_MassDataVolumesW_stepSizeW
import Theorems.hex_b1.hex_a5.Thm_MassDataVolumesW_stepHerm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataVolumesW
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Volumes
  Formalism.L2.SG.Measures Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MeasureTheory
open scoped TensorProduct
namespace MassDataVolumesW
theorem _root_.solution
    (hV : ∀ {D : D7} (X : HidaSetting D),
      Formalism.L2.SG.Pf.NcWeil.VolStabW X.B.I.F X.B.I.E X.B.I.cm.sig X.B.I.n X.B.I.J)
    (hG : StepGramH) :
    ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
      (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
      (L : LocIn (TypX X)) (A : AnIn), InVolumesAt X hb hK FdN FdN' u u' X0 L A := by
  intro D X hb hK FdN FdN' u u' X0 L A
  intro _hX ψ hψ hT1 νH hνH hcH hT1' νH' hνH' hcH' hTB νB hdet hνB hcB hN hN'
  have hs := stepSizeW X
  have hn := X.measG_norm
  have eB := covol_eq_covolBy_w (hV X) (stepHerm X) (a := 2 * D.R.rS + 2) (by omega) (by omega) X0 hTB
    hdet hψ hn.1 hνB (hn.2.2.2.2.1 X0) hcB
  have eH := covol_eq_covolBy_w (hV X) (stepHerm X) (a := D.R.rS + 1 + D.R.rS) (by omega) (by omega) _
    hT1 (hG X u hT1) hψ hn.1 hνH (X.measW_norm u).1 hcH
  have eH' := covol_eq_covolBy_w (hV X) (stepHerm X) (a := D.R.rS + 1 + D.R.rS) (by omega) (by omega) _
    hT1' (hG X u' hT1') hψ hn.1 hνH' (X.measW_norm u').1 hcH'
  refine ⟨?_, hN, hN'⟩
  show covol (X.measG.μB X0) * covolBy (G := HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J)
      (HFinIn (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) X.measG.μG =
    covol (X.measW u).μH * covol (X.measW u').μH
  rw [eB]
  exact (congrArg₂ (· * ·) eH eH').symm
end MassDataVolumesW
