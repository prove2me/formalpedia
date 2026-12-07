-- Prove2me | solution 1 for GlobalTheory.HL.MovedTermPhase.exists_termFrame_admissibilityWitness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:14:38.202711+00:00
-- url     : https://prove2.me/submissions/cee256e3-36fa-4eee-bb9f-72d98c66ca1d

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_f0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOrbitsHeightsAmplitudesInCoordinatesStatement
import Definitions.hex_15.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDatumEquivariantFlagIsometriesStatement
import Definitions.hex_99.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiOfEq
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_bf.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedRowLatticeTermIsLatticeStatement
import Definitions.hex_09.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularFrameChangeFromLinearAutStatement
import Definitions.hex_df.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimpleRootCoefEqSuperdiagonalSumFramesStatement
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularMulInvSuperdiagonalSumSubStatement
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalScalarMulEqDifferentGenMulThetaStatement
import Definitions.hex_c0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermWeightEqCharacterMulInvStatement
import Definitions.hex_26.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsLocalTermAtPlaceStatement
import Definitions.hex_f0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhase
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MovedTermPhase
namespace GlobalTheory.HL.MovedTermPhase
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (t : TauC Y u u'), ∃ ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E), AdmWit t.lam (gS D) (lf D (X.Fu u)) t.frame ξ := by
  intro D X Y u u' t
  exact t.rep.2.2.2.2.2.1
end GlobalTheory.HL.MovedTermPhase
