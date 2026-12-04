-- Prove2me | solution 1 for GlobalTheory.FrameChoice.theta_alg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:03:00.053687+00:00
-- url     : https://prove2.me/submissions/852d14c9-e93a-4978-885a-841f1f132651

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_68.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipotStatement
import Definitions.hex_6e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternUnitriangularStrongApproximationStatement
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFramesPrescribedLocalClasses
import Theorems.hex_5c.hex_dc.Thm_GlobalTheory_FrameChoice_theta_mem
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
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameChoice
variable {D : D7}
namespace GlobalTheory.FrameChoice
theorem _root_.solution (Z : LocDat D) (p : PlF D) :
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Formalism.MainNotions.S.LocNG.theta (Z.M p)) ∈ (Z.M p).L.O := by
  rw [(Z.M p).L.O_def]
  have hθ := theta_mem Z p
  have e : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Formalism.MainNotions.S.LocNG.theta (Z.M p)) =
      algebraMap 𝒪[(D.s.atP p).Fp] (D.s.atP p).Ep ⟨_, hθ⟩ := rfl
  rw [e]
  exact isIntegral_algebraMap
end GlobalTheory.FrameChoice
