-- Prove2me | solution 1 for GlobalTheory.AutQuot.mem_perpS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:19.414767+00:00
-- url     : https://prove2.me/submissions/fddf44b8-ca2f-4e80-916d-56da34ccd389

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_c8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotentStatement
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeRepresentativeNormalisedStatement
import Definitions.hex_9d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryUnitriangularizingFlagStabilizerStatement
import Definitions.hex_09.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeAutomorphismsEqAdaptedModUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
namespace GlobalTheory.AutQuot
theorem _root_.solution {U : Submodule D.host.E (VS D).V} {y : (VS D).V} :
    y ∈ perpS (VS D) U ↔ ∀ x ∈ U, (VS D).hT x y = 0 := Iff.rfl
end GlobalTheory.AutQuot
