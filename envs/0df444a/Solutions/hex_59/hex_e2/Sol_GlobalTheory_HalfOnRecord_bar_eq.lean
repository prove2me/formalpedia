-- Prove2me | solution 1 for GlobalTheory.HalfOnRecord.bar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:31:43.441254+00:00
-- url     : https://prove2.me/submissions/f668f006-b073-4437-bf1a-6822d2be831d

import Mathlib
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankOneBaseWeightEqCmTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HalfOnRecord
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Pj.LPb Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.IndefR.FWT GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign GlobalTheory.HalfCompare GlobalTheory.CoverHalf
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Level)
open Formalism.L2.Host (PiBar)
variable {D : D7}
namespace GlobalTheory.HalfOnRecord
theorem _root_.solution (H : ModHost D) : (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = bH D :=
  RingHom.ext fun a => RingOfIntegers.ext (H.bar_eq a)
end GlobalTheory.HalfOnRecord
