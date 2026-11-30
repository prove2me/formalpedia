-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.rt_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:20.194528+00:00
-- url     : https://prove2.me/submissions/ad9ecc36-cfc6-471d-a72c-837a0129b251

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Theorems.hex_52.hex_83.Thm_GlobalTheory_CuspRep_RankOne_lie_rt
import Theorems.hex_d2.hex_68.Thm_GlobalTheory_CuspRep_RankOne_rt_rt
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.RankOne
theorem _root_.solution (h : GA E 1) (o : Op E 1) : Commute (rt E 1 h) (act o) := by
  cases o with
  | fin k => exact rt_rt _ _
  | cpt k => exact rt_rt _ _
  | lie X => exact lie_rt _ _
end GlobalTheory.CuspRep.RankOne
