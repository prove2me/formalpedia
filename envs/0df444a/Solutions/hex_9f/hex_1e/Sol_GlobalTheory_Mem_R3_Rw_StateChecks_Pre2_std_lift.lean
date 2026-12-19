-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.StateChecks.Pre2.std_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T06:44:40.539659+00:00
-- url     : https://prove2.me/submissions/895c08a5-b425-4aad-aa17-4b6482f617f8

import Mathlib
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinTypRepCast
import Definitions.hex_7b.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_IrrationalRotationBk
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimesOfLifts
import Theorems.hex_c9.hex_50.Thm_GlobalTheory_Mem_R3_Rw_StateChecks_Pre2_vStd
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3.Tr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.StateChecks
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Wt : Set B.places.Pl}
namespace GlobalTheory.Mem.R3.Rw.StateChecks
namespace Pre2
theorem _root_.solution (P : Pre2 K w) (i) : (Vc (w.st P.Z₀).toD7 i).rank = B.R.nV ∧ (Vc (w.st P.Z₀).toD7 i).gram = 1 ∧
    P.z.R.βV i = 1 :=
  ⟨(w.st P.Z₀).toD7.sp.V_rank _ (by omega) i.2, (Pre2.vStd P i).1, P.z.lev.beta.1 i⟩
end Pre2
end GlobalTheory.Mem.R3.Rw.StateChecks
