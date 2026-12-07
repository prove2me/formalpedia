-- Prove2me | solution 1 for GlobalTheory.ProjLift.projLiftExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:53.63623+00:00
-- url     : https://prove2.me/submissions/08376969-0016-4837-a933-f9e57c2b21e7

import Mathlib
import Definitions.hex_b3.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ProjectiveLiftExistence
import Definitions.hex_8e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelMultiplicityStableUnderActionStatement
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_7b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasTypeOfMemMult
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvIdempotentAct
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorLevelMultiplicitySpaceMemGoodRows
import Theorems.hex_91.hex_83.Thm_GlobalTheory_ProjLift_thDn_mem
import Theorems.hex_a2.hex_78.Thm_GlobalTheory_ProjLift_goodProjector_levelMultiplicitySpace_mem_goodRows
import Theorems.hex_0d.hex_82.Thm_GlobalTheory_ProjLift_heckeProjector_idempotent_compositeLift
import Theorems.hex_91.hex_72.Thm_Formalism_IndefR_Mult_mem_goodPart
import Theorems.hex_27.hex_be.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ProjectiveLiftExistence_exists_represents_iff
import Theorems.hex_8b.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ProjectiveLiftExistence_projLift_apply
import Theorems.hex_43.hex_d7.Thm_GlobalTheory_hasType_of_mem_mult


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField IsDedekindDomain
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ProjLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ProjLift
theorem _root_.solution (hA : ActPreservesMult) (hL : FiniteGroupLifts) : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence.ProjLiftExists := by
  intro D G _ _ Pl0 T A Ks _ _ _ R h hr hE t
  refine (GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence.exists_represents_iff hE t).2 fun x => ?_
  have h1 := thDn_mem R t x
  rw [GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence.projLift_apply]
  refine (mem_goodPart _ _ _ _ _ _).2 ⟨goodProjector_levelMultiplicitySpace_mem_goodRows R hA h1, fun v => ?_⟩
  exact heckeProjector_idempotent_compositeLift R hL h hr (GlobalTheory.hasType_of_mem_mult R.θ (R.MY 0) (R.βY 0) _ _ h1 v)
end GlobalTheory.ProjLift
