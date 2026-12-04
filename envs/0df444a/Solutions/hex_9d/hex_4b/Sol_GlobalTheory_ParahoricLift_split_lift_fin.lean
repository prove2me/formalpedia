-- Prove2me | solution 1 for GlobalTheory.ParahoricLift.split_lift_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:05.495896+00:00
-- url     : https://prove2.me/submissions/965f4f5e-0744-4c36-8257-23d11d5fbaac

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Theorems.hex_95.hex_a3.Thm_GlobalTheory_ParahoricLift_part_map
import Theorems.hex_31.hex_e4.Thm_GlobalTheory_ParahoricLift_part_lift
import Theorems.hex_53.hex_71.Thm_GlobalTheory_LevSplit_swp_bij
import Theorems.hex_d5.hex_86.Thm_GlobalTheory_SplitLift_split_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
open GlobalTheory.LevSplit Formalism.L2.NTheta
variable {D : D7}
namespace GlobalTheory.ParahoricLift
theorem _root_.solution (V : HSp D) {e : Formalism.L2.Theta.AE D} (he : IsSplitIdem D e)
    (m m' : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D))
    (h : finSw D e • (m * m') = finSw D e • (1 : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D))) :
    ∃ g : GA D V, Formalism.L2.Theta.SuppAt e V g ∧ finSw D e • (finE V g).1 = finSw D e • m := by
  obtain ⟨M, M', hM, hMM⟩ := part_lift (swapAE D) (swp_bij (F := D.host.F) (E := D.host.E)) (finPart D e) m m' h
  obtain ⟨g, h1, h2⟩ := GlobalTheory.SplitLift.split_lift V e he M M' hMM
  refine ⟨g, h1, ?_⟩
  rw [← hM]
  exact part_map (swapAE D) _ _ _ h2
end GlobalTheory.ParahoricLift
