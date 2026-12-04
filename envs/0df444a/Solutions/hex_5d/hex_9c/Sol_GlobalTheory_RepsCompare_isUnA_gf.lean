-- Prove2me | solution 1 for GlobalTheory.RepsCompare.isUnA_gf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:39:27.546345+00:00
-- url     : https://prove2.me/submissions/28e8fcda-3473-4e25-a049-65176c10c67a

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSplitPlaceOfSplitPl
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Theorems.hex_92.hex_4c.Thm_Formalism_L2_Col_mem_UJ_iff
import Theorems.hex_4e.hex_c4.Thm_GlobalTheory_Member_RatElt_mem_UJ_iff
import Theorems.hex_d3.hex_51.Thm_GlobalTheory_UnRep_SplitRep_hermA_eq
import Theorems.hex_9c.hex_02.Thm_GlobalTheory_UnitarySplit_finHom_mem
import Theorems.hex_43.hex_ea.Thm_GlobalTheory_UnitarySplit_hermA_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
open GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.FullReps GlobalTheory.Member
variable {D : D7}
namespace GlobalTheory.RepsCompare
theorem _root_.solution (V : HSp D) (g : Bridge.Gf V) : IsUnA (cF D) V.gramᵀ g.1.1 := by
  obtain ⟨_, g, rfl⟩ := g
  intro x y
  rw [GlobalTheory.UnitarySplit.hermA_eq, GlobalTheory.UnitarySplit.hermA_eq]
  exact (RatElt.mem_UJ_iff _ _ _).1 (GlobalTheory.UnitarySplit.finHom_mem V g) y x
end GlobalTheory.RepsCompare
