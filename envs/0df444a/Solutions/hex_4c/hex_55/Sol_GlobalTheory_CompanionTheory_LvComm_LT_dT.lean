-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LvComm.LT_dT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:19.392599+00:00
-- url     : https://prove2.me/submissions/114da2c2-24fa-4e24-ae68-731d872f93d5

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Definitions.hex_30.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
import Theorems.hex_fe.hex_cd.Thm_GlobalTheory_CompanionTheory_LvComm_dT_pos
import Theorems.hex_69.hex_db.Thm_GlobalTheory_CompanionTheory_LvComm_dT_neg
import Theorems.hex_45.hex_69.Thm_GlobalTheory_CompanionTheory_LvChain_liftL_creL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open Formalism.REAL (GlRel)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvComm
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ}
namespace GlobalTheory.CompanionTheory.LvComm
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (a b a' b' : Fin n) (s : Bool) :
    Commute (LT E a b) (dT lev s a' b') := by
  by_cases h : tau lev a' b'
  · rw [dT_pos h]; exact liftL_creL _ _
  · rw [dT_neg h]; exact Commute.zero_right _
end GlobalTheory.CompanionTheory.LvComm
