-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LvComm.sum_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:13.999465+00:00
-- url     : https://prove2.me/submissions/b51d1e87-2322-4828-9f52-10719409fce5

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Definitions.hex_30.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
import Theorems.hex_79.hex_dd.Thm_P2M_GlobalTheory_CompanionTheory_LvComm_sum_pos__c09711a3d05d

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
namespace GlobalTheory.CompanionTheory.LvComm
theorem _root_.solution {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Bool → Fin n → Fin n → M)
    (h : ∀ s a b, ¬a < b → F s a b = 0) :
    ∑ l : Lt n, F l.1 l.2.1.1 l.2.1.2 = ∑ s, ∑ a, ∑ b, F s a b := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun s _ => (sum_pos' (F s) (h s)).symm
end GlobalTheory.CompanionTheory.LvComm
