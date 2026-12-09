-- Prove2me | solution 1 for GlobalTheory.FinPtsGen.mem_of_level_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:03:35.92761+00:00
-- url     : https://prove2.me/submissions/2a473d66-45a0-442c-9704-5c92c37d3cf9

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
import Theorems.hex_d0.hex_6f.Thm_GlobalTheory_FinPtsGen_mem_of_suppSplit
import Theorems.hex_b5.hex_78.Thm_GlobalTheory_FinPtsGen_mem_GQ
import Theorems.hex_88.hex_55.Thm_GlobalTheory_FinPtsGen_mul_eq_pFin
import Theorems.hex_77.hex_83.Thm_GlobalTheory_UnRep_Space_exists_rep_suppSplit
import Theorems.hex_d0.hex_80.Thm_GlobalTheory_UnRep_exists_rep_suppSplit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinPtsGen
namespace GlobalTheory.FinPtsGen
theorem _root_.solution : ∀ {D : D7} (V : HSp D) (H : Subgroup (GA D V)) (N : ℕ), 0 < N → (∀ g ∈ GfC V, ∀ m : ℕ, 0 < m → g ^ m ∈ H → g ∈ H) →
    (∀ k ∈ GfC V, GlobalTheory.Member.FinCong V N k → k ∈ H) → (∀ e, IsSplitIdem D e → ∀ g, Formalism.L2.Theta.SuppAt e V g → g ∈ H) → ∀ g ∈ GfC V, g ∈ H := by
  intro D V H N hN hroot hcong hs g hg
  obtain ⟨γ, hγ, a, ha, h, hh, k, hk, e, hc, hsp⟩ := GlobalTheory.UnRep.Space.exists_rep_suppSplit D V N hN g
  have hga : γ * a ∈ GfC V := by
    have : γ * a = g * k⁻¹ * h⁻¹ := by rw [e]; group
    rw [this]
    exact mul_mem (mul_mem hg (inv_mem hk)) (inv_mem hh)
  rw [e, mul_eq_pFin ha hga]
  exact mul_mem (mul_mem (mem_GQ H hN hroot hcong hs γ hγ) (mem_of_suppSplit H hs hh hsp)) (hcong k hk hc)
end GlobalTheory.FinPtsGen
