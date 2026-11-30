-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InjRL.bdL_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:26:21.97577+00:00
-- url     : https://prove2.me/submissions/819659a1-3f1b-44eb-bc1f-9bc33717d672

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
import Theorems.hex_e0.hex_23.Thm_GlobalTheory_CompanionTheory_InjRL_bdL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.InjRL
theorem _root_.solution (S : Lt n → Prop) (E1 E2 : Fin n → Fin n → Module.End ℂ V) (x : Cq n V) (A : Finset (Lt n))
    (h : bdL S E1 E2 x A ≠ 0) :
    (∃ l, S l ∧ annL l x A ≠ 0) ∨ ∃ l m k, TriL S l m k ∧ creL k (annL m (annL l x)) A ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  apply h
  rw [bdL_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · refine fun l _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h2
    · exact hc.2 l m k h2
    · rfl
  · intro l _
    split_ifs with h2
    · rw [hc.1 l h2, map_zero]
    · rfl
end GlobalTheory.CompanionTheory.InjRL
