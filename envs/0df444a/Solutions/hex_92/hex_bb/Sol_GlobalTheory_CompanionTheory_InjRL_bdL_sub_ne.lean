-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InjRL.bdL_sub_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:26:34.110463+00:00
-- url     : https://prove2.me/submissions/e795727c-6b62-4bbe-bae9-7567eec40fbf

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
theorem _root_.solution {S S' : Lt n → Prop} (h0 : ∀ l, S' l → S l) (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    (x : Cq n V) (A : Finset (Lt n)) (h : bdL S E1 E2 x A ≠ bdL S' E1 E2 x A) :
    (∃ l, S l ∧ ¬S' l ∧ annL l x A ≠ 0) ∨
      ∃ l m k, TriL S l m k ∧ ¬(S' l ∧ S' m) ∧ creL k (annL m (annL l x)) A ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  apply h
  rw [bdL_apply, bdL_apply]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h1 : S' l
    · rw [if_pos h1, if_pos (h0 _ h1)]
    · rw [if_neg h1]
      split_ifs with h2
      · rw [hc.1 l h2 h1, map_zero]
      · rfl
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : TriL S' l m k
    · rw [if_pos h1, if_pos ⟨h0 _ h1.1, h0 _ h1.2.1, h1.2.2⟩]
    · rw [if_neg h1]
      split_ifs with h2
      · exact hc.2 l m k h2 fun a b => h1 ⟨a, b, h2.2.2⟩
      · rfl
end GlobalTheory.CompanionTheory.InjRL
