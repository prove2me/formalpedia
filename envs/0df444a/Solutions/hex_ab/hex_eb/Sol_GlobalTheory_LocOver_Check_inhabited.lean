-- Prove2me | solution 1 for GlobalTheory.LocOver.Check.inhabited
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:54.006096+00:00
-- url     : https://prove2.me/submissions/cbc240bd-1126-4b3e-acc5-04b17cb03111

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_07.hex_41.Def_Development_AbelianVarietyTheory_Counterexamples_TransversalityLocal_FramePairFixatorUnitaryAndFixesFrame
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OverOfIsTermOver
import Theorems.hex_f7.hex_97.Thm_GlobalTheory_LocOver_Check_NU_eq_NSet
import Theorems.hex_2c.hex_ea.Thm_GlobalTheory_LocOver_Check_NU_zero
import Theorems.hex_bb.hex_79.Thm_GlobalTheory_LocOver_Check_norms_of_over
import Theorems.hex_39.hex_60.Thm_GlobalTheory_LocOver_Check_over_move_iff
import Theorems.hex_02.hex_cb.Thm_GlobalTheory_LocOver_Check_over_of_isTermOver
import Theorems.hex_8b.hex_1f.Thm_GlobalTheory_NonGenericLocalCheck_isTermOver
import Theorems.hex_31.hex_66.Thm_GlobalTheory_NonGenericLocalCheck_relG
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
namespace GlobalTheory.NonGenericLocalCheck
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E}
section Model
variable (M) (m : ℕ)
end Model
end GlobalTheory.NonGenericLocalCheck
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.NonGenericLocalCheck
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {r : ℕ}
theorem solution (M : Model F E) (hM : M.OK) (m : ℕ) :
    (pair M m).RelG (theta M) ∧ Over (pair M m) (datum M m) (move (LinearEquiv.neg E) (term M m)) ∧
      (∀ d, ¬ IsTermOver (pair M m) d (move (LinearEquiv.neg E) (term M m))) ∧
      ∀ d, ¬ Over (pair M m) d { term M m with T := 0 } := by
  haveI := hM.char0
  haveI : Nontrivial E := by
    have := M.L.rank
    exact Module.nontrivial_of_finrank_pos (R := F) (by omega)
  refine ⟨relG M m, (over_move_iff _ _ _ _ fun x y => ?_).2 (over_of_isTermOver _ _ _ (isTermOver M m)), ?_, ?_⟩
  · simp [NonGenericLocalCheck.stdH]
  · rintro d ⟨-, -, ⟨n, hn, hf, -⟩, -⟩
    have hN : (pair M m).A.N = ⊥ := by
      unfold FrameD.N
      rw [← NU_eq_NSet, NU_zero]; simp
    rw [hN, Subgroup.mem_bot] at hn
    subst hn
    have h0 := congrFun (congrFun hf 0) 0
    simp [move, term, pair, GlobalTheory.NonGenericLocalCheck.frame, vec_zero] at h0
    have h2 : algebraMap F E 2 = 0 := by
      rw [map_ofNat]; linear_combination -h0
    exact ((two_ne_zero' F).isUnit.map (algebraMap F E)).ne_zero h2
  · intro d h
    have := (norms_of_over h).1
    simp [pair, GlobalTheory.NonGenericLocalCheck.frame] at this
