-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_perm_bfd4124950ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:51.40114+00:00
-- url     : https://prove2.me/submissions/bfda8c8f-db9a-412f-8381-67ed814a1450

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution {L L' : List (LocPot X)} (h : L.Perm L') :
    ∀ n, L.length = n → ∃ σ : Equiv.Perm (Fin n), tupleOfList n L' = tupleOfList n L ∘ σ := by
  induction h with
  | nil => intro n _; exact ⟨1, rfl⟩
  | cons x h ih =>
    intro n hn
    simp only [List.length_cons] at hn
    subst hn
    obtain ⟨σ, hσ⟩ := ih _ rfl
    refine ⟨Equiv.Perm.decomposeFin.symm (0, σ), ?_⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [tupleOfList]
    · have := congrFun hσ i
      simp only [tupleOfList, Function.comp_apply] at this
      rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
        Equiv.refl_apply]
      simp only [tupleOfList, Fin.val_succ, List.getD_cons_succ]
      exact this
  | swap x y l =>
    intro n hn
    simp only [List.length_cons] at hn
    subst hn
    refine ⟨Equiv.swap 0 1, ?_⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [tupleOfList]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [tupleOfList]
      · have h0 : (i.succ.succ : Fin (l.length + 1 + 1)) ≠ 0 := Fin.succ_ne_zero _
        have h1 : (i.succ.succ : Fin (l.length + 1 + 1)) ≠ 1 := Fin.succ_succ_ne_one _
        simp [tupleOfList, Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans h₁ _ ih₁ ih₂ =>
    intro n hn
    obtain ⟨σ₁, e₁⟩ := ih₁ n hn
    obtain ⟨σ₂, e₂⟩ := ih₂ n (h₁.length_eq ▸ hn)
    exact ⟨σ₁ * σ₂, by rw [e₂, e₁]; rfl⟩
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
