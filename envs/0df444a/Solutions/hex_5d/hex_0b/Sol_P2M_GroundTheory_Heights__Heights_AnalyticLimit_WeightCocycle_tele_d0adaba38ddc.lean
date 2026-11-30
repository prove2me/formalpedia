-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tele_d0adaba38ddc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:12.905539+00:00
-- url     : https://prove2.me/submissions/9b439e03-6ebd-4a8a-9748-65c75006d739

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_f6.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_perm_56f302fe2d48
import Theorems.hex_7f.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_replicate_7a8c2ea6ce9b
import Theorems.hex_74.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_pot_append_8d2a0402b9e6
import Theorems.hex_50.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_cons_split_4fa0e7be63b6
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
variable [CompactSpace X] [T2Space X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution {e : ℕ} (A : FinHolAtlas (e + 1) X) {a q : LocPot X} {v : X → ℝ}
    (ha : IsPotential A a) (hq : IsPotential A q) (hv : A.Smooth v)
    (hqv : ∀ z y, q.φ z y = a.φ z y + v y) (P : List (LocPot X)) (hP : ∀ x ∈ P, IsPotential A x)
    (m : ℕ) (hm : P.length + m = e + 1) (g : X → ℝ) (hg : Continuous g) :
    mInt A (tupleOfList (e + 1) (P ++ List.replicate m q)) g =
      mInt A (tupleOfList (e + 1) (P ++ List.replicate m a)) g +
        ∑ j ∈ range m, mInt A (tupleOfList (e + 1)
          (LocPot.ofFun v :: (P ++ List.replicate j q ++ List.replicate (m - 1 - j) a))) g := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun j =>
      mInt A (tupleOfList (e + 1) (P ++ List.replicate j q ++ List.replicate (m - j) a)) g := ⟨_, rfl⟩
  have step : ∀ j ∈ range m, f (j + 1) - f j = mInt A (tupleOfList (e + 1)
      (LocPot.ofFun v :: (P ++ List.replicate j q ++ List.replicate (m - 1 - j) a))) g := by
    intro j hj
    rw [mem_range] at hj
    have hR : ∀ x ∈ P ++ List.replicate j q ++ List.replicate (m - 1 - j) a, IsPotential A x :=
      pot_append A (pot_append A hP (pot_replicate A hq j)) (pot_replicate A ha _)
    have hRl : (P ++ List.replicate j q ++ List.replicate (m - 1 - j) a).length = e := by
      simp only [List.length_append, List.length_replicate]
      omega
    have e1 : f (j + 1) = mInt A (tupleOfList (e + 1)
        (q :: (P ++ List.replicate j q ++ List.replicate (m - 1 - j) a))) g := by
      have hl : P ++ List.replicate (j + 1) q ++ List.replicate (m - (j + 1)) a =
          (P ++ List.replicate j q) ++ q :: List.replicate (m - 1 - j) a := by
        rw [List.replicate_succ', show m - (j + 1) = m - 1 - j by omega]
        simp
      simp only [hf]
      rw [hl]
      exact mInt_perm A List.perm_middle.symm (by
        simp only [List.length_cons, List.length_append, List.length_replicate]; omega) g
    have e2 : f j = mInt A (tupleOfList (e + 1)
        (a :: (P ++ List.replicate j q ++ List.replicate (m - 1 - j) a))) g := by
      have hl : P ++ List.replicate j q ++ List.replicate (m - j) a =
          (P ++ List.replicate j q) ++ a :: List.replicate (m - 1 - j) a := by
        rw [show m - j = m - 1 - j + 1 by omega, List.replicate_succ]
      simp only [hf]
      rw [hl]
      exact mInt_perm A List.perm_middle.symm (by
        simp only [List.length_cons, List.length_append, List.length_replicate]; omega) g
    rw [e1, e2, mInt_cons_split A ha hv hqv _ hR g hg]
    ring
  rw [← Finset.sum_congr rfl step, Finset.sum_range_sub]
  have hfm : f m = mInt A (tupleOfList (e + 1) (P ++ List.replicate m q)) g := by
    simp [hf]
  have hf0 : f 0 = mInt A (tupleOfList (e + 1) (P ++ List.replicate m a)) g := by
    simp [hf]
  rw [hfm, hf0]
  ring
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
