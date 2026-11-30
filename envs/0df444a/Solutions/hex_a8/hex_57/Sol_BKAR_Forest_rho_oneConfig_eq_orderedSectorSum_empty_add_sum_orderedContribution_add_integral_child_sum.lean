-- Prove2me | solution 1 for BKAR.Forest.rho_oneConfig_eq_orderedSectorSum_empty_add_sum_orderedContribution_add_integral_child_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:52:22.70504+00:00
-- url     : https://prove2.me/submissions/edcaf6c2-aaaa-4b44-8be1-2a4e43fced18

import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Definitions.hex_20.hex_d4.Def_BKAR_OrderedAssembly_AllBranchesRegrouping
import Theorems.hex_32.hex_5c.Thm_BKAR_Forest_integral_allBranchesBoundaryExpansion_empty_child_eq_orderedContribution_add_integral_sum
import Theorems.hex_d3.hex_a8.Thm_BKAR_EdgePath_IsSimplePath_reverse
import Theorems.hex_ec.hex_85.Thm_BKAR_Forest_rho_oneConfig_eq_orderedSectorSum_empty_add_sum_allBranchesBoundaryExpansion


set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution
    (choices : ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hanalytic :
      allBranchesAnalytic choices (Forest.empty V).activeEdges.card
        (Forest.empty V) [] [] 1 ρ)
    (hstd :
      ∀ e : {e // e ∈ (Forest.empty V).activeEdges},
        IntervalIntegrable
          (fun t : ℝ =>
            mixedPartialList [e.val].reverse ρ
              ((choices (Forest.empty V) e).forest.standardInterp
                ((choices (Forest.empty V) e).forest.paramsOfOrder
                  [e.val] [t])))
          MeasureTheory.volume 0 1)
    (hrec :
      ∀ e : {e // e ∈ (Forest.empty V).activeEdges},
        IntervalIntegrable
          (fun t : ℝ =>
            Finset.sum (choices (Forest.empty V) e).forest.activeEdges.attach
              (fun e' => ∫ s in 0..t,
                allBranchesBoundaryExpansion choices
                  (choices ((choices (Forest.empty V) e).forest) e').forest.activeEdges.card
                  (choices ((choices (Forest.empty V) e).forest) e').forest
                  ([e.val] ++ [e'.val]) ([t] ++ [s]) s ρ))
          MeasureTheory.volume 0 1) :
    ρ oneConfig =
      (Forest.empty V).orderedSectorSum ρ +
        Finset.sum (Forest.empty V).activeEdges.attach
          (fun e =>
            (choices (Forest.empty V) e).forest.orderedContribution
              [e.val] ρ +
            ∫ t in 0..(1 : ℝ),
              Finset.sum (choices (Forest.empty V) e).forest.activeEdges.attach
                (fun e' => ∫ s in 0..t,
                  allBranchesBoundaryExpansion choices
                    (choices ((choices (Forest.empty V) e).forest) e').forest.activeEdges.card
                    (choices ((choices (Forest.empty V) e).forest) e').forest
                    ([e.val] ++ [e'.val]) ([t] ++ [s]) s ρ)) := by
  rw [rho_oneConfig_eq_orderedSectorSum_empty_add_sum_allBranchesBoundaryExpansion
    choices ρ hanalytic]
  apply congrArg
    (fun r => (Forest.empty V).orderedSectorSum ρ + r)
  apply Finset.sum_congr rfl
  intro e _
  exact
    integral_allBranchesBoundaryExpansion_empty_child_eq_orderedContribution_add_integral_sum
      choices e ρ (hstd e) (hrec e)
end BKAR.Forest
