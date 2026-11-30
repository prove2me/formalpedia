-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.example_negative_content_fails
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:34:09.145442+00:00
-- url     : https://prove2.me/submissions/da075f23-2791-4a4c-9dac-e6f12d5b7ef1

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_b1.hex_e0.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsWeightedConditional
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_1c.hex_f4.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsGlobalForm
import Definitions.hex_e0.hex_1a.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_AbsorbLocalConditions
import Definitions.hex_6b.hex_b5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ErrSum
import Definitions.hex_91.hex_8e.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_UnipotentNumeric
import Definitions.hex_59.hex_d9.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_AbsorbLocalConditionsOfExact
import Definitions.hex_b7.hex_35.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondComplementParameterBounds
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Theorems.hex_13.hex_90.Thm_Formalism_L2_Indef_Tree_example_ramification_zero
import Theorems.hex_dd.hex_a9.Thm_Formalism_L2_Indef_Tree_example_aE_at_three_eq_zero
import Theorems.hex_b5.hex_06.Thm_Formalism_L2_Indef_Tree_example_errOn_eq_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable (K)
variable {K} (v0 : InfinitePlace K) (Tw0 : Finset (HeightOneSpectrum (𝓞 K)))
variable (h3 : ∀ w ∈ Tw0, plc w = 3)
include h3
omit h3
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (w0 : HeightOneSpectrum (𝓞 K)) (h3w : plc w0 = 3) (E : ℝ) :
    ¬ LeafDepthGood (exampleConstants K v0 (-10) E) (exampleObject K v0 {w0}) ∧
    ¬ ({ exampleIndefiniteData K v0 {w0} 0 with err0 := (exampleObject K v0 {w0}).errOn } : IndefData (exampleDf K v0)).ON (exampleConstants K v0 (-10) E) := by
  have hY : ((plc w0 : ℕ) : ℝ) ≤ (exampleObject K v0 {w0}).Y := by
    rw [h3w]
    show ((3 : ℕ) : ℝ) ≤ 1 * 3
    norm_num
  have hF : (exampleConstants K v0 (-10) E).F0 w0 () = -10 := by
    show (if plc w0 = 3 then (-10 : ℝ) else 0) = -10
    rw [if_pos h3w]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hn : ¬ (plc w0 ∈ (exampleObject K v0 {w0}).sm ∨ plc w0 = (exampleObject K v0 {w0}).q1 ∨ plc w0 = (exampleObject K v0 {w0}).dd ∨
        plc w0 = (exampleObject K v0 {w0}).g1 ∨ plc w0 = (exampleObject K v0 {w0}).g2) := by
      rw [h3w]
      exact (by decide : ¬ ((3 : ℕ) ∈ ({2} : Finset ℕ) ∨ (3 : ℕ) = 11 ∨ (3 : ℕ) = 13 ∨ (3 : ℕ) = 5 ∨ (3 : ℕ) = 7))
    have h1 := ((h.2.2.2 w0 (Finset.mem_singleton_self w0) hn ()).1 hY).1
    rw [example_ramification_zero, h3w, example_aE_at_three_eq_zero, hF] at h1
    linarith
  · have h1 := h.1 w0 (Finset.mem_singleton_self w0)
    have he : (exampleObject K v0 {w0}).errOn w0 () = 2 := example_errOn_eq_two v0 {w0} w0 h3w ()
    have hI : ∀ w : HeightOneSpectrum (𝓞 K), (idx w (stdLat K 1) (matLat (1 : Matrix (Fin 1) (Fin 1) K) (stdLat K 1)) : ℝ) = 0 := by
      intro w
      rw [matLat_one']
      unfold idx Formalism.HermitianLatticesTheory.lidx
      simp
    change ∑ j : Unit, ((idx w0 (stdLat K 1) (matLat (1 : Matrix (Fin 1) (Fin 1) K) (stdLat K 1)) : ℝ) +
        (idx (conjPl w0) (stdLat K 1) (matLat (1 : Matrix (Fin 1) (Fin 1) K) (stdLat K 1)) : ℝ)) ≤
      (∑ j : Unit, (2 * ((ramw w0 : ℝ) * (exampleConstants K v0 (-10) E).F0 w0 j) + (ramw w0 : ℝ) * (exampleObject K v0 {w0}).errOn w0 j) +
        (ramw w0 : ℝ) * (2 / (plc w0 : ℝ) ^ 2)) * ((1 : ℕ) : ℝ) at h1
    simp only [Fintype.univ_unit, Finset.sum_singleton, hI, hF, he, h3w] at h1
    have hr := ramw_pos w0
    push_cast at h1
    nlinarith
end Formalism.L2.Indef.Tree
