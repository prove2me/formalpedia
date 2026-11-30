-- Prove2me | solution 1 for NUS.ForestPivotPlan.contractedBlocks_mass_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:44.204071+00:00
-- url     : https://prove2.me/submissions/4ed31fa5-0f2c-4073-b3f8-4a4a0c92cc18

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_8a.hex_89.Thm_NUS_LiveBlocks_disjoint
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R) :
    plan.contractedBlocks.mass ≤ st.blocks.mass := by
  classical
  have hnewdisj : (↑(Finset.univ : Finset plan.Roots) : Set plan.Roots).PairwiseDisjoint
      plan.contractedBlocks.block := by
    intro i hi j hj hij
    exact plan.contractedBlocks.disjoint hij
  have holddisj : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint
      st.blocks.block := by
    intro i hi j hj hij
    exact st.blocks.disjoint hij
  have hsub : Finset.univ.biUnion plan.contractedBlocks.block ⊆
      Finset.univ.biUnion st.blocks.block := by
    intro a ha
    obtain ⟨w, hw, haw⟩ := Finset.mem_biUnion.mp ha
    have hterm := (Finset.mem_filter.mp haw).2
    cases howner : st.blocks.owner a with
    | none =>
        simp [howner] at hterm
    | some v =>
        apply Finset.mem_biUnion.mpr
        refine ⟨v, Finset.mem_univ _, ?_⟩
        exact (st.blocks.mem_block_iff a v).mpr howner
  calc
    plan.contractedBlocks.mass =
        (Finset.univ.biUnion plan.contractedBlocks.block).card :=
      (Finset.card_biUnion hnewdisj).symm
    _ ≤ (Finset.univ.biUnion st.blocks.block).card := Finset.card_le_card hsub
    _ = st.blocks.mass := Finset.card_biUnion holddisj
end NUS.ForestPivotPlan
