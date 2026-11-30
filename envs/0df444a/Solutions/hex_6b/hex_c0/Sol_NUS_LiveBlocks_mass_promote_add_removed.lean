-- Prove2me | solution 1 for NUS.LiveBlocks.mass_promote_add_removed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:24:09.025709+00:00
-- url     : https://prove2.me/submissions/5791975d-345a-432f-bb25-f0074bc6d974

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
namespace NUS
namespace LiveBlocks
theorem _root_.solution {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (T : Finset V) :
    (B.promote T).mass + ∑ v ∈ T, (B.block v).card = B.mass := by
  classical
  let U := Finset.univ.filter fun v : V => v ∉ T
  have hnewdisj : (↑(Finset.univ : Finset {v : V // v ∉ T}) :
      Set {v : V // v ∉ T}).PairwiseDisjoint (B.promote T).block := by
    intro i hi j hj hij
    exact (B.promote T).disjoint hij
  have hUdisj : (↑U : Set V).PairwiseDisjoint B.block := by
    intro i hi j hj hij
    exact B.disjoint hij
  have hunion : Finset.univ.biUnion (B.promote T).block = U.biUnion B.block := by
    ext a
    constructor
    · intro ha
      obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp ha
      apply Finset.mem_biUnion.mpr
      exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, hav⟩
    · intro ha
      obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp ha
      have hvT := (Finset.mem_filter.mp hv).2
      apply Finset.mem_biUnion.mpr
      exact ⟨⟨v, hvT⟩, Finset.mem_univ _, hav⟩
  have hmass : (B.promote T).mass = ∑ v ∈ U, (B.block v).card := by
    calc
      (B.promote T).mass =
          (Finset.univ.biUnion (B.promote T).block).card :=
        (Finset.card_biUnion hnewdisj).symm
      _ = (U.biUnion B.block).card := congrArg Finset.card hunion
      _ = ∑ v ∈ U, (B.block v).card := Finset.card_biUnion hUdisj
  rw [hmass]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : V => v ∈ T) (fun v => (B.block v).card)
  have hT : Finset.univ.filter (fun v : V => v ∈ T) = T := by ext v; simp
  have hU : Finset.univ.filter (fun v : V => ¬v ∈ T) = U := by ext v; simp [U]
  rw [hT, hU] at hpart
  simpa [LiveBlocks.mass, add_comm] using hpart
end LiveBlocks
end NUS
