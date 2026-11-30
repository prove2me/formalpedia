-- Prove2me | solution 1 for NUS.DepartingSystem.isolated_mem_easy_or_proper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:23.02096+00:00
-- url     : https://prove2.me/submissions/cd72d625-aefc-4bb4-bb8b-f9bf2b7ab488

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_08.hex_48.Thm_NUS_liveLabels_card_le_two
import Theorems.hex_91.hex_11.Thm_NUS_liveLabels_departing_ne
import Theorems.hex_bb.hex_2f.Thm_NUS_DepartingSystem_unitGraph_neighbor_label_of_mem_left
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
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (i : V) (hnd : ¬D.IsDirectAnchor i)
    (j : OtherLabel i) (hjiso : j.1 ∈ st.isolatedLive (8 * M)) :
    j ∈ D.easyLabels i ∨ j ∈ D.properLabels i := by
  classical
  let e : OrderedDistinct V := anchorPair i j
  let ν : Multiset V := D.liveType e
  have hcard : ν.card ≤ 2 := liveLabels_card_le_two st.blocks _
  have hne : ν ≠ {i, j.1} :=
    liveLabels_departing_ne st.blocks e.2 (D.leaves_rectangle e)
  have hni : i ∉ ν := by
    intro hi
    obtain ⟨y, hy⟩ := D.unitGraph_neighbor_label_of_mem_left st hM e hi
    have hiso : ∀ w, ¬(st.unitGraph (8 * M)).Adj (some j.1) w := by
      simpa [CompressionState.isolatedLive] using hjiso
    exact hiso y hy
  have hnj : j.1 ∉ ν := by
    intro hj
    apply hnd
    exact ⟨j, hj⟩
  by_cases hsmall : ν.card ≤ 1
  · left
    simp only [DepartingSystem.easyLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [e, ν] using (show IsEasyDeparture i j.1 ν from ⟨hni, hnj, hsmall⟩)
  · right
    have htwo : ν.card = 2 := by omega
    simp only [DepartingSystem.properLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [e, ν] using (show IsProperDeparture i j.1 ν from ⟨hni, hnj, htwo⟩)
end DepartingSystem
end NUS
