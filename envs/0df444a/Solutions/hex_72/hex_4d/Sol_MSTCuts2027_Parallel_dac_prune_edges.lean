-- Prove2me | solution 1 for MSTCuts2027.Parallel.dac_prune_edges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:20:14.69155+00:00
-- url     : https://prove2.me/submissions/02c530a2-2127-42fd-926f-9b1874fa9796

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_e5.hex_11.Thm_MSTCuts2027_Parallel_Impl_prune_one_spec
import Theorems.hex_c9.hex_63.Thm_MSTCuts2027_Parallel_Impl_tree_root_proxy

open MSTCuts2027.Parallel

theorem solution :
    ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
      ∀ (P : Oracle ℝ n) (σ : Store ℝ) (l : ℕ) (L : List (Fin n)) (x : Fin n),
        IsReady n σ → L ≠ [] → OrdOK σ l L → TableOK F σ L.toFinset → x ∉ L →
        ∃ o : Outcome ℝ,
          Halts (machine P) algorithms Prog.pPruneOne
            [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ)] σ o ∧
          o.work ≤ c * L.length ∧ o.depth ≤ c * (Nat.clog 2 L.length + 1) ∧
          o.store.mem (roundsAddr n x l) = (Nat.clog 2 L.length : ℤ) ∧
          IsRecursionTree o.store.mem x l L ∧
          ∃ a : Fin n, rootValue n o.store.mem x l = ((a : ℕ) : ℤ) ∧
            IsProxyEdge F x L.toFinset (storedCover σ L.toFinset) a := by
  obtain ⟨c, hc⟩ := Impl.prune_one_spec
  refine ⟨c, ?_⟩
  intro n F hF P σ l L x hR hne hO hTab hx
  have hptr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n := by
    intro u hu v hv huv
    obtain ⟨p, h1, h2, h3, -⟩ := hTab u (by simpa using hu) v (by simpa using hv) huv
    exact ⟨p, h1, h2, h3⟩
  obtain ⟨o, hH, htree, hrounds, hwr, -, hwork, hdepth⟩ := hc n P σ x l L hR hne hO hx hptr
  have hl : l < n := by
    have := hO.2.1
    have : 0 < L.length := List.length_pos_iff.2 hne
    omega
  -- cells below the trees and inside the cut store are not written
  have hnotw : ∀ a, (a < treeBase n ∨ (cutBase n ≤ a ∧ a < roundsBase n)) →
      Loc.word a ∉ o.writes := by
    intro a ha hw
    rcases hwr _ hw with ⟨j, hj, i, hi, he⟩ | he
    · injection he with he
      have h1 := treeAddr_ge (n := n) (x : ℕ) l j i
      have h2 := treeAddr_lt (n := n) x.isLt hl hj hi
      have h3 := treeBase_le_cutBase (n := n)
      omega
    · injection he with he
      have := roundsAddr_ge (n := n) (x : ℕ) l
      have h3 := treeBase_le_cutBase (n := n)
      have h4 := cutBase_le_roundsBase (n := n)
      omega
  have hmem : ∀ a, (a < treeBase n ∨ (cutBase n ≤ a ∧ a < roundsBase n)) →
      o.store.mem a = σ.mem a := fun a ha => hH.frame_mem (hnotw a ha)
  have hrmem : ∀ a, o.store.rmem a = σ.rmem a := by
    intro a
    apply hH.frame_rmem
    intro h
    rcases hwr _ h with ⟨_, _, _, _, he⟩ | he <;> cases he
  have htabA : ∀ u v : Fin n, tableAddr n u v < treeBase n := fun u v =>
    lt_of_lt_of_le (tableAddr_lt u.isLt v.isLt) table_lt_treeBase
  have hcut : ∀ p : ℕ, cutBase n ≤ p → p + n ≤ roundsBase n →
      cutAt n o.store.mem p = cutAt n σ.mem p := fun p h2 h3 =>
    cutAt_congr (fun w hw => hmem _ (Or.inr ⟨by omega, by omega⟩))
  have hTab' : TableOK F o.store L.toFinset := by
    intro u hu v hv huv
    obtain ⟨p, h1, h2, h3, h4, h5⟩ := hTab u hu v hv huv
    refine ⟨p, by rw [hmem _ (Or.inl (htabA u v))]; exact h1, h2, h3, ?_, by rw [hrmem]; exact h5⟩
    rw [hcut p h2 h3]; exact h4
  have hcov : storedCover o.store L.toFinset = storedCover σ L.toFinset := by
    ext C
    simp only [storedCover, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, v, hv, huv, p, h1, rfl⟩
      obtain ⟨p', h1', h2', h3', -⟩ := hTab u hu v hv huv
      rw [hmem _ (Or.inl (htabA u v)), h1'] at h1
      have hp : p' = p := by exact_mod_cast h1
      subst hp
      exact ⟨u, hu, v, hv, huv, p', h1', hcut p' h2' h3'⟩
    · rintro ⟨u, hu, v, hv, huv, p, h1, rfl⟩
      obtain ⟨p', h1', h2', h3', -⟩ := hTab u hu v hv huv
      rw [h1'] at h1
      have hp : p' = p := by exact_mod_cast h1
      subst hp
      exact ⟨u, hu, v, hv, huv, p', by rw [hmem _ (Or.inl (htabA u v))]; exact h1',
        (hcut p' h2' h3').symm⟩
  have hs : 1 ≤ L.length := List.length_pos_iff.2 hne
  obtain ⟨w, -, hw⟩ := tree_entry_mem htree le_rfl (j := Nat.clog 2 L.length) (i := 0) le_rfl
    (by rw [roundSize_clog hs]; omega)
  refine ⟨o, hH, hwork, hdepth, hrounds, htree, w, ?_, ?_⟩
  · unfold rootValue
    rw [hrounds, Int.toNat_natCast]
    exact hw
  · rw [← hcov]
    exact Impl.tree_root_proxy n F hF o.store x l L w hne hO.1 hx htree hTab' hw
