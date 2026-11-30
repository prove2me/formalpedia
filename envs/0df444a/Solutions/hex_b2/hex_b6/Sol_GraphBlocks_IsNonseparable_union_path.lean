-- Prove2me | solution 1 for GraphBlocks.IsNonseparable.union_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:04:19.725136+00:00
-- url     : https://prove2.me/submissions/6f6a87f1-b39a-4f37-9f71-76e36830f015

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_6e.hex_db.Thm_GraphBlocks_rtg_of_walk
public import Theorems.hex_31.hex_d4.Thm_GraphBlocks_path_reach
public import Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff
public import Theorems.hex_9f.hex_f8.Thm_GraphBlocks_IsNonseparable_sconn
public import Theorems.hex_cb.hex_c7.Thm_GraphBlocks_IsNonseparable_sconn_diff
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_68.hex_f9.Thm_ErdosRubinTaylor_rtg_mem
public import Theorems.hex_dc.hex_e5.Thm_ErdosRubinTaylor_rtg_mono
public import Theorems.hex_46.hex_3a.Thm_ErdosRubinTaylor_rtg_symm
public import Theorems.hex_0a.hex_e9.Thm_ErdosRubinTaylor_sconn_of_hub


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
namespace IsNonseparable
theorem _root_.solution [Finite V] {S : Set V} (hS : IsNonseparable G S) {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (p : G.Walk a b) (hp : p.IsPath) :
    IsNonseparable G (S ∪ {z | z ∈ p.support}) := by
  have hdiff : ∀ x, SConn G ((S ∪ {z | z ∈ p.support}) \ {x}) := by
    intro x
    have hne : (S \ {x}).Nonempty := by
      by_cases hax : a = x
      · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨z, hz⟩ := hne
    have hSx := hS.sconn_diff x ⟨z, hz⟩
    have hsub : S \ {x} ⊆ (S ∪ {z | z ∈ p.support}) \ {x} :=
      Set.sdiff_subset_sdiff_left Set.subset_union_left
    refine sconn_of_hub (hsub hz) fun v hv => ?_
    rcases hv.1 with hvS | hvp
    · exact rtg_mono hsub (hSx.rtg hz ⟨hvS, hv.2⟩)
    · have hU : ∀ w ∈ p.support, w ≠ x → w ∈ (S ∪ {z | z ∈ p.support}) \ {x} :=
        fun w hw hwx => ⟨Or.inr hw, hwx⟩
      have hend : ∀ e ∈ S, Relation.ReflTransGen
          (adjIn G ((S ∪ {z | z ∈ p.support}) \ {x})) v e →
          Relation.ReflTransGen (adjIn G ((S ∪ {z | z ∈ p.support}) \ {x})) z v := by
        intro e he hve
        have heU := rtg_mem hve hv
        exact (rtg_mono hsub (hSx.rtg hz ⟨he, heU.2⟩)).trans (rtg_symm hve)
      rcases path_reach x p hp hU v hvp hv.2 with h1 | h1
      · exact hend a ha h1
      · exact hend b hb h1
  rw [isNonseparable_iff]
  refine ⟨sconn_of_hub (Or.inl ha) fun v hv => ?_, fun x _ _ => hdiff x⟩
  rcases hv with hvS | hvp
  · exact rtg_mono Set.subset_union_left (hS.sconn.rtg ha hvS)
  · exact (rtg_mono Set.subset_union_left (hS.sconn.rtg ha hb)).trans
      (rtg_symm (rtg_of_walk p (fun w hw => Or.inr hw) v hvp))
end IsNonseparable
end GraphBlocks
