-- Prove2me | solution 1 for PaperI.split_main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:04:13.152246+00:00
-- url     : https://prove2.me/submissions/12c6034d-65a4-45a1-b364-173c52dc8f4a

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_87.hex_10.Thm_PaperI_Split_ofEquiv_n_eq
public import Theorems.hex_27.hex_7f.Thm_PaperI_Split_ofEquiv_Phi_eq
public import Theorems.hex_92.hex_91.Thm_PaperI_SplitPartition_exists_equiv
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
public import Theorems.hex_da.hex_f6.Thm_PaperI_Split_n_eq
public import Theorems.hex_30.hex_8c.Thm_PaperI_Split_paperI_main_sharp
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
namespace PaperI
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsSplit G) :
    (G.edgeFinset.card : ℝ) - 2 * fracPackingNumber G ≤
      (Fintype.card V : ℝ) ^ 2 / 6 + (Fintype.card V : ℝ) / 2 := by
  obtain ⟨P⟩ := hG
  obtain ⟨p, m, E, hEc, hEi⟩ := P.exists_equiv
  have hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)) := fun i j hij =>
    P.isClique (hEc i) (hEc j) (fun h => hij (by simpa using E.injective h))
  have hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)) := fun a b hab =>
    P.isIndepSet (hEi a) (hEi b) hab.ne hab
  have h := Split.paperI_main_sharp (Split.ofEquiv G E)
  rwa [Split.ofEquiv.Phi_eq hcl hind, Split.ofEquiv.n_eq] at h
end PaperI
