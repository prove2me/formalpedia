-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.hkey_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:25:59.900863+00:00
-- url     : https://prove2.me/submissions/81288cac-692c-4055-8305-12b5bd274603

module
public import Definitions.hex_b3.hex_bd.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CancellationConfigs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_be.hex_aa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_24.hex_2a.Thm_LeanPool_DrossFractionalTriangleDecomposition_cancellationConfigs_swap_mem
public import Theorems.hex_f5.hex_65.Thm_LeanPool_DrossFractionalTriangleDecomposition_tri_eq_edge_union
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (e : Sym2 V) :
    (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
      (∑ e'' ∈ (triEdges t).erase e, ∑ e' : Sym2 V,
        if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
          F.f (Ghat.edge e'') (Ghat.edge e') else 0) else 0) = 0 := by
  classical
  let Cfg := cancellationConfigs G e
  have hflat :
      (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
        (∑ e'' ∈ (triEdges t).erase e, ∑ e' : Sym2 V,
          if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
            F.f (Ghat.edge e'') (Ghat.edge e') else 0) else 0) =
      ∑ p ∈ Cfg, F.f (Ghat.edge p.2.1) (Ghat.edge p.2.2) := by
    rw [show Cfg = cancellationConfigs G e from rfl, cancellationConfigs,
      Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_product]
    by_cases het : e ∈ triEdges t
    · rw [if_pos het]
      rw [show (∑ e'' : Sym2 V, ∑ e' : Sym2 V,
            if e ∈ triEdges t ∧ e'' ∈ (triEdges t).erase e ∧ K4pair G e'' e' ∧
                (∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'') then
              F.f (Ghat.edge e'') (Ghat.edge e') else 0) =
          ∑ e'' : Sym2 V, if e'' ∈ (triEdges t).erase e then
              (∑ e' : Sym2 V, if K4pair G e'' e' ∧
                  (∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'') then
                F.f (Ghat.edge e'') (Ghat.edge e') else 0) else 0 from ?_]
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
      · refine Finset.sum_congr rfl fun e'' _ => ?_
        by_cases hee : e'' ∈ (triEdges t).erase e
        · rw [if_pos hee]
          refine Finset.sum_congr rfl fun e' _ => ?_
          exact if_congr ⟨fun h => h.2.2, fun h => ⟨het, hee, h⟩⟩ rfl rfl
        · rw [if_neg hee]
          refine Finset.sum_eq_zero fun e' _ => ?_
          exact if_neg fun h => hee h.2.1
    · rw [if_neg het]
      refine (Finset.sum_eq_zero fun e'' _ => Finset.sum_eq_zero fun e' _ => ?_).symm
      exact if_neg fun h => het h.1
  rw [hflat]
  refine Finset.sum_involution
    (fun p _ => ((e.toFinset ∪ p.2.2.toFinset, p.2.2, p.2.1) :
      Finset V × Sym2 V × Sym2 V)) ?_ ?_ ?_ ?_
  · intro p _
    change F.f (Ghat.edge p.2.1) (Ghat.edge p.2.2) +
      F.f (Ghat.edge p.2.2) (Ghat.edge p.2.1) = 0
    rw [F.skew (Ghat.edge p.2.1) (Ghat.edge p.2.2)]
    ring
  · intro p _ hfp
    have hne : p.2.1 ≠ p.2.2 := by
      intro h
      apply hfp
      rw [h]
      have hs := F.skew (Ghat.edge p.2.2) (Ghat.edge p.2.2)
      linarith
    intro hcontra
    rw [Prod.ext_iff, Prod.ext_iff] at hcontra
    exact hne hcontra.2.1.symm
  · intro p hp
    exact cancellationConfigs_swap_mem G e p hp
  · intro p hp
    have hp' := hp
    simp only [Cfg, cancellationConfigs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hp'
    obtain ⟨htc, hetri, herase, _hk, _hap⟩ := hp'
    have hkey := tri_eq_edge_union G htc hetri herase
    apply Prod.ext
    · exact hkey
    · rfl
end LeanPool.DrossFractionalTriangleDecomposition
