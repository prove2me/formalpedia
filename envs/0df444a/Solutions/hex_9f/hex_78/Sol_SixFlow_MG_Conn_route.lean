-- Prove2me | solution 1 for SixFlow.MG.Conn.route
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:18.320256+00:00
-- url     : https://prove2.me/submissions/8cc01211-40a6-4ca9-9de1-1174e89e46af

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_2d.hex_af.Thm_SixFlow_MG_ins_subset
public import Theorems.hex_f4.hex_4b.Thm_SixFlow_MG_bd_zero
public import Theorems.hex_b2.hex_8b.Thm_SixFlow_MG_bd_zsmul
public import Theorems.hex_e7.hex_ab.Thm_SixFlow_MG_bd_sum
public import Theorems.hex_48.hex_be.Thm_SixFlow_MG_walk_flow

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
namespace Conn
theorem _root_.solution {Q : Finset E} {W : Finset V} (hC : M.Conn Q W) (β : V → A)
    (hβ : ∀ v, v ∉ W → β v = 0) (hsum : ∑ v, β v = 0) :
    ∃ h : E → A, (∀ e, e ∉ Q → h e = 0) ∧ M.bd h = β := by
  rcases W.eq_empty_or_nonempty with hW | ⟨w₀, hw₀⟩
  · refine ⟨0, fun _ _ => rfl, ?_⟩
    rw [bd_zero]
    funext v
    rw [hβ v (by simp [hW])]
    rfl
  have hQ : Q ⊆ M.act := hC.1.trans (ins_subset W)
  have key : ∀ v ∈ W, ∃ h : E → ℤ, (∀ e, e ∉ Q → h e = 0) ∧
      ∀ u, M.bd h u = (if u = w₀ then 1 else 0) - (if u = v then 1 else 0) := by
    intro v hv
    obtain ⟨p⟩ := hC.2 v hv w₀ hw₀
    exact walk_flow hQ p
  choose! H hHs hHb using key
  refine ⟨fun e => ∑ v ∈ W, H v e • (-β v), fun e he => ?_, ?_⟩
  · exact sum_eq_zero fun v hv => by rw [hHs v hv e he, zero_smul]
  · funext u
    rw [bd_sum]
    simp only [bd_zsmul]
    rw [sum_congr rfl fun v hv => by rw [hHb v hv u]]
    simp only [sub_smul, ite_smul, one_smul, zero_smul, sum_sub_distrib]
    rw [sum_ite_eq]
    have hs : ∑ v ∈ W, β v = 0 := by
      rw [← hsum]
      exact (sum_subset (subset_univ W) fun v _ hv => hβ v hv)
    have h1 : (∑ x ∈ W, if u = w₀ then -β x else 0) = 0 := by
      split_ifs
      · rw [sum_neg_distrib, hs, neg_zero]
      · simp
    rw [h1, zero_sub]
    by_cases hu : u ∈ W
    · simp [hu]
    · simp [hu, hβ u hu]
end Conn
end SixFlow.MG
