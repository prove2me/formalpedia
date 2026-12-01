-- Prove2me | solution 1 for SixFlow.Tutte.sum_ex_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:06.301129+00:00
-- url     : https://prove2.me/submissions/c25866e3-37c0-4c81-be46-b8dba410ae28

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFlow.Tutte
theorem _root_.solution (ψ : G.Dart → ℤ) (ha : ∀ d, ψ d.symm = -ψ d) (R : Finset V) :
    ∑ v ∈ R, ex ψ v = ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst ∈ R ∧ d.snd ∉ R), ψ d := by
  unfold ex
  have hR : ∀ v ∈ R, univ.filter (fun d : G.Dart => d.fst = v) =
      (univ.filter fun d : G.Dart => d.fst ∈ R).filter (fun d => d.fst = v) := by
    intro v hv
    ext d
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl
      exact ⟨hv, rfl⟩
    · exact fun h => h.2
  rw [sum_congr rfl fun v hv => by rw [hR v hv]]
  rw [sum_fiberwise_of_maps_to (g := fun d : G.Dart => d.fst)
    (fun d hd => (mem_filter.mp hd).2)]
  have hsplit := sum_filter_add_sum_filter_not (univ.filter fun d : G.Dart => d.fst ∈ R)
    (fun d => d.snd ∈ R) ψ
  rw [← hsplit, filter_filter, filter_filter]
  have h0 : ∑ d ∈ univ.filter (fun d : G.Dart => d.fst ∈ R ∧ d.snd ∈ R), ψ d = 0 := by
    have h : ∑ d ∈ univ.filter (fun d : G.Dart => d.fst ∈ R ∧ d.snd ∈ R), ψ d =
        ∑ d ∈ univ.filter (fun d : G.Dart => d.fst ∈ R ∧ d.snd ∈ R), ψ d.symm := by
      refine sum_bij' (fun d _ => d.symm) (fun d _ => d.symm) ?_ ?_ ?_ ?_ ?_
      all_goals intros; simp_all [and_comm]
    simp only [ha, sum_neg_distrib] at h
    linarith
  rw [h0, zero_add]
end SixFlow.Tutte
