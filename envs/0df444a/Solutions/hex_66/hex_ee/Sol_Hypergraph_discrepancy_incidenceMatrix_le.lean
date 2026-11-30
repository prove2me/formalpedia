-- Prove2me | solution 1 for Hypergraph.discrepancy_incidenceMatrix_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:24:52.846578+00:00
-- url     : https://prove2.me/submissions/685768bd-ebb7-453a-80f5-6431b04d8b72

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala
public import Theorems.hex_c5.hex_b6.Thm_Hypergraph_sum_incidenceMatrix_sq
public import Theorems.hex_37.hex_00.Thm_Komlos_discrepancy_le_of_forall_sum_sq_le


set_option autoImplicit true
@[expose] public section
public section
open Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}
namespace Hypergraph
theorem _root_.solution {t : ℕ} (hV : V(H).Finite)
    (hdeg : ∀ x ∈ V(H), {e ∈ E(H) | x ∈ e}.ncard ≤ t) :
    discrepancy (H.incidenceMatrix hV) ≤ 36 * Real.sqrt t := by
  apply discrepancy_le_of_forall_sum_sq_le _ (Real.sqrt_nonneg _)
  intro x
  rw [Real.sq_sqrt (Nat.cast_nonneg _), sum_incidenceMatrix_sq]
  exact_mod_cast hdeg x (hV.mem_toFinset.1 x.2)
end Hypergraph
