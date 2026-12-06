-- Prove2me | solution 1 for ssc_ham_small_partial_matchings
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:32.17621+00:00
-- url     : https://prove2.me/submissions/2ee9d331-88eb-4394-8157-57336b48ddbf

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries
import Theorems.hex_1e.hex_ee.Thm_ssc_ham_boundary_layer
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
open Ssc Ssc.HamCuts

private theorem chooseBefore {n j ell : ℕ} (a : j≤ell) (b : ell≤n/2) :
    n.choose j≤n.choose ell := by
  induction ell with
  | zero =>
    have z : j=0 := by omega
    subst j; exact le_rfl
  | succ t ih =>
    by_cases same : j=t+1
    · rw [same]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private def layerFactor (j : ℕ) : ℕ := if j=0 then 1 else 2^(2*j-1)

private theorem geometric (ell : ℕ) (pos : 0<ell) :
    (Finset.range (ell+1)).sum layerFactor<4^ell := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  induction a with
  | zero => decide
  | succ a ih =>
    have add : layerFactor (a+2)=2*4^(a+1) := by
      have e : 2*(a+2)-1=2*(a+1)+1 := by omega
      simp [layerFactor,e,pow_succ,pow_mul]
      ring
    have prev : (Finset.range (a+2)).sum layerFactor < 4^(a+1) := ih (by omega)
    let z := 4^(a+1)
    calc
      _ = (Finset.range (a+2)).sum layerFactor+2*z := by rw [Finset.sum_range_succ,add]
      _ < z+2*z := Nat.add_lt_add_right prev _
      _ ≤ z*4 := by omega
      _ = _ := (pow_succ 4 (a+1)).symm

theorem solution {m n ell : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m))
    (pos : 0<ell) (half : ell≤n/2) (F : Finset (Finset (Fin m)))
    (chosen : ∀ S∈F, BoundaryMinimum src dst root G S) (size : ∀ S∈F, S.card≤ell) :
    F.card < (n.choose ell)^2 * 4^ell := by
  classical
  let L := Finset.range (ell+1)
  have positive : 0<(n.choose ell)^2 := pow_pos (Nat.choose_pos (by omega)) _
  have cap (j : ℕ) (hj : j∈L) : (F.filter (fun S=>S.card=j)).card≤(n.choose ell)^2*layerFactor j := by
    by_cases zero : j=0
    · subst j
      have single : F.filter (fun S=>S.card=0) ⊆ {∅} := by
        intro S hs
        simp [(Finset.card_eq_zero.mp (Finset.mem_filter.mp hs).2)]
      simpa [layerFactor] using (Finset.card_le_card single).trans
        (show ({∅} : Finset (Finset (Fin m))).card≤(n.choose ell)^2 from by simpa using (show 1≤(n.choose ell)^2 by omega))
    · have h := ssc_ham_boundary_layer src dst root G (Nat.pos_of_ne_zero zero) (F.filter (fun S=>S.card=j))
          (fun S hs=>chosen _ (Finset.mem_filter.mp hs).1) (fun S hs=>(Finset.mem_filter.mp hs).2)
      apply h.trans
      simpa [layerFactor,zero] using Nat.mul_le_mul_right (2^(2*j-1)) (Nat.pow_le_pow_left
        (chooseBefore (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) half) 2)
  have maps : (↑F : Set (Finset (Fin m))).MapsTo Finset.card L :=
    fun S hs=>Finset.mem_range.mpr (Nat.lt_succ_of_le (size S hs))
  calc
    F.card = ∑ j∈L, (F.filter (fun S=>S.card=j)).card := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ j∈L, (n.choose ell)^2 * layerFactor j := Finset.sum_le_sum cap
    _ = (n.choose ell)^2 * L.sum layerFactor := Finset.mul_sum .. |>.symm
    _ < _ := Nat.mul_lt_mul_of_pos_left (geometric ell pos) positive
