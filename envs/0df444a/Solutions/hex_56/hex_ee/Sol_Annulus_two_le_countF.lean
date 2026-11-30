-- Prove2me | solution 1 for Annulus.two_le_countF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:04.447367+00:00
-- url     : https://prove2.me/submissions/e244b2fa-6576-4ae6-ad6a-a52dcdfc21aa

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {i j : ι} (hij : i ≠ j) {x : Plane}
    (hi : x ∈ (P i).carrier) (hj : x ∈ (P j).carrier) : 2 ≤ countF P x := by
  classical
  unfold countF
  have : ({i, j} : Finset ι) ⊆ Finset.univ.filter fun k => x ∈ (P k).carrier := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi, hj]
  convert Finset.card_le_card this
  rw [Finset.card_pair hij]
end Annulus
