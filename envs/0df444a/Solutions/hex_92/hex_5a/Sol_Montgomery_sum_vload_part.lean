-- Prove2me | solution 1 for Montgomery.sum_vload_part
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:39:21.135135+00:00
-- url     : https://prove2.me/submissions/1a3d1e82-2991-4b27-aca6-65c1526fe411

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_9a.hex_3c.Thm_Montgomery_card_filter_part_eq_one


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) (ψ : Finset V → ℝ) (i : Fin r) :
    ∑ v ∈ P part i, vload r G ψ v = total r G ψ := by
  unfold vload total
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun K hK => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : #{v ∈ P part i | v ∈ K} = 1 := by
    rw [← card_filter_part_eq_one hG hK i]
    congr 1
    ext x
    simp [P, and_comm]
  rw [this, Nat.cast_one, one_mul]
end Montgomery
