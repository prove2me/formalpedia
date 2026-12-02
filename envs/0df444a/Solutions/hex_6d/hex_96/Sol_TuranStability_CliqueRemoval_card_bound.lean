-- Prove2me | solution 1 for TuranStability.CliqueRemoval.card_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:05:50.565262+00:00
-- url     : https://prove2.me/submissions/d509635f-3f21-4cbd-88fb-aeaee69467d9

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Theorems.hex_76.hex_f0.Thm_TuranStability_CliqueRemoval_aux_lt_two_mul

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}
namespace CliqueRemoval
theorem _root_.solution {B : ℕ} {s : Finset α} (hP₁ : P.IsEquipartition) (hP₃ : #P.parts ≤ B)
    (hX : s ∈ P.parts) : card α / (2 * B : ℝ) ≤ #s := by
  cases isEmpty_or_nonempty α
  · simp [Fintype.card_eq_zero]
  have := Finset.Nonempty.card_pos ⟨_, hX⟩
  calc
    _ ≤ card α / (2 * #P.parts : ℝ) := by gcongr
    _ ≤ ↑(card α / #P.parts) :=
      (div_le_iff₀' (by positivity)).2 <| mod_cast (aux_lt_two_mul ‹_› P.card_parts_le_card).le
    _ ≤ (#s : ℝ) := mod_cast hP₁.average_le_card_part hX
end CliqueRemoval
