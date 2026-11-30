-- Prove2me | solution 1 for CliqueRemoval.card_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:28:46.280318+00:00
-- url     : https://prove2.me/submissions/207fc023-e6de-42fc-9658-43c864c53330

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Theorems.hex_5e.hex_44.Thm_CliqueRemoval_aux_lt_two_mul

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
