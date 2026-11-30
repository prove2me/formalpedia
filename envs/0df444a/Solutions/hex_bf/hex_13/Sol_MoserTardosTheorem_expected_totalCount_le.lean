-- Prove2me | solution 1 for MoserTardosTheorem.expected_totalCount_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:55.938637+00:00
-- url     : https://prove2.me/submissions/b32a07f0-cd24-4e98-b76f-623d63e1f7e8

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_58.hex_01.Thm_P2M_MoserTardosTheorem_totalCount_eq__87048326f88c
public import Theorems.hex_a7.hex_ff.Thm_MoserTardosTheorem_pE_eq
public import Theorems.hex_c4.hex_a2.Thm_MoserTardos_Inst_expected_totalCount_le


set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype α]
namespace MoserTardosTheorem
theorem _root_.solution (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (ev j) ≤ x j * ∏ k ∈ nbr vbl j, (1 - x k)) (t : ℕ) :
    pE (tableLaw P t) (fun T => (totalCount vbl ev (extend a₀ T) t : ℝ)) ≤
      ∑ j, x j / (1 - x j) := by
  rw [pE_eq, totalCount_eq' vbl ev hdep]
  exact (inst vbl ev hdep).expected_totalCount_le hP a₀ hx0 hx1 hlll t
end MoserTardosTheorem
