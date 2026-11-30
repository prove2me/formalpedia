-- Prove2me | solution 1 for MoserTardosTheorem.run_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:53:40.847537+00:00
-- url     : https://prove2.me/submissions/d9567e01-fda7-4321-86d3-c26b656fad20

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution

set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
namespace MoserTardosTheorem
theorem _root_.solution (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    (T : ι → ℕ → α) : ∀ t, run vbl ev T t =
      (((inst vbl ev hdep).run T t).val, ((inst vbl ev hdep).run T t).cnt)
  | 0 => rfl
  | t + 1 => by
    rw [run, solution vbl ev hdep T t]
    show _ = (((inst vbl ev hdep).step T ((inst vbl ev hdep).run T t)).val,
      ((inst vbl ev hdep).step T ((inst vbl ev hdep).run T t)).cnt)
    unfold step MoserTardos.Inst.step
    have hf : firstViolated ev ((inst vbl ev hdep).run T t).val =
        (inst vbl ev hdep).firstViolated ((inst vbl ev hdep).run T t).val := rfl
    simp only [hf]
    rcases (inst vbl ev hdep).firstViolated ((inst vbl ev hdep).run T t).val with _ | j
    · rfl
    · rfl
end MoserTardosTheorem
