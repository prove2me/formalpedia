-- Prove2me | solution 1 for P2M_MoserTardosTheorem_totalCount_eq__87048326f88c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:38:04.58593+00:00
-- url     : https://prove2.me/submissions/8d40b914-04f8-41c5-8989-f080277c8002

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_f7.hex_82.Thm_P2M_MoserTardosTheorem_logAt_eq__2c016ac57541

set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
namespace MoserTardosTheorem
theorem _root_.solution (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω')) :
    totalCount vbl ev = (inst vbl ev hdep).totalCount := by
  funext T t
  unfold totalCount MoserTardos.Inst.totalCount
  rw [logAt_eq' vbl ev hdep]
end MoserTardosTheorem
