-- Prove2me | solution 1 for CircuitComplexity.Circuit.size_complexity_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T10:13:09.758818+00:00
-- url     : https://prove2.me/submissions/67c215ec-4773-48b3-b733-af1b8fa9e806

module
public import Mathlib.Order.Lattice.Nat
public import Definitions.hex_71.hex_9b.Def_LeanPool_CircuitComplexity_Basic
public import Theorems.hex_81.hex_36.Thm_CircuitComplexity_Circuit_inputWireDepth
attribute [local simp] CircuitComplexity.Circuit.inputWireDepth
section
@[expose] public section
namespace CircuitComplexity
namespace Circuit
variable {B : Basis} {N M G : Nat} [NeZero N] [NeZero M]
end Circuit
namespace Circuit
variable {B : Basis} {N : Nat} [NeZero N]
private theorem size_complexity_set_nonempty [CompleteBasis B]
    (f : BitString N → Bool) :
    {s | ∃ G, ∃ c : Circuit B N 1 G, c.size = s ∧ (fun x => (c.eval x) 0) = f}.Nonempty := by
  obtain ⟨G, c, hc⟩ := CompleteBasis.complete (B := B) (fun x => (fun _ : Fin 1 => f x))
  refine ⟨c.size, G, c, rfl, ?_⟩
  simp_all
end Circuit
end CircuitComplexity
end
end

set_option autoImplicit true
@[expose] public section
public section
open CircuitComplexity
open CircuitComplexity.Circuit
variable {B : Basis} {N : Nat} [NeZero N]
namespace CircuitComplexity.Circuit
theorem _root_.solution [CompleteBasis B]
    (f : BitString N → Bool) :
    0 < sizeComplexity B f := by
  obtain ⟨_, _, hs, _⟩ := Nat.sInf_mem (size_complexity_set_nonempty (B := B) f)
  simp only [sizeComplexity]
  rw [← hs, size]
  omega
end CircuitComplexity.Circuit
