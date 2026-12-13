-- Prove2me | solution 1 for Erdos910.Rudin.RudinSeq.abc_mem_I
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:09.090116+00:00
-- url     : https://prove2.me/submissions/2783fde7-a94e-4528-9756-7ef48515ceaa

import Mathlib
import Definitions.hex_36.hex_02.Def_Rudin_Continuum_Existence
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

variable {Γ}

theorem IsType.three_le {x y z : E} (h : Γ.IsType x y z) : 3 ≤ Γ.len := by
  obtain ⟨-, i, hi, hil, -⟩ := h
  omega

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

end RudinSeq

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)
theorem solution : Q.a ∈ Q.I ∧ Q.b ∈ Q.I ∧ Q.c ∈ Q.I := by
  have mem : ∀ {n : ℕ} {x y z : E}, (Q.Γ n).IsType x y z →
      x ∈ (Q.Γ n).star ∧ y ∈ (Q.Γ n).star ∧ z ∈ (Q.Γ n).star := by
    intro n x y z h
    have h3 := h.three_le
    have hends := h.ends
    obtain ⟨-, i, hi, hil, hy⟩ := h
    have hstar : ∀ {m : ℕ}, m < (Q.Γ n).len → (Q.Γ n).link m ⊆ (Q.Γ n).star :=
      fun hm => subset_iUnion₂ (s := fun i (_ : i < (Q.Γ n).len) => (Q.Γ n).link i) _ hm
    have h0 := @hstar 0 (by omega)
    have h1 := @hstar ((Q.Γ n).len - 1) (by omega)
    refine ⟨?_, hstar (by omega) (interior_subset hy), ?_⟩
    · rcases hends with ⟨hx, -⟩ | ⟨-, hx⟩
      exacts [h0 hx, h1 hx]
    · rcases hends with ⟨-, hz⟩ | ⟨hz, -⟩
      exacts [h1 hz, h0 hz]
  refine ⟨mem_iInter.2 fun n => ?_, mem_iInter.2 fun n => ?_, mem_iInter.2 fun n => ?_⟩ <;>
  · have h := Q.type n
    unfold CycType at h
    split at h
    · have := mem h; tauto
    · have := mem h; tauto
    · have := mem h; tauto
