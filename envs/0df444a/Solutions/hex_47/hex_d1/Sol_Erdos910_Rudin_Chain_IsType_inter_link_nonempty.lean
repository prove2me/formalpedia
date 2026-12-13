-- Prove2me | solution 1 for Erdos910.Rudin.Chain.IsType.inter_link_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:33:17.435531+00:00
-- url     : https://prove2.me/submissions/4b10393c-4024-452e-9301-e9f289f37501

import Mathlib
import Definitions.hex_36.hex_02.Def_Rudin_Continuum_Existence
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec
import Theorems.hex_92.hex_d5.Thm_Erdos910_Rudin_Chain_inter_link_nonempty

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
open Erdos910.Rudin.Chain
variable (Γ : Chain E)
variable {Γ}
theorem solution {x y z : E} (h : Γ.IsType x y z) {C : Set E}
    (hC : IsPreconnected C) (hCs : C ⊆ Γ.star) (hx : x ∈ C) (hz : z ∈ C) {k : ℕ}
    (hk : k < Γ.len) : (C ∩ Γ.link k).Nonempty := by
  have h3 := h.three_le
  have key : ∀ {p q : E}, p ∈ C → q ∈ C → p ∈ Γ.link 0 → q ∈ Γ.link (Γ.len - 1) →
      (C ∩ Γ.link k).Nonempty := fun hp hq hp0 hq1 =>
    Γ.inter_link_nonempty hC hCs (i := 0) (j := Γ.len - 1) (by omega) (Nat.zero_le k) (by omega)
      ⟨_, hp, hp0⟩ ⟨_, hq, hq1⟩
  rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key hx hz h1 h2
  · exact key hz hx h1 h2
