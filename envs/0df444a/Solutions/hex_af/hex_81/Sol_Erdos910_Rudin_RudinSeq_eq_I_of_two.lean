-- Prove2me | solution 1 for Erdos910.Rudin.RudinSeq.eq_I_of_two
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:35:06.577397+00:00
-- url     : https://prove2.me/submissions/c2d9a150-83ca-4880-b570-bef37714f8cf

import Mathlib
import Definitions.hex_36.hex_02.Def_Rudin_Continuum_Existence
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec
import Theorems.hex_92.hex_d5.Thm_Erdos910_Rudin_Chain_inter_link_nonempty
import Theorems.hex_47.hex_d1.Thm_Erdos910_Rudin_Chain_IsType_inter_link_nonempty
import Theorems.hex_14.hex_dc.Thm_Erdos910_Rudin_RudinSeq_I_subset_of_forall_link

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem type_mod (N : ℕ) : (Q.Γ (3 * N)).IsType Q.a Q.b Q.c ∧
    (Q.Γ (3 * N + 1)).IsType Q.b Q.c Q.a ∧ (Q.Γ (3 * N + 2)).IsType Q.c Q.a Q.b := by
  have h0 := Q.type (3 * N)
  have h1 := Q.type (3 * N + 1)
  have h2 := Q.type (3 * N + 2)
  unfold CycType at h0 h1 h2
  rw [show 3 * N % 3 = 0 by omega] at h0
  rw [show (3 * N + 1) % 3 = 1 by omega] at h1
  rw [show (3 * N + 2) % 3 = 2 by omega] at h2
  exact ⟨h0, h1, h2⟩

theorem I_subset_star (n : ℕ) : Q.I ⊆ (Q.Γ n).star := iInter_subset _ n

end RudinSeq

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)
theorem solution {C : Set E} (hC : IsClosed C) (hpc : IsPreconnected C) (hCI : C ⊆ Q.I)
    (h : (Q.a ∈ C ∧ Q.b ∈ C) ∨ (Q.b ∈ C ∧ Q.c ∈ C) ∨ (Q.a ∈ C ∧ Q.c ∈ C)) : C = Q.I := by
  refine Subset.antisymm hCI (Q.I_subset_of_forall_link hC fun N => ?_)
  have hCs : ∀ n, C ⊆ (Q.Γ n).star := fun n => hCI.trans (Q.I_subset_star n)
  rcases h with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨ha, hc⟩
  · exact ⟨3 * N + 1, by omega, fun i hi =>
      (Q.type_mod N).2.1.inter_link_nonempty hpc (hCs _) hb ha hi⟩
  · exact ⟨3 * N + 2, by omega, fun i hi =>
      (Q.type_mod N).2.2.inter_link_nonempty hpc (hCs _) hc hb hi⟩
  · exact ⟨3 * N, by omega, fun i hi =>
      (Q.type_mod N).1.inter_link_nonempty hpc (hCs _) ha hc hi⟩
