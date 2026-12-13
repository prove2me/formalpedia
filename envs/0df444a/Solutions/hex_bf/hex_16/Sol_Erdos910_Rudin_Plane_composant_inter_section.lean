-- Prove2me | solution 1 for Erdos910.Rudin.Plane.composant_inter_section
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:45:00.355435+00:00
-- url     : https://prove2.me/submissions/e09b38cc-9004-46e5-a401-0de73aaeeaa4

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_fa.hex_45.Thm_Erdos910_Rudin_composant_subset_iUnion_piece
import Theorems.hex_6a.hex_42.Thm_Erdos910_Rudin_RudinSeq_abc_mem_I
import Theorems.hex_ae.hex_7e.Thm_Erdos910_Rudin_Plane_countable_components

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

theorem isCompact_star : IsCompact Γ.star :=
  (finite_lt_nat Γ.len).isCompact_biUnion fun _ hi => Γ.isCompact_link hi

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem I_subset_star (n : ℕ) : Q.I ⊆ (Q.Γ n).star := iInter_subset _ n

theorem isCompact_I : IsCompact Q.I :=
  (Q.Γ 0).isCompact_star.of_isClosed_subset
    (isClosed_iInter fun n => (Q.Γ n).isCompact_star.isClosed) (Q.I_subset_star 0)

end RudinSeq

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (p : E) (U : Section Q) :
    ∃ 𝒞 : Set (Set E), 𝒞.Countable ∧
      (∀ J ∈ 𝒞, ∃ x ∈ U.carrier, J = connectedComponentIn U.carrier x) ∧
      composant Q.I p ∩ U.carrier ⊆ ⋃₀ 𝒞 := by
  have : Nonempty Q.I := ⟨⟨Q.a, Q.abc_mem_I.1⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Q.I
  set q : ℕ → E := fun n => (u n : E) with hq
  have hqd : Q.I ⊆ closure (range q) := by
    intro x hx
    exact map_mem_closure continuous_subtype_val (hu ⟨x, hx⟩) (by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩)
  have hpiece : ∀ m n : ℕ, ∃ T : Set E, T.Countable ∧ T ⊆ U.carrier ∧
      piece Q.I (q m) (1 / ((n : ℝ) + 1)) p ∩ U.carrier ⊆
        ⋃ z ∈ T, connectedComponentIn U.carrier z := by
    intro m n
    have hsub : piece Q.I (q m) (1 / ((n : ℝ) + 1)) p ⊆ Q.I \ ball (q m) (1 / ((n : ℝ) + 1)) :=
      closure_minimal (connectedComponentIn_subset _ _)
        (Q.isCompact_I.isClosed.sdiff isOpen_ball)
    refine countable_components isClosed_closure isPreconnected_connectedComponentIn.closure
      (hsub.trans sdiff_subset) ?_ U
    intro h
    have hqm : q m ∈ Q.I := (u m).2
    rw [← h] at hqm
    exact (hsub hqm).2 (mem_ball_self (by positivity))
  choose T hTc hTU hT using hpiece
  refine ⟨⋃ m, ⋃ n, (fun z => connectedComponentIn U.carrier z) '' T m n,
    countable_iUnion fun m => countable_iUnion fun n => (hTc m n).image _, ?_, ?_⟩
  · intro J hJ
    obtain ⟨m, n, z, hz, rfl⟩ : ∃ m n, ∃ z ∈ T m n, connectedComponentIn U.carrier z = J := by
      simpa only [mem_iUnion, mem_image] using hJ
    exact ⟨z, hTU m n hz, rfl⟩
  · rintro x ⟨hxK, hxU⟩
    obtain ⟨m, n, hx⟩ := mem_iUnion₂.1 (composant_subset_iUnion_piece q hqd p hxK)
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hT m n ⟨hx, hxU⟩)
    exact ⟨_, mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨n, mem_image_of_mem _ hz⟩⟩, hxz⟩
