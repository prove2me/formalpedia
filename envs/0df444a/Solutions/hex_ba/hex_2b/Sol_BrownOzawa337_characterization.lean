-- Prove2me | solution 1 for BrownOzawa337.characterization
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:44.438849+00:00
-- url     : https://prove2.me/submissions/577d5644-b232-4d98-ae9c-5bd736f8ba32

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.hex_a9.hex_8f.Def_BrownOzawa_BrownOzawa337
import Theorems.hex_38.hex_af.Thm_BrownOzawa337_universal

universe u

open BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]
variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h
omit h in
theorem solution (hd : DenseRange j) :
    IsMaxCompletion j ↔ ∀ (E : Type u) [NonUnitalCStarAlgebra E]
      (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] E), ∃! ψ : D →⋆ₙₐ[ℂ] E, ∀ x, ψ (j x) = π x := by
  refine ⟨fun hm _ _ π => universal hm π, fun hu => ⟨hd, fun x => ⟨?_, ?_⟩⟩⟩
  · rintro _ ⟨E, i, ρ, rfl⟩
    obtain ⟨ψ, hp, _⟩ := hu E ρ
    rw [← hp x]
    exact NonUnitalStarAlgHom.norm_apply_le ψ _
  · exact fun _ hb => hb ⟨D, inferInstance, j, rfl⟩
