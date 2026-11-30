-- Prove2me | solution 1 for GlobalTheory.SpanOrbitTop.span_orbit_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:50:01.747872+00:00
-- url     : https://prove2.me/submissions/9682e6cb-cc04-4d07-bf19-0face0fb93a2

import Mathlib
import Definitions.hex_4c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOrbitEqTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpanOrbitTop
namespace GlobalTheory.SpanOrbitTop
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hπ : Representation.IsIrreducible π) {v : V} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G ↦ π g v) = ⊤ := by
  have hinv : ∀ (h : G) ⦃x : V⦄, x ∈ Submodule.span ℂ (Set.range fun g : G ↦ π g v) →
      π h x ∈ Submodule.span ℂ (Set.range fun g : G ↦ π g v) := by
    intro h x hx
    have hle : (Submodule.span ℂ (Set.range fun g : G ↦ π g v)).map (π h) ≤
        Submodule.span ℂ (Set.range fun g : G ↦ π g v) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨h * g, by simp [map_mul]⟩
    exact hle (Submodule.mem_map_of_mem hx)
  let S : Subrepresentation π := ⟨Submodule.span ℂ (Set.range fun g : G ↦ π g v), hinv⟩
  have hvS : v ∈ S.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
  have := hπ
  rcases eq_bot_or_eq_top S with h | h
  · exfalso
    have hb : v ∈ (⊥ : Subrepresentation π).toSubmodule := h ▸ hvS
    exact hv ((Submodule.mem_bot ℂ).mp hb)
  · exact congrArg Subrepresentation.toSubmodule h
end GlobalTheory.SpanOrbitTop
