-- Prove2me | solution 1 for Erdos910.Rudin.Plane.mem_closure_of_seg_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:31:28.785572+00:00
-- url     : https://prove2.me/submissions/8f9fe703-a022-412b-b26d-40e209a4b562

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}
theorem solution {X : Set E} {x₀ s y : ℝ} (hs : s < x₀)
    (hx : Icc s x₀ ⊆ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioo s x₀, (stage U.k).φ (x, y) ∈ X) : (stage U.k).φ (x₀, y) ∈ closure X := by
  have hcont : ContinuousOn (fun t : ℝ => (stage U.k).φ (t, y)) (Icc s x₀) :=
    (stage U.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => mem_rect_U U (hx ht) hy)
  have hmem : x₀ ∈ closure (Ioo s x₀) := by
    rw [closure_Ioo hs.ne]; exact ⟨hs.le, le_rfl⟩
  refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
    (f := fun t : ℝ => (stage U.k).φ (t, y)) ?_ hmem)
  · rintro _ ⟨t, ht, rfl⟩; exact h t ht
  · exact (hcont x₀ ⟨hs.le, le_rfl⟩).mono Ioo_subset_Icc_self
