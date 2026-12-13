-- Prove2me | solution 1 for Erdos910.Rudin.Plane.tube
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:32:15.515028+00:00
-- url     : https://prove2.me/submissions/571a57df-4d24-4b7e-90f9-d0fa67fd9f1e

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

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

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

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
theorem solution (Y : Section Q) {a b t : ℝ} (ha : (Y.i : ℝ) ≤ a) (hb : b ≤ Y.j + 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {O : Set E} (hO : IsOpen O)
    (h : ∀ x ∈ Icc a b, (stage Y.k).φ (x, t) ∈ O) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1, |y - t| < δ → (stage Y.k).φ (x, y) ∈ O := by
  obtain ⟨O', hO', hpre⟩ := continuousOn_iff'.1 (stage Y.k).emb.cont O hO
  have hK : IsCompact (Icc a b ×ˢ ({t} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hmem : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc (0 : ℝ) 1 → (x, y) ∈ rect (stage Y.k).L :=
    fun hx hy => mem_rect_U Y ⟨ha.trans hx.1, hx.2.trans hb⟩ hy
  have hKO : Icc a b ×ˢ ({t} : Set ℝ) ⊆ O' := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hy; subst hy
    have : (x, y) ∈ (stage Y.k).φ ⁻¹' O ∩ rect (stage Y.k).L := ⟨h x hx, hmem hx ht⟩
    rw [hpre] at this; exact this.1
  obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open hO' hKO
  refine ⟨δ, hδ, fun x hx y hy hyt => ?_⟩
  have h1 : (x, y) ∈ O' := hth (mem_thickening_iff.2 ⟨(x, t), ⟨hx, rfl⟩, by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hδ hyt⟩)
  have : (x, y) ∈ O' ∩ rect (stage Y.k).L := ⟨h1, hmem hx hy⟩
  rw [← hpre] at this; exact this.1
