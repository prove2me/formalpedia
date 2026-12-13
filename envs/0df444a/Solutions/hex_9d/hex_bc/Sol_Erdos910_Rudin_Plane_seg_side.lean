-- Prove2me | solution 1 for Erdos910.Rudin.Plane.seg_side
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:30:57.667227+00:00
-- url     : https://prove2.me/submissions/27a9b312-47f1-4b17-9537-c9b70765e214

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes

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

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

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

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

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

theorem Ok.a_mem (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Icc (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.y_mem (h : β.Ok U) {y : ℝ} (hy : y ∈ β.C) : y ∈ Icc (0 : ℝ) 1 :=
  heights_subset_Icc U (h.2.2.2.1 hy)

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
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}
theorem solution (hβ : β.Ok U) (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) {s₁ s₂ : ℝ}
    (hs₁ : β.a ≤ s₁) (hs₂ : s₂ ≤ β.b)
    (hS : ∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∉ S) :
    (∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ A') ∨
      (∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ B') := by
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, -, -⟩ := hsp
  set seg := (stage U.k).φ '' (Ioo s₁ s₂ ×ˢ {y})
  have hmem : ∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ A' ∪ B' := fun x hx => by
    rw [← hAB]
    exact ⟨⟨(x, y), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩, rfl⟩, hS x hx⟩
  have hsub : seg ⊆ A' ∪ B' := by rintro _ ⟨⟨x, y'⟩, ⟨hx, rfl⟩, rfl⟩; exact hmem x hx
  have hI : ∀ w ∈ A' ∪ B', w ∈ Q.I := by
    rintro w (h | h)
    · rw [hA] at h; exact h.1
    · rw [hB] at h; exact h.1
  have hpc : IsPreconnected seg := by
    refine (isPreconnected_Ioo.prod isPreconnected_singleton).image _ ?_
    refine (stage U.k).emb.cont.mono ?_
    rintro ⟨x, y'⟩ ⟨hx, rfl⟩
    exact mem_rect_U U (hβ.a_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hβ.y_mem hy)
  rcases isPreconnected_iff_subset_of_disjoint.1 hpc OA OB hOA hOB
    (fun w hw => by
      rcases hsub hw with h | h
      · rw [hA] at h; exact Or.inl h.2
      · rw [hB] at h; exact Or.inr h.2)
    (by
      ext w
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hw hwA hwB
      have hwI := hI w (hsub hw)
      exact Set.disjoint_left.1 hd (by rw [hA]; exact ⟨hwI, hwA⟩) (by rw [hB]; exact ⟨hwI, hwB⟩))
    with h | h
  · left; intro x hx
    have hw : (stage U.k).φ (x, y) ∈ seg := ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩
    rw [hA]; exact ⟨hI _ (hsub hw), h hw⟩
  · right; intro x hx
    have hw : (stage U.k).φ (x, y) ∈ seg := ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩
    rw [hB]; exact ⟨hI _ (hsub hw), h hw⟩
