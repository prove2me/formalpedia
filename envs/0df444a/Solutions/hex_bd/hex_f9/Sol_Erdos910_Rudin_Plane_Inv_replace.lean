-- Prove2me | solution 1 for Erdos910.Rudin.Plane.Inv.replace
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:31:29.650067+00:00
-- url     : https://prove2.me/submissions/c929f923-580f-4ae7-b12e-bc584b705fe5

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Rudin_Continuum_L3Step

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

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}
theorem solution {st : St} (hI : Inv A B U r Ω st) {β β₁ β₂ : Box} (hβ : β ∈ st.L)
    (hC : β₁.C ∪ β₂.C = β.C) (hd : Disjoint β₁.C β₂.C) (hok₁ : β₁.Ok U) (hok₂ : β₂.Ok U)
    (hl₁ : Lam A B U β₁) (hl₂ : Lam A B U β₂)
    (ha₁ : β.a ≤ β₁.a) (hb₁ : β₁.b ≤ β.b) (ha₂ : β.a ≤ β₂.a) (hb₂ : β₂.b ≤ β.b)
    (hp₁ : ∀ m x y, st.pt m = some (x, y) → y ∈ β₁.C → x ∈ Ioo β₁.a β₁.b)
    (hp₂ : ∀ m x y, st.pt m = some (x, y) → y ∈ β₂.C → x ∈ Ioo β₂.a β₂.b) :
    Inv A B U r Ω ⟨(st.L \ {β}) ∪ {β₁, β₂}, st.pt⟩ ∧
      Rel st ⟨(st.L \ {β}) ∪ {β₁, β₂}, st.pt⟩ := by
  have hC₁ : β₁.C ⊆ β.C := hC ▸ subset_union_left
  have hC₂ : β₂.C ⊆ β.C := hC ▸ subset_union_right
  have hmem : ∀ Z ∈ (st.L \ {β}) ∪ {β₁, β₂}, (Z ∈ st.L ∧ Z ≠ β) ∨ Z = β₁ ∨ Z = β₂ := by
    rintro Z (⟨hZ, hZβ⟩ | hZ)
    · exact Or.inl ⟨hZ, hZβ⟩
    · exact Or.inr hZ
  -- old leaves other than `β` are disjoint from the new ones
  have hdold : ∀ Z ∈ st.L, Z ≠ β → Disjoint Z.C β.C := fun Z hZ hZβ => hI.disj Z hZ β hβ hZβ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hI.fin, hI.ptB, ?_, hI.uniq⟩, ?_, fun _ _ h => h⟩
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.ok Z hZ, hok₁, hok₂]
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.lam Z hZ, hl₁, hl₂]
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.lo Z hZ, (hI.lo β hβ).trans ha₁, (hI.lo β hβ).trans ha₂]
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.hi Z hZ, hb₁.trans (hI.hi β hβ), hb₂.trans (hI.hi β hβ)]
  · intro Z hZ Z' hZ' hne
    rcases hmem Z hZ with ⟨h1, h1β⟩ | rfl | rfl <;>
      rcases hmem Z' hZ' with ⟨h2, h2β⟩ | rfl | rfl
    · exact hI.disj Z h1 Z' h2 hne
    · exact (hdold Z h1 h1β).mono_right hC₁
    · exact (hdold Z h1 h1β).mono_right hC₂
    · exact ((hdold Z' h2 h2β).mono_right hC₁).symm
    · exact absurd rfl hne
    · exact hd
    · exact ((hdold Z' h2 h2β).mono_right hC₂).symm
    · exact hd.symm
    · exact absurd rfl hne
  · intro y hy
    obtain ⟨Z, hZ, hyZ⟩ := hI.cover y hy
    by_cases hZβ : Z = β
    · subst hZβ
      rw [← hC] at hyZ
      rcases hyZ with h | h
      · exact ⟨β₁, Or.inr (Or.inl rfl), h⟩
      · exact ⟨β₂, Or.inr (Or.inr rfl), h⟩
    · exact ⟨Z, Or.inl ⟨hZ, hZβ⟩, hyZ⟩
  · intro m x y hpt Z hZ hyZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.ptin m x y hpt Z hZ hyZ, hp₁ m x y hpt hyZ, hp₂ m x y hpt hyZ]
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    · exact ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩
    · exact ⟨β, hβ, ha₁, hb₁, hC₁⟩
    · exact ⟨β, hβ, ha₂, hb₂, hC₂⟩
