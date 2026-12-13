-- Prove2me | solution 1 for Erdos910.Rudin.exit_core
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:41:22.601929+00:00
-- url     : https://prove2.me/submissions/b272925b-e311-4d91-a1e7-50cb19b1c3af

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
import Theorems.hex_fb.hex_92.Thm_Erdos910_Rudin_Plane_GB_mono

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
variable {X : Type} [TopologicalSpace X]
theorem solution {g : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    {U O Sc : Set X} (hO : IsOpen O) (hUO : ∀ x ∈ Icc a b, g x ∈ U ↔ g x ∈ O)
    (hSc : IsClosed Sc) (hcl : ∀ x ∈ Icc a b, g x ∈ closure U → g x ∈ Sc → g x ∈ U)
    (ha : g a ∈ U) (haS : g a ∈ Sc) (hb : ¬ (g b ∈ U ∧ g b ∈ Sc)) :
    ∃ p ∈ Icc a b, g p ∈ U ∧ g p ∉ Sc ∧ ∀ x ∈ Icc a p, g x ∈ U := by
  set T := {x | x ∈ Icc a b ∧ ¬ (g x ∈ U ∧ g x ∈ Sc)} with hT
  have hbT : b ∈ T := ⟨⟨hab, le_rfl⟩, hb⟩
  have hTne : T.Nonempty := ⟨b, hbT⟩
  have hTbdd : BddBelow T := ⟨a, fun x hx => hx.1.1⟩
  set c := sInf T with hc
  have hac : a ≤ c := le_csInf hTne (fun x hx => hx.1.1)
  have hcb : c ≤ b := csInf_le hTbdd hbT
  have below : ∀ x ∈ Icc a b, x < c → g x ∈ U ∧ g x ∈ Sc := by
    intro x hx hxc
    by_contra h
    exact absurd (csInf_le hTbdd ⟨hx, h⟩) (not_le.2 hxc)
  have hcI : c ∈ Icc a b := ⟨hac, hcb⟩
  have hgc : g c ∈ U ∧ g c ∈ Sc := by
    rcases eq_or_lt_of_le hac with h | h
    · rw [← h]; exact ⟨ha, haS⟩
    · have hmem : c ∈ closure (Ico a c) := by
        rw [closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩
      have hcw : ContinuousWithinAt g (Ico a c) c :=
        (hg c hcI).mono (fun x hx => ⟨hx.1, hx.2.le.trans hcb⟩)
      have hcl' := hcw.mem_closure_image hmem
      have hsub : g '' Ico a c ⊆ U ∩ Sc := by
        rintro _ ⟨x, hx, rfl⟩
        exact below x ⟨hx.1, hx.2.le.trans hcb⟩ hx.2
      have h1 := closure_mono hsub hcl'
      have hS : g c ∈ Sc := hSc.closure_subset (closure_mono inter_subset_right h1)
      exact ⟨hcl c hcI (closure_mono inter_subset_left h1) hS, hS⟩
  have hcb' : c < b := by
    rcases eq_or_lt_of_le hcb with h | h
    · rw [h] at hgc; exact absurd hgc hb
    · exact h
  have hgO : g c ∈ O := (hUO c hcI).1 hgc.1
  have hnhds : g ⁻¹' O ∈ 𝓝[Icc a b] c := (hg c hcI).preimage_mem_nhdsWithin (hO.mem_nhds hgO)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  obtain ⟨p, hpT, hp⟩ := exists_lt_of_csInf_lt hTne (show c < c + δ by linarith)
  have hcp : c ≤ p := csInf_le hTbdd hpT
  have near : ∀ x ∈ Icc a b, c ≤ x → x < c + δ → g x ∈ U := by
    intro x hx hcx hxδ
    refine (hUO x hx).2 (hball ⟨?_, hx⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hpU := near p hpT.1 hcp hp
  refine ⟨p, hpT.1, hpU, fun h => hpT.2 ⟨hpU, h⟩, fun x hx => ?_⟩
  have hxI : x ∈ Icc a b := ⟨hx.1, hx.2.trans hpT.1.2⟩
  rcases lt_or_ge x c with h | h
  · exact (below x hxI h).1
  · exact near x hxI h (lt_of_le_of_lt hx.2 hp)
