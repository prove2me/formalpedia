-- Prove2me | solution 1 for DynamicPFClustering.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:41:24.178006+00:00
-- url     : https://prove2.me/submissions/1f9b2d64-7fbf-4106-a0e1-dfac010d3f42

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

open DynamicPFClustering

section P3
variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

def p3Inv (P : Problem Agent X) (s : DynamicState Agent X) : Prop :=
  (∀ G ∈ s.groups, G ∉ s.resetGroups → s.serve G = P.ballCenter G) ∧
  (∀ G ∈ s.groups, s.serve G ∈ s.centers)

theorem p3_oad {old : CenterSet X} {o : X} {req out : CenterSet X}
    (h : OpenAndDrop old o req out) (hreq : ∀ c ∈ req, c = o ∨ c ∈ old) :
    ∀ c ∈ req, c ∈ out := by
  intro c hc
  rcases h with ⟨ho, rfl⟩ | ⟨_, d, _, hd, rfl⟩
  · rcases hreq c hc with rfl | h
    · exact ho
    · exact h
  · have hne : c ≠ d := fun e => hd (e ▸ hc)
    rw [Finset.mem_erase]
    refine ⟨hne, ?_⟩
    rcases hreq c hc with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem h

theorem p3_serv_mem {serve : DynamicPFClustering.Group Agent → X} {groups : GroupFamily Agent} {G : DynamicPFClustering.Group Agent}
    (hG : G ∈ groups) : serve G ∈ servingCenters serve groups :=
  Finset.mem_image_of_mem _ hG

theorem p3_oad' {before after : DynamicState Agent X} {o : X}
    (h : OpenAndDrop before.centers o (servingCenters after.serve after.groups) after.centers)
    (hreq : ∀ G ∈ after.groups, after.serve G = o ∨ after.serve G ∈ before.centers) :
    ∀ G ∈ after.groups, after.serve G ∈ after.centers := by
  intro G hG
  apply p3_oad h _ _ (p3_serv_mem hG)
  intro c hc
  obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hc
  exact hreq H hH

theorem p3_update {P : Problem Agent X} {beta : ℝ} {k : ℕ} {a : Agent}
    {before after : DynamicState Agent X}
    (hv : ValidGroupUpdate P beta k a before after) (hI : p3Inv P before) : p3Inv P after := by
  obtain ⟨hI1, hI2⟩ := hI
  obtain ⟨_, _, _, _, _, hres, hcase⟩ := hv
  rcases hcase with ⟨_, hg, hB, hold, hod⟩ | ⟨_, Gs, hGs, _, hc⟩
  · refine ⟨?_, ?_⟩
    · intro G hG hGr
      rw [hg, Finset.mem_insert] at hG
      by_cases hGB : G = P.localBall after.working before.h a
      · rw [hGB]; exact hB
      · rcases hG with h | h
        · exact absurd h hGB
        · rw [hold G h]; rw [hres] at hGr; exact hI1 G h hGr
    · apply p3_oad' hod
      intro G hG
      rw [hg, Finset.mem_insert] at hG
      by_cases hGB : G = P.localBall after.working before.h a
      · left; rw [hGB]; exact hB
      · rcases hG with h | h
        · exact absurd h hGB
        · right; rw [hold G h]; exact hI2 G h
  · rcases hc with ⟨_, hg, hB, hold, hod⟩ | ⟨_, hg, hB, hold, hod⟩
    · refine ⟨?_, ?_⟩
      · intro G hG hGr
        rw [hg, Finset.mem_insert] at hG
        by_cases hGB : G = P.localBall after.working before.h a
        · rw [hGB]; exact hB
        · rcases hG with h | h
          · exact absurd h hGB
          · rw [hold G h]; rw [hres] at hGr; exact hI1 G (Finset.mem_sdiff.mp h).1 hGr
      · apply p3_oad' hod
        intro G hG
        rw [hg, Finset.mem_insert] at hG
        by_cases hGB : G = P.localBall after.working before.h a
        · left; rw [hGB]; exact hB
        · rcases hG with h | h
          · exact absurd h hGB
          · right; rw [hold G h]; exact hI2 G (Finset.mem_sdiff.mp h).1
    · refine ⟨?_, ?_⟩
      · intro G hG hGr
        rw [hg] at hG
        by_cases hGB : G = Gs
        · rw [hGB]; exact hB
        · rw [hold G hG hGB]; rw [hres] at hGr; exact hI1 G hG hGr
      · apply p3_oad' hod
        intro G hG
        rw [hg] at hG
        by_cases hGB : G = Gs
        · left; rw [hGB]; exact hB
        · right; rw [hold G hG hGB]; exact hI2 G hG

theorem p3_gradual {P : Problem Agent X} {before after : DynamicState Agent X}
    (hv : GradualReplacement P before after) (hI : p3Inv P before) : p3Inv P after := by
  obtain ⟨hI1, hI2⟩ := hI
  obtain ⟨_, _, _, hg, _, _, hcase⟩ := hv
  rcases hcase with ⟨_, rfl⟩ | ⟨G0, hG0, hres, hB, hold, hod⟩
  · exact ⟨hI1, hI2⟩
  · have hG0g : G0 ∈ before.groups := (Finset.mem_inter.mp hG0).2
    refine ⟨?_, ?_⟩
    · intro G hG hGr
      rw [hg] at hG
      by_cases hGB : G = G0
      · rw [hGB]; exact hB
      · rw [hold G hG hGB]
        apply hI1 G hG
        intro hc; apply hGr; rw [hres, Finset.mem_erase]; exact ⟨hGB, hc⟩
    · apply p3_oad' hod
      intro G hG
      rw [hg] at hG
      by_cases hGB : G = G0
      · left; rw [hGB]; exact hB
      · right; rw [hold G hG hGB]; exact hI2 G hG

theorem p3_reset {P : Problem Agent X} {k : ℕ} {before after : DynamicState Agent X}
    (hv : CycleReset P k before after) : p3Inv P after := by
  obtain ⟨_, _, _, _, _, hc, _, _, hres, hn⟩ := hv
  refine ⟨?_, ?_⟩
  · intro G hG hGr; rw [hres] at hGr; exact absurd hG hGr
  · intro G hG; rw [hc]; exact (hn G hG).1

end P3

theorem solution {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {mode : DynamicMode} {k : ℕ} (run : DynamicExecution P mode k) :
    ∀ t G, G ∈ (run.round t).after.groups \ (run.round t).after.resetGroups →
      P.ballCenter G ∈ (run.round t).after.centers := by
  have h0 : p3Inv P (run.round 0).before := by
    obtain ⟨_, _, _, _, gc, _, hres, hs, hsub, _⟩ := run.initial
    refine ⟨?_, ?_⟩
    · intro G hG hGr; rw [hres] at hGr; exact absurd hG hGr
    · intro G hG; exact hsub (p3_serv_mem hG)
  have hstep : ∀ t, p3Inv P (run.round t).before → p3Inv P (run.round t).after := by
    intro t ht
    have hv := run.valid t
    split_ifs at hv with hlt
    · obtain ⟨_, _, hu, ha⟩ := hv
      rw [ha]; exact p3_update hu ht
    · obtain ⟨hr, hu, hgr⟩ := hv
      have h1 : p3Inv P (run.round t).afterReset := by
        rcases hr with ⟨_, hc⟩ | ⟨_, he⟩
        · exact p3_reset hc
        · rw [he]; exact ht
      have h2 : p3Inv P (run.round t).afterUpdate := by
        rcases hu with ⟨_, hu⟩ | ⟨_, hd⟩
        · exact p3_update hu h1
        · obtain ⟨_, _, _, hg, hres, hc, hs, _, _⟩ := hd
          obtain ⟨i1, i2⟩ := h1
          refine ⟨?_, ?_⟩
          · rw [hg, hres, hs]; exact i1
          · rw [hg, hc, hs]; exact i2
      exact p3_gradual hgr h2
  have hb : ∀ t, p3Inv P (run.round t).before := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih => rw [run.continuous n]; exact hstep n ih
  intro t G hG
  obtain ⟨hGg, hGr⟩ := Finset.mem_sdiff.mp hG
  obtain ⟨i1, i2⟩ := hstep t (hb t)
  rw [← i1 G hGg hGr]
  exact i2 G hGg
