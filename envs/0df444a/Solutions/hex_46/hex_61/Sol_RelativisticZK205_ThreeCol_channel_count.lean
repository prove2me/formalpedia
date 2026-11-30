-- Prove2me | solution 1 for RelativisticZK205.ThreeCol.channel_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:35:26.811173+00:00
-- url     : https://prove2.me/submissions/264eb8c8-e06b-469e-8182-fc7782b5565a

import Mathlib
import Definitions.hex_a2.hex_b6.Def_RelativisticZK205_ThreeCol_Simulator

namespace RelativisticZK205.ThreeCol

namespace Wiring
variable {F : BoxFamily} [DecidableEq F.K]

theorem uses_done' (k : F.K) {X Y A B : Type} (outA : A → X) (outB : B → Y) :
    (done (F := F) outA outB).uses k = 0 := by rw [uses]
theorem uses_call' (k : F.K) {X Y A B A' B' : Type} (k' : F.K) (inA : A → F.InA k')
    (inB : B → F.InB k') (updA : A → F.OutA k' → A') (updB : B → F.OutB k' → B')
    (next : Wiring F X Y A' B') :
    (call k' inA inB updA updB next).uses k = (if k' = k then 1 else 0) + next.uses k := by
  rw [uses]
omit [DecidableEq F.K] in
theorem size_done' {X Y A B : Type} (outA : A → X) (outB : B → Y) :
    (done (F := F) outA outB).size = 0 := by rw [size]
omit [DecidableEq F.K] in
theorem size_call' {X Y A B A' B' : Type} (k' : F.K) (inA : A → F.InA k') (inB : B → F.InB k')
    (updA : A → F.OutA k' → A') (updB : B → F.OutB k' → B') (next : Wiring F X Y A' B') :
    (call k' inA inB updA updB next).size = 1 + next.size := by rw [size]

theorem uses_pre (k : F.K) {X Y A B A₀ B₀ : Type} (f : A₀ → A) (g : B₀ → B)
    (w : Wiring F X Y A B) : (w.pre f g).uses k = w.uses k := by
  cases w <;> simp only [pre, uses]

omit [DecidableEq F.K] in
theorem size_pre {X Y A B A₀ B₀ : Type} (f : A₀ → A) (g : B₀ → B)
    (w : Wiring F X Y A B) : (w.pre f g).size = w.size := by
  cases w <;> simp only [pre, size]

theorem uses_comp (k : F.K) {A B A' B' X Y : Type} (w₁ : Wiring F A' B' A B)
    (w₂ : Wiring F X Y A' B') : (w₁.comp w₂).uses k = w₁.uses k + w₂.uses k := by
  induction w₁ generalizing X Y with
  | done outA outB => simp [comp, uses, uses_pre]
  | call k' inA inB updA updB next ih => simp only [comp, uses, ih]; ring

omit [DecidableEq F.K] in
theorem size_comp {A B A' B' X Y : Type} (w₁ : Wiring F A' B' A B)
    (w₂ : Wiring F X Y A' B') : (w₁.comp w₂).size = w₁.size + w₂.size := by
  induction w₁ generalizing X Y with
  | done outA outB => simp [comp, size, size_pre]
  | call k' inA inB updA updB next ih => simp only [comp, size, ih]; ring

end Wiring

theorem cmpStep_counts {C D : Type} (actA : C → Bool) (actB : D → Bool) (k : ℕ) :
    (cmpStep actA actB k).uses SimBox.pr = 2 ∧ (cmpStep actA actB k).uses SimBox.colzk = 0 ∧
    (cmpStep actA actB k).size = 2 := by
  unfold cmpStep
  refine ⟨?_, ?_, ?_⟩
  · erw [Wiring.uses_call', Wiring.uses_call', Wiring.uses_done']; rfl
  · erw [Wiring.uses_call', Wiring.uses_call', Wiring.uses_done']; rfl
  · erw [Wiring.size_call', Wiring.size_call', Wiring.size_done']

theorem done_counts {X Y : Type} :
    (Wiring.done (F := simFamily) (X := X) (Y := Y) (A := X) (B := Y) id id).uses SimBox.pr = 0 ∧
    (Wiring.done (F := simFamily) (X := X) (Y := Y) (A := X) (B := Y) id id).uses SimBox.colzk = 0 ∧
    (Wiring.done (F := simFamily) (X := X) (Y := Y) (A := X) (B := Y) id id).size = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · erw [Wiring.uses_done']
  · erw [Wiring.uses_done']
  · erw [Wiring.size_done']

theorem cmpSteps_counts {C D : Type} (actA : C → Bool) (actB : D → Bool) (ks : List ℕ) :
    (cmpSteps actA actB ks).uses SimBox.pr = 2 * ks.length ∧
    (cmpSteps actA actB ks).uses SimBox.colzk = 0 ∧
    (cmpSteps actA actB ks).size = 2 * ks.length := by
  induction ks with
  | nil => simpa [cmpSteps] using done_counts
  | cons k ks ih =>
    obtain ⟨a1, a2, a3⟩ := cmpStep_counts actA actB k
    simp only [cmpSteps, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · erw [Wiring.uses_comp, a1, ih.1]; ring
    · erw [Wiring.uses_comp, a2, ih.2.1]
    · erw [Wiring.size_comp, a3, ih.2.2]; ring

theorem comparatorW_counts {C D : Type} (actA : C → Bool) (actB : D → Bool) (h : ℕ) :
    (comparatorW actA actB h).uses SimBox.pr = 2 * (h - 1) ∧
    (comparatorW actA actB h).uses SimBox.colzk = 0 ∧
    (comparatorW actA actB h).size = 2 * (h - 1) := by
  obtain ⟨h1, h2, h3⟩ := cmpSteps_counts actA actB (List.range' 1 (h - 1))
  simp only [List.length_range'] at h1 h3
  unfold comparatorW
  refine ⟨?_, ?_, ?_⟩
  · erw [Wiring.uses_pre, Wiring.uses_comp, h1, Wiring.uses_done']; rfl
  · erw [Wiring.uses_pre, Wiring.uses_comp, h2, Wiring.uses_done']
  · erw [Wiring.size_pre, Wiring.size_comp, h3, Wiring.size_done']; rfl

theorem cmpUV_counts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Bool) :
    (cmpUV G u v).uses SimBox.pr = 2 * (Nat.clog 2 n - 1) ∧
    (cmpUV G u v).uses SimBox.colzk = 0 ∧
    (cmpUV G u v).size = 2 * (Nat.clog 2 n - 1) := by
  obtain ⟨h1, h2, h3⟩ := comparatorW_counts (fun s : SimState n => decide (IsValid G s.1))
    (fun t : SimState n => decide (IsValid G t.1)) (Nat.clog 2 n)
  unfold cmpUV
  refine ⟨?_, ?_, ?_⟩
  · erw [Wiring.uses_pre, Wiring.uses_comp, h1, Wiring.uses_done']; rfl
  · erw [Wiring.uses_pre, Wiring.uses_comp, h2, Wiring.uses_done']
  · erw [Wiring.size_pre, Wiring.size_comp, h3, Wiring.size_done']; rfl

theorem channel_count' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (simWiring G).uses SimBox.pr ≤ 8 * Nat.clog 2 n ∧
    (simWiring G).uses SimBox.colzk = 1 ∧
    (simWiring G).size ≤ 8 * Nat.clog 2 n + 1 := by
  have c00 := cmpUV_counts G false false
  have c01 := cmpUV_counts G false true
  have c10 := cmpUV_counts G true false
  have c11 := cmpUV_counts G true true
  have e1 : (colzkStepW G).uses SimBox.pr = 0 := by
    unfold colzkStepW; erw [Wiring.uses_call', Wiring.uses_done']; rfl
  have e2 : (colzkStepW G).uses SimBox.colzk = 1 := by
    unfold colzkStepW; erw [Wiring.uses_call', Wiring.uses_done']; rfl
  have e3 : (colzkStepW G).size = 1 := by
    unfold colzkStepW; erw [Wiring.size_call', Wiring.size_done']
  unfold simWiring preprocessW
  refine ⟨?_, ?_, ?_⟩
  · erw [Wiring.uses_comp, Wiring.uses_pre, Wiring.uses_comp, Wiring.uses_comp, Wiring.uses_comp,
      Wiring.uses_comp, c00.1, c01.1, c10.1, c11.1, Wiring.uses_done', e1]
    omega
  · erw [Wiring.uses_comp, Wiring.uses_pre, Wiring.uses_comp, Wiring.uses_comp, Wiring.uses_comp,
      Wiring.uses_comp, c00.2.1, c01.2.1, c10.2.1, c11.2.1, Wiring.uses_done', e2]
  · erw [Wiring.size_comp, Wiring.size_pre, Wiring.size_comp, Wiring.size_comp, Wiring.size_comp,
      Wiring.size_comp, c00.2.2, c01.2.2, c10.2.2, c11.2.2, Wiring.size_done', e3]
    omega

end RelativisticZK205.ThreeCol


open RelativisticZK205.ThreeCol in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (simWiring G).uses SimBox.pr ≤ 8 * Nat.clog 2 n ∧
    (simWiring G).uses SimBox.colzk = 1 ∧
    (simWiring G).size ≤ 8 * Nat.clog 2 n + 1 := channel_count' G
