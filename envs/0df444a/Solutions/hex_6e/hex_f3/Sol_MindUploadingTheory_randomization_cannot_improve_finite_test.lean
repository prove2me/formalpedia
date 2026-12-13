-- Prove2me | solution 1 for MindUploadingTheory.randomization_cannot_improve_finite_test
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T10:54:09.053768+00:00
-- url     : https://prove2.me/submissions/c03ab3bf-58c7-4a2b-a59f-c244744beb7e

import Definitions.hex_05.hex_5d.Def_MUT_FiniteTestProblems
import Definitions.hex_ad.hex_c8.Def_MUT_SuccinctTestProblems
open scoped BigOperators
namespace MindUploadingTheory

theorem rand_F_congr (d : FiniteTestData) (σ σ' : FiniteTestPolicy d) :
    ∀ (n : ℕ) (h : List ℕ), (∀ g, h.length < g.length → h <+: g → σ g = σ' g) →
      ∀ s, finiteTestValue d σ n h s = finiteTestValue d σ' n h s := by
  intro n
  induction n with
  | zero => intro h _ s; simp [finiteTestValue]
  | succ n ih =>
    intro h hag s
    by_cases hs : d.alarm.getD s.val false = true
    · simp only [finiteTestValue]; rw [if_pos hs, if_pos hs]
    · simp only [finiteTestValue, hs]
      simp only [Bool.false_eq_true, if_false]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hag (h ++ [d.obs.getD s.val 0]) (by simp) (List.prefix_append _ _),
        ih (h ++ [d.obs.getD s.val 0]) (fun g hg hp => hag g (by simp at hg; omega)
          ((List.prefix_append _ _).trans hp))]

theorem rand_swap1 {ι A T : Type} [Fintype A] [Fintype T] (S : Finset ι) (ws : ι → ℚ)
    (c : A → ℚ) (P : ι → A → T → ℚ) (R : T → ℚ) :
    ∑ s ∈ S, ws s * ∑ a, ∑ t, c a * P s a t * R t
      = ∑ a, c a * ∑ t, (∑ s ∈ S, ws s * P s a t) * R t := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem rand_swap2 {ι T : Type} [Fintype T] (S : Finset ι) (ws : ι → ℚ)
    (P : ι → T → ℚ) (R : T → ℚ) :
    ∑ s ∈ S, ws s * ∑ t, P s t * R t = ∑ t, (∑ s ∈ S, ws s * P s t) * R t := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem rand_Q (d : FiniteTestData) (hd : ValidFiniteTest d)
    (π : RandomizedFiniteTestPolicy d) (hπ : ValidRandomizedFiniteTestPolicy d π) :
    ∀ (n : ℕ) (h : List ℕ) (w : Fin d.states → ℚ), ∃ σ : FiniteTestPolicy d,
      ∑ s, w s * randomizedFiniteTestValue d π n h s ≤ ∑ s, w s * finiteTestValue d σ n h s := by
  intro n
  induction n with
  | zero =>
    intro h w
    exact ⟨fun _ => ⟨0, hd.2.1⟩, by simp [randomizedFiniteTestValue, finiteTestValue]⟩
  | succ n ih =>
    intro h w
    classical
    let w' : Fin d.states → ℚ := fun s => if d.alarm.getD s.val false then 0 else w s
    let g : Fin d.states → ℕ := fun s => d.obs.getD s.val 0
    let T : Finset ℕ := Finset.univ.image g
    let W : ℕ → Fin d.actions → Fin d.states → ℚ := fun o a t =>
      ∑ s ∈ Finset.univ.filter (fun s => g s = o),
        w' s * finiteTestProbability d s.val a.val t.val
    have ih' : ∀ o (a : Fin d.actions), ∃ σ : FiniteTestPolicy d,
        ∑ t, W o a t * randomizedFiniteTestValue d π n (h ++ [o]) t
          ≤ ∑ t, W o a t * finiteTestValue d σ n (h ++ [o]) t := fun o a => ih _ _
    choose τ hτ using ih'
    let Y : ℕ → Fin d.actions → ℚ := fun o a =>
      ∑ t, W o a t * finiteTestValue d (τ o a) n (h ++ [o]) t
    have hA : ∀ o, ∃ a0, ∀ a, Y o a ≤ Y o a0 := fun o => by
      obtain ⟨a0, _, h0⟩ := Finset.exists_max_image Finset.univ (Y o)
        ⟨⟨0, hd.2.1⟩, Finset.mem_univ _⟩
      exact ⟨a0, fun a => h0 a (Finset.mem_univ _)⟩
    choose A hA using hA
    let σ : FiniteTestPolicy d := fun g' =>
      if g'.length = h.length + 1 ∧ h <+: g' then A (g'.getD h.length 0)
      else τ (g'.getD h.length 0) (A (g'.getD h.length 0)) g'
    refine ⟨σ, ?_⟩
    have hσ1 : ∀ o, σ (h ++ [o]) = A o := by
      intro o
      simp [σ]
    have hσ2 : ∀ o t, finiteTestValue d σ n (h ++ [o]) t
        = finiteTestValue d (τ o (A o)) n (h ++ [o]) t := by
      intro o t
      apply rand_F_congr
      intro g' hl hp
      obtain ⟨k, rfl⟩ := hp
      have hk : k ≠ [] := by
        rintro rfl; simp at hl
      obtain ⟨x, k', rfl⟩ := List.exists_cons_of_ne_nil hk
      simp [σ]
    have hsplit : ∀ (V : Fin d.states → ℚ) (Z : Fin d.states → ℚ),
        (∀ s, ¬ d.alarm.getD s.val false = true → V s = Z s) →
        (∀ s, d.alarm.getD s.val false = true → V s = 1) →
        ∑ s, w s * V s = ∑ s, (if d.alarm.getD s.val false then w s else 0) + ∑ s, w' s * Z s := by
      intro V Z h1 h2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : d.alarm.getD s.val false = true
      · simp only [w']; rw [if_pos hs, if_pos hs, h2 s hs]; ring
      · simp only [w']; rw [if_neg hs, if_neg hs, h1 s hs]; ring
    let Yr : Fin d.states → ℚ := fun s =>
      ∑ a, ∑ t, π (h ++ [g s]) a * finiteTestProbability d s.val a.val t.val *
        randomizedFiniteTestValue d π n (h ++ [g s]) t
    let Yf : Fin d.states → ℚ := fun s =>
      ∑ t, finiteTestProbability d s.val (σ (h ++ [g s])).val t.val *
        finiteTestValue d σ n (h ++ [g s]) t
    have e1 := hsplit (randomizedFiniteTestValue d π (n+1) h) Yr
      (fun s hs => by simp only [randomizedFiniteTestValue, Yr, g]; rw [if_neg hs])
      (fun s hs => by simp only [randomizedFiniteTestValue]; rw [if_pos hs])
    have e2 := hsplit (finiteTestValue d σ (n+1) h) Yf
      (fun s hs => by simp only [finiteTestValue, Yf, g]; rw [if_neg hs])
      (fun s hs => by simp only [finiteTestValue]; rw [if_pos hs])
    rw [e1, e2]
    refine add_le_add (le_refl _) ?_
    have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin d.states)), g s ∈ T :=
      fun s hs => Finset.mem_image_of_mem _ hs
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun s => w' s * Yr s),
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun s => w' s * Yf s)]
    refine Finset.sum_le_sum fun o _ => ?_
    have hR : ∑ s ∈ Finset.univ.filter (fun s => g s = o), w' s * Yr s
        = ∑ a, π (h ++ [o]) a * ∑ t, W o a t * randomizedFiniteTestValue d π n (h ++ [o]) t := by
      rw [← rand_swap1 (Finset.univ.filter (fun s => g s = o)) w'
        (fun a => π (h ++ [o]) a)
        (fun s a t => finiteTestProbability d s.val a.val t.val)
        (fun t => randomizedFiniteTestValue d π n (h ++ [o]) t)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have : g s = o := (Finset.mem_filter.mp hs).2
      simp only [Yr, this]
    have hF : ∑ s ∈ Finset.univ.filter (fun s => g s = o), w' s * Yf s
        = Y o (A o) := by
      have := rand_swap2 (Finset.univ.filter (fun s => g s = o)) w'
        (fun s t => finiteTestProbability d s.val (A o).val t.val)
        (fun t => finiteTestValue d (τ o (A o)) n (h ++ [o]) t)
      simp only [Y, W]
      rw [← this]
      refine Finset.sum_congr rfl fun s hs => ?_
      have : g s = o := (Finset.mem_filter.mp hs).2
      simp only [Yf, this, hσ1, hσ2]
    rw [hR, hF]
    calc ∑ a, π (h ++ [o]) a * ∑ t, W o a t * randomizedFiniteTestValue d π n (h ++ [o]) t
        ≤ ∑ a, π (h ++ [o]) a * Y o a :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hτ o a) (hπ.1 _ _)
      _ ≤ ∑ a, π (h ++ [o]) a * Y o (A o) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hA o a) (hπ.1 _ _)
      _ = Y o (A o) := by rw [← Finset.sum_mul, hπ.2, one_mul]

end MindUploadingTheory

theorem solution
    (d : MindUploadingTheory.FiniteTestData) (hd : MindUploadingTheory.ValidFiniteTest d)
    (pi : MindUploadingTheory.RandomizedFiniteTestPolicy d)
    (hpi : MindUploadingTheory.ValidRandomizedFiniteTestPolicy d pi) :
    ∃ sigma : MindUploadingTheory.FiniteTestPolicy d,
      MindUploadingTheory.randomizedFiniteTestInitialValue d pi ≤
        MindUploadingTheory.finiteTestInitialValue d sigma := by
  have hi : d.initial < d.states := hd.2.2.2.1
  obtain ⟨σ, hσ⟩ := MindUploadingTheory.rand_Q d hd pi hpi d.horizon []
    (fun s => if s.val = d.initial then 1 else 0)
  refine ⟨σ, ?_⟩
  simp only [MindUploadingTheory.randomizedFiniteTestInitialValue,
    MindUploadingTheory.finiteTestInitialValue, hi, dite_true]
  have key : ∀ f : Fin d.states → ℚ,
      ∑ s, (if s.val = d.initial then (1:ℚ) else 0) * f s = f ⟨d.initial, hi⟩ := by
    intro f
    rw [Finset.sum_eq_single ⟨d.initial, hi⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ d.initial := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  rw [key, key] at hσ
  exact hσ
