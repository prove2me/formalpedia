-- Prove2me | solution 1 for MindUpload.TandemTotals.exactTandemDeadlinesV2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:26:54.347412+00:00
-- url     : https://prove2.me/submissions/b1399440-c68c-4b13-bde9-7a91a9465478

import Definitions.hex_b6.hex_97.Def_MindUpload_TandemTotals_ProfileFinish
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.Ring

namespace MindUpload.TandemTotals

private lemma finish_succ_tandem (f g : ℕ → ℕ) (i : ℕ) :
    finish f g (i + 1) = max (f (i + 1)) (finish f g i) + (g (i + 1) - g i) := rfl

private lemma mono_of_step_tandem {n : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ i, i < n → f i ≤ f (i + 1)) :
    ∀ d a : ℕ, a + d ≤ n → f a ≤ f (a + d) := by
  intro d
  induction d with
  | zero =>
    intro a _
    simp
  | succ d ih =>
    intro a ha
    have hi := hstep (a + d) (by omega)
    have ih' := ih a (by omega)
    show f a ≤ f ((a + d) + 1)
    exact le_trans ih' hi

private lemma profile_mono_le_tandem {n cap total : ℕ} {f : ℕ → ℕ}
    (hf : Profile n cap total f) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    f a ≤ f b := by
  obtain ⟨_, _, hstep⟩ := hf
  have h := mono_of_step_tandem (fun i hi => (hstep i hi).1) (b - a) a (by omega)
  rwa [Nat.add_sub_cancel' hab] at h

private lemma profile_dist_le_tandem {n cap total : ℕ} {f : ℕ → ℕ}
    (hf : Profile n cap total f) :
    ∀ d a : ℕ, a + d ≤ n → f (a + d) - f a ≤ d * cap := by
  obtain ⟨_, _, hstep⟩ := hf
  intro d
  induction d with
  | zero =>
    intro a _
    simp
  | succ d ih =>
    intro a ha
    have hi := (hstep (a + d) (by omega)).2
    have ih' := ih a (by omega)
    have hmono : f a ≤ f (a + d) :=
      mono_of_step_tandem (fun i hi => (hstep i hi).1) d a (by omega)
    have heq : (d + 1) * cap = d * cap + cap := by ring
    rw [heq]
    show f ((a + d) + 1) - f a ≤ d * cap + cap
    omega

private lemma profile_lower_tandem {n cap total : ℕ} {f : ℕ → ℕ}
    (hf : Profile n cap total f) {k : ℕ} (hk : k ≤ n) :
    total - (n - k) * cap ≤ f k := by
  have hn : f n = total := hf.2.1
  have hdist := profile_dist_le_tandem hf (n - k) k (by omega)
  rw [Nat.add_sub_cancel' hk, hn] at hdist
  omega

private lemma profile_le_min_tandem {n cap total : ℕ} {f : ℕ → ℕ}
    (hf : Profile n cap total f) {k : ℕ} (hk : k ≤ n) :
    f k ≤ min total (k * cap) := by
  have hle_total : f k ≤ total := by
    have h := profile_mono_le_tandem hf hk (le_refl n)
    rw [hf.2.1] at h
    exact h
  have hle_cap : f k ≤ k * cap := by
    have hdist := profile_dist_le_tandem hf k 0 (by omega)
    simpa [hf.1] using hdist
  omega

private lemma finish_ge_tandem {n : ℕ} {f g : ℕ → ℕ}
    (hgmono : ∀ a b : ℕ, a ≤ b → b ≤ n → g a ≤ g b) (i : ℕ) :
    ∀ m : ℕ, i < m → m ≤ n → f (i + 1) + (g m - g i) ≤ finish f g m := by
  intro m
  induction m with
  | zero =>
    intro hi _
    omega
  | succ m ih =>
    intro him hmn
    rw [finish_succ_tandem]
    by_cases h : i < m
    · have ih' := ih h (by omega)
      have hg1 : g i ≤ g m := hgmono i m (le_of_lt h) (by omega)
      have hg2 : g m ≤ g (m + 1) := hgmono m (m + 1) (Nat.le_succ m) (by omega)
      have hmax : finish f g m ≤ max (f (m + 1)) (finish f g m) := le_max_right _ _
      omega
    · have hieq : i = m := by omega
      subst hieq
      have hmax : f (i + 1) ≤ max (f (i + 1)) (finish f g i) := le_max_left _ _
      omega

private lemma finish_add_suffix_le_tandem {n D : ℕ} {f g : ℕ → ℕ}
    (hgmono : ∀ a b : ℕ, a ≤ b → b ≤ n → g a ≤ g b)
    (hterm : ∀ i : ℕ, i < n → f (i + 1) + (g n - g i) ≤ D)
    (hgn : g n ≤ D) :
    ∀ m : ℕ, m ≤ n → finish f g m + (g n - g m) ≤ D := by
  intro m
  induction m with
  | zero =>
    intro _
    show finish f g 0 + (g n - g 0) ≤ D
    rw [show finish f g 0 = 0 from rfl]
    omega
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    rw [finish_succ_tandem]
    have hg1 : g m ≤ g (m + 1) := hgmono m (m + 1) (Nat.le_succ m) (by omega)
    have hg2 : g (m + 1) ≤ g n := hgmono (m + 1) n (by omega) (le_refl n)
    have ht := hterm m (by omega)
    rcases le_total (f (m + 1)) (finish f g m) with hle | hle
    · rw [max_eq_right hle]
      omega
    · rw [max_eq_left hle]
      omega

private lemma finish_le_tandem {n D : ℕ} {f g : ℕ → ℕ}
    (hgmono : ∀ a b : ℕ, a ≤ b → b ≤ n → g a ≤ g b)
    (hterm : ∀ i : ℕ, i < n → f (i + 1) + (g n - g i) ≤ D)
    (hgn : g n ≤ D) :
    finish f g n ≤ D := by
  have h := finish_add_suffix_le_tandem hgmono hterm hgn n (le_refl n)
  omega

private lemma profile_early_tandem {n cap total : ℕ} (h : total ≤ n * cap) :
    Profile n cap total (fun k => min total (k * cap)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · show min total (n * cap) = total
    exact min_eq_left h
  · intro i _
    have heq : (i + 1) * cap = i * cap + cap := by ring
    show min total (i * cap) ≤ min total ((i + 1) * cap) ∧
      min total ((i + 1) * cap) ≤ min total (i * cap) + cap
    rw [heq]
    constructor <;> omega

private lemma profile_late_tandem {n cap total : ℕ} (h : total ≤ n * cap) :
    Profile n cap total (fun k => total - (n - k) * cap) := by
  refine ⟨?_, ?_, ?_⟩
  · show total - (n - 0) * cap = 0
    have h0 : total - n * cap = 0 := Nat.sub_eq_zero_iff_le.mpr h
    simpa using h0
  · show total - (n - n) * cap = total
    simp
  · intro i hi
    have heq1 : n - i = (n - (i + 1)) + 1 := by omega
    have heq : (n - i) * cap = (n - (i + 1)) * cap + cap := by
      rw [heq1]
      ring
    show total - (n - i) * cap ≤ total - (n - (i + 1)) * cap ∧
      total - (n - (i + 1)) * cap ≤ (total - (n - i) * cap) + cap
    rw [heq]
    omega

end MindUpload.TandemTotals

open MindUpload.TandemTotals

theorem solution (n capA capB totalA totalB deadline : ℕ)
    (hA : totalA ≤ n * capA) (hB : totalB ≤ n * capB) :
    ((∃ f g : ℕ → ℕ, Profile n capA totalA f ∧ Profile n capB totalB g ∧
        Meets n deadline f g) ↔
      ∀ i, i < n →
        (totalA - (n - (i + 1)) * capA) + (totalB - min totalB (i * capB)) ≤ deadline) ∧
    ((∀ f g : ℕ → ℕ, Profile n capA totalA f → Profile n capB totalB g →
        Meets n deadline f g) ↔
      ∀ i, i < n →
        min totalA ((i + 1) * capA) + (totalB - (totalB - (n - i) * capB)) ≤ deadline) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Best case, forward: a meeting pair forces each best-case bound.
    rintro ⟨f, g, hf, hg, hmeet⟩
    have hgmono : ∀ a b : ℕ, a ≤ b → b ≤ n → g a ≤ g b :=
      fun a b hab hb => profile_mono_le_tandem hg hab hb
    have hgn : g n = totalB := hg.2.1
    have hmeet' : finish f g n ≤ deadline := hmeet
    intro i hi
    have hge := finish_ge_tandem (f := f) (g := g) hgmono i n hi (le_refl n)
    have hflow := profile_lower_tandem hf (show i + 1 ≤ n by omega)
    have hgup := profile_le_min_tandem hg (show i ≤ n by omega)
    omega
  · -- Best case, reverse: late A profile and early B profile meet the deadline.
    intro hcond
    refine ⟨fun k => totalA - (n - k) * capA, fun k => min totalB (k * capB),
      profile_late_tandem hA, profile_early_tandem hB, ?_⟩
    show finish (fun k => totalA - (n - k) * capA) (fun k => min totalB (k * capB)) n ≤ deadline
    apply finish_le_tandem
    · intro a b hab hb
      exact profile_mono_le_tandem (profile_early_tandem hB) hab hb
    · intro i hi
      show (totalA - (n - (i + 1)) * capA) +
          (min totalB (n * capB) - min totalB (i * capB)) ≤ deadline
      rw [min_eq_left hB]
      exact hcond i hi
    · show min totalB (n * capB) ≤ deadline
      rw [min_eq_left hB]
      by_cases hn : n = 0
      · subst hn
        simp at hB
        omega
      · have h0 := hcond 0 (by omega)
        simp at h0
        omega
  · -- Worst case, forward: early A and late B profiles realise each bound.
    intro hall i hi
    have hf : Profile n capA totalA (fun k => min totalA (k * capA)) :=
      profile_early_tandem hA
    have hg : Profile n capB totalB (fun k => totalB - (n - k) * capB) :=
      profile_late_tandem hB
    have hgmono : ∀ a b : ℕ, a ≤ b → b ≤ n →
        (fun k => totalB - (n - k) * capB) a ≤ (fun k => totalB - (n - k) * capB) b :=
      fun a b hab hb => profile_mono_le_tandem hg hab hb
    have hmeet := hall (fun k => min totalA (k * capA))
      (fun k => totalB - (n - k) * capB) hf hg
    have hmeet' : finish (fun k => min totalA (k * capA))
        (fun k => totalB - (n - k) * capB) n ≤ deadline := hmeet
    have hge := finish_ge_tandem (f := fun k => min totalA (k * capA))
      (g := fun k => totalB - (n - k) * capB) hgmono i n hi (le_refl n)
    refine le_trans ?_ hmeet'
    simpa using hge
  · -- Worst case, reverse: every pair is bounded term by term.
    intro hcond f g hf hg
    have hgmono : ∀ a b : ℕ, a ≤ b → b ≤ n → g a ≤ g b :=
      fun a b hab hb => profile_mono_le_tandem hg hab hb
    have hgn : g n = totalB := hg.2.1
    show finish f g n ≤ deadline
    apply finish_le_tandem hgmono
    · intro i hi
      have hfup := profile_le_min_tandem hf (show i + 1 ≤ n by omega)
      have hglow := profile_lower_tandem hg (show i ≤ n by omega)
      have hc := hcond i hi
      omega
    · rw [hgn]
      by_cases hn : n = 0
      · subst hn
        simp at hB
        omega
      · have hc0 := hcond 0 (by omega)
        have heq : (n - 0) * capB = n * capB := by simp
        rw [heq] at hc0
        omega
