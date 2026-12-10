-- Prove2me | solution 1 for MindUpload.TandemTotals.existsMeets_mono_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:57:30.194459+00:00
-- url     : https://prove2.me/submissions/20cbd50c-8228-4948-98ff-ecc522827467

import Definitions.hex_b6.hex_97.Def_MindUpload_TandemTotals_ProfileFinish
import Mathlib.Data.Nat.Init

open MindUpload.TandemTotals

theorem solution (n capA capB totalA totalA' totalB totalB' deadline : ℕ)
    (hA : totalA ≤ n * capA) (hA' : totalA' ≤ n * capA)
    (hB : totalB ≤ n * capB) (hB' : totalB' ≤ n * capB)
    (hleA : totalA ≤ totalA') (hleB : totalB ≤ totalB') :
    ((∃ f g : ℕ → ℕ, Profile n capA totalA' f ∧ Profile n capB totalB g ∧
        Meets n deadline f g) →
      (∃ f g : ℕ → ℕ, Profile n capA totalA f ∧ Profile n capB totalB g ∧
        Meets n deadline f g)) ∧
    ((∃ f g : ℕ → ℕ, Profile n capA totalA f ∧ Profile n capB totalB' g ∧
        Meets n deadline f g) →
      (∃ f g : ℕ → ℕ, Profile n capA totalA f ∧ Profile n capB totalB g ∧
        Meets n deadline f g)) := by
  have fmono : ∀ (f f' g g' : ℕ → ℕ), (∀ i, f' i ≤ f i) →
      (∀ i, i < n → g' (i+1) - g' i ≤ g (i+1) - g i) → ∀ i, i ≤ n → finish f' g' i ≤ finish f g i := by
    intro f f' g g' hf hg i
    induction i with
    | zero => intro _; simp [finish]
    | succ i ih =>
      intro hi
      simp only [finish]
      have := hf (i+1); have := hg i (by omega); have := ih (by omega)
      omega
  have trunc : ∀ (cap total total' : ℕ) (f : ℕ → ℕ), total ≤ total' →
      Profile n cap total' f → Profile n cap total (fun i => min (f i) total) := by
    rintro cap total total' f hle ⟨h0, hn, hs⟩
    refine ⟨by simp [h0], by simp [hn, hle], ?_⟩
    intro i hi
    obtain ⟨a, b⟩ := hs i hi
    show min (f i) total ≤ min (f (i+1)) total ∧ min (f (i+1)) total ≤ min (f i) total + cap
    constructor <;> omega
  constructor
  · rintro ⟨f, g, hf, hg, hm⟩
    refine ⟨fun i => min (f i) totalA, g, trunc _ _ _ f hleA hf, hg, ?_⟩
    exact Nat.le_trans (fmono f _ g g (fun i => Nat.min_le_left _ _) (fun i _ => Nat.le_refl _) n (Nat.le_refl n)) hm
  · rintro ⟨f, g, hf, hg, hm⟩
    refine ⟨f, fun i => min (g i) totalB, hf, trunc _ _ _ g hleB hg, ?_⟩
    refine Nat.le_trans (fmono f f g _ (fun i => Nat.le_refl _) (fun i hi => ?_) n (Nat.le_refl n)) hm
    obtain ⟨a, b⟩ := hg.2.2 i hi
    show min (g (i+1)) totalB - min (g i) totalB ≤ g (i+1) - g i
    omega
