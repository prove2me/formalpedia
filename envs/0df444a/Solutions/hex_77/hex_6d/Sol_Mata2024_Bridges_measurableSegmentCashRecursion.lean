-- Prove2me | solution 1 for Mata2024.Bridges.measurableSegmentCashRecursion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:41:23.66254+00:00
-- url     : https://prove2.me/submissions/8c1b63bb-cb37-4cb7-bc86-7e991bd23b37

import Mathlib
open MeasureTheory
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (x : ℝ) (N : Ω → ℕ) (hN : Measurable N)
    (J : ℕ → Ω → ℝ) (hJ : ∀ n, Measurable (J n))
    (l r L R : ℕ → ℝ × Ω → ℝ)
    (hl : ∀ n, Measurable (l n)) (hr : ∀ n, Measurable (r n))
    (hL : ∀ n, Measurable (L n)) (hR : ∀ n, Measurable (R n)) :
    let z (n : ℕ) (ω : Ω) : ℝ := Nat.rec x (fun j y => y+J j ω-l j (y,ω)+r j (y,ω)) n
    Measurable (fun ω => (∑ j ∈ Finset.range (N ω),l j (z j ω,ω))+L (N ω) (z (N ω) ω,ω)) ∧
      Measurable (fun ω => (∑ j ∈ Finset.range (N ω),r j (z j ω,ω))+R (N ω) (z (N ω) ω,ω)) := by
  dsimp only
  let z (n : ℕ) (ω : Ω) : ℝ := Nat.rec x (fun j y => y+J j ω-l j (y,ω)+r j (y,ω)) n
  have hmZ (n : ℕ) : Measurable (z n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hi := ih.prodMk measurable_id
      exact ((ih.add (hJ n)).sub ((hl n).comp hi)).add ((hr n).comp hi)
  have he (f g : ℕ → ℝ×Ω → ℝ) (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n)) :
      Measurable (fun ω => (∑ j ∈ Finset.range (N ω),f j (z j ω,ω))+g (N ω) (z (N ω) ω,ω)) := by
    let V (a : ℕ×Ω) := (∑ j ∈ Finset.range a.1,f j (z j a.2,a.2))+g a.1 (z a.1 a.2,a.2)
    have hV : Measurable V := by
      apply measurable_from_prod_countable_right
      intro n
      change Measurable (fun ω => (∑ j ∈ Finset.range n,f j (z j ω,ω))+g n (z n ω,ω))
      exact (Finset.measurable_sum _ fun j _ => (hf j).comp ((hmZ j).prodMk measurable_id)).add
        ((hg n).comp ((hmZ n).prodMk measurable_id))
    exact hV.comp (hN.prodMk measurable_id)
  exact ⟨he l L hl hL,he r R hr hR⟩
