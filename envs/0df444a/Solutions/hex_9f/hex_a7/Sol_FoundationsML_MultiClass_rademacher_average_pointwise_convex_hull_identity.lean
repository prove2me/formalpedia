-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_average_pointwise_convex_hull_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:47.276442+00:00
-- url     : https://prove2.me/submissions/4a553242-14b2-478e-8922-a168394edfa7

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Filter Topology

theorem solution {S : Type} (H : Set (S → ℝ)) (n : ℕ) (X : Fin n → S) :
    let C : Set (S → ℝ) := {f | ∃ fN : ℕ → S → ℝ,
        (∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x))) ∧
        ∀ N, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, h j ∈ H) ∧ fN N = ∑ j, w j • h j}
    (∀ a : Fin n → ℝ,
      (⨆ f ∈ C, ENNReal.ofReal |∑ i, a i * f (X i)|) =
        ⨆ h ∈ H, ENNReal.ofReal |∑ i, a i * h (X i)|) ∧
    ((2 ^ n : ENNReal)⁻¹ * ∑ ε : Fin n → Bool,
        ⨆ f ∈ C, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, (if ε i then (1 : ℝ) else -1) * f (X i)|) =
      (2 ^ n : ENNReal)⁻¹ * ∑ ε : Fin n → Bool,
        ⨆ h ∈ H, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, (if ε i then (1 : ℝ) else -1) * h (X i)| := by
  intro C
  have key : ∀ a : Fin n → ℝ,
      (⨆ f ∈ C, ENNReal.ofReal |∑ i, a i * f (X i)|) =
        ⨆ h ∈ H, ENNReal.ofReal |∑ i, a i * h (X i)| := by
    intro a
    have hHle : ∀ g ∈ H, ENNReal.ofReal |∑ i, a i * g (X i)| ≤
        ⨆ h ∈ H, ENNReal.ofReal |∑ i, a i * h (X i)| := fun g hg =>
      le_iSup₂_of_le (f := fun h (_ : h ∈ H) => ENNReal.ofReal |∑ i, a i * h (X i)|) g hg le_rfl
    generalize hMdef : (⨆ h ∈ H, ENNReal.ofReal |∑ i, a i * h (X i)|) = M at hHle ⊢
    apply le_antisymm
    · refine iSup₂_le fun f hf => ?_
      obtain ⟨fN, hlim, hconv⟩ := hf
      have ht : Tendsto (fun N => ENNReal.ofReal |∑ i, a i * fN N (X i)|) atTop
          (𝓝 (ENNReal.ofReal |∑ i, a i * f (X i)|)) := by
        apply ENNReal.tendsto_ofReal
        apply Tendsto.abs
        apply tendsto_finsetSum
        intro i _
        exact (hlim (X i)).const_mul (a i)
      refine le_of_tendsto' ht fun N => ?_
      rcases eq_or_ne M ⊤ with hT | hT
      · rw [hT]; exact le_top
      obtain ⟨m, w, h, hw0, hw1, hH, hfN⟩ := hconv N
      have hc : ∀ j, |∑ i, a i * h j (X i)| ≤ M.toReal := by
        intro j
        exact (ENNReal.ofReal_le_iff_le_toReal hT).1 (hHle (h j) (hH j))
      have heq : ∑ i, a i * fN N (X i) = ∑ j, w j * ∑ i, a i * h j (X i) := by
        rw [hfN]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hb : |∑ i, a i * fN N (X i)| ≤ M.toReal := by
        rw [heq]
        calc |∑ j, w j * ∑ i, a i * h j (X i)|
            ≤ ∑ j, |w j * ∑ i, a i * h j (X i)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, w j * |∑ i, a i * h j (X i)| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (hw0 j)]
          _ ≤ ∑ j, w j * M.toReal :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hw0 j)
          _ = M.toReal := by rw [← Finset.sum_mul, hw1, one_mul]
      calc ENNReal.ofReal |∑ i, a i * fN N (X i)| ≤ ENNReal.ofReal M.toReal :=
            ENNReal.ofReal_le_ofReal hb
        _ = M := ENNReal.ofReal_toReal hT
    · rw [← hMdef]
      refine iSup₂_le fun h hh => ?_
      have hC : h ∈ C := by
        refine ⟨fun _ => h, fun x => tendsto_const_nhds, fun N => ⟨1, fun _ => 1, fun _ => h,
          fun _ => zero_le_one, by simp, fun _ => hh, by simp⟩⟩
      exact le_iSup₂_of_le (f := fun (f : S → ℝ) (_ : f ∈ C) => ENNReal.ofReal |∑ i, a i * f (X i)|) h hC le_rfl
  refine ⟨key, ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  have := key (fun i => (n : ℝ)⁻¹ * (if ε i then (1 : ℝ) else -1))
  simp only [Finset.mul_sum, ← mul_assoc]
  exact this
