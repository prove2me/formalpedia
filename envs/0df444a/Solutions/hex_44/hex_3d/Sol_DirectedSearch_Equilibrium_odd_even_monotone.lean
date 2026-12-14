-- Prove2me | solution 1 for DirectedSearch.Equilibrium.odd_even_monotone
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:36.329501+00:00
-- url     : https://prove2.me/submissions/48ed7cd4-b4e4-4e47-ad8c-d037b4e476fd

import Mathlib
import Definitions.hex_38.hex_1b.Def_DirectedSearch_Equilibrium_Setting

open MeasureTheory DirectedSearch.Equilibrium
open DirectedSearch.Approx (tailInt tailMass)

section
variable {ι : Type} [Fintype ι] {δ : ℝ} {lam τ σ : ι → ℝ} {F : ι → Measure ℝ} {t s : ℝ}

private lemma response_balance (hδ : 0 < δ) (hlam : ∀ i, 0 ≤ lam i)
    (hprob : ∀ i, IsProbabilityMeasure (F i)) (hint : ∀ i, Integrable id (F i))
    (ht : t = ownU δ lam τ F t) :
    t * δ = ∑ i, lam i * ∫ u in Set.Ici (max t (τ i)), u - t ∂F i := by
  have hd : 0 < δ + ∑ i, lam i * tailMass (F i) (max t (τ i)) :=
    add_pos_of_pos_of_nonneg hδ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hlam i) ENNReal.toReal_nonneg)
  rw [ownU, eq_div_iff hd.ne', mul_add] at ht
  rw [eq_sub_of_add_eq ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ := hprob i
  have hi : Integrable (fun u : ℝ => u) ((F i).restrict (Set.Ici (max t (τ i)))) :=
    (hint i).restrict
  rw [integral_sub hi (integrable_const t), setIntegral_const, smul_eq_mul,
    measureReal_def, tailMass, tailInt]
  ring

private lemma response_nonneg (hδ : 0 < δ) (hlam : ∀ i, 0 ≤ lam i)
    (hprob : ∀ i, IsProbabilityMeasure (F i)) (hint : ∀ i, Integrable id (F i))
    (ht : t = ownU δ lam τ F t) : 0 ≤ t := by
  apply nonneg_of_mul_nonneg_left _ hδ
  rw [response_balance hδ hlam hprob hint ht]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) ?_
  exact setIntegral_nonneg measurableSet_Ici fun u hu =>
    sub_nonneg.mpr ((le_max_left t (τ i)).trans hu)

private lemma response_antitone (hδ : 0 < δ) (hlam : ∀ i, 0 ≤ lam i)
    (hprob : ∀ i, IsProbabilityMeasure (F i)) (hint : ∀ i, Integrable id (F i))
    (h : τ ≤ σ) (ht : t = ownU δ lam τ F t) (hs : s = ownU δ lam σ F s) : s ≤ t := by
  by_contra! hts
  apply (mul_lt_mul_of_pos_right hts hδ).not_ge
  rw [response_balance hδ hlam hprob hint hs, response_balance hδ hlam hprob hint ht]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hlam i)
  let _ := hprob i
  have hsub (c : ℝ) : Integrable (fun u : ℝ => u - c) (F i) :=
    (hint i).sub (integrable_const c)
  calc
    _ ≤ ∫ u in Set.Ici (max s (σ i)), u - t ∂F i :=
      integral_mono (hsub s).restrict (hsub t).restrict fun u => sub_le_sub_left hts.le u
    _ ≤ _ := by
      refine setIntegral_mono_set (hsub t).integrableOn ?_ ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ici fun u hu =>
          sub_nonneg.mpr ((le_max_left t (τ i)).trans hu)
      · exact Filter.Eventually.of_forall fun u hu => (max_le_max hts.le (h i)).trans hu

end

theorem solution {M W : Type} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (mk : Market M W) (hmk : mk.Standing) (lamM : M → W → ℝ) (lamW : W → M → ℝ)
    (hlamM : ∀ m w, 0 ≤ lamM m w) (hlamW : ∀ w m, 0 ≤ lamW w m)
    (seq : ℕ → (M → ℝ) × (W → ℝ)) (hseq : IsBRSequence mk lamM lamW seq) :
    (∀ k : ℕ, seq (2 * k + 3) ≤ seq (2 * k + 1)) ∧ (∀ k : ℕ, seq (2 * k) ≤ seq (2 * k + 2)) := by
  have rev (i j : ℕ) (h : seq i ≤ seq j) : seq (j + 1) ≤ seq (i + 1) :=
    ⟨fun m => response_antitone hmk.delta_pos (hlamM m) (hmk.prob m) (hmk.integrable m)
      h.2 ((hseq.2 i).1 m) ((hseq.2 j).1 m),
     fun w => response_antitone hmk.delta_pos (hlamW w) (fun m => hmk.prob m w)
      (fun m => hmk.integrable m w) h.1 ((hseq.2 i).2 w) ((hseq.2 j).2 w)⟩
  have ev (k : ℕ) : seq (2 * k) ≤ seq (2 * k + 2) := by
    induction k with
    | zero =>
      rw [Nat.mul_zero, hseq.1]
      exact ⟨fun m => response_nonneg hmk.delta_pos (hlamM m) (hmk.prob m) (hmk.integrable m)
        ((hseq.2 1).1 m),
        fun w => response_nonneg hmk.delta_pos (hlamW w) (fun m => hmk.prob m w)
          (fun m => hmk.integrable m w) ((hseq.2 1).2 w)⟩
    | succ k ih =>
      rw [Nat.mul_succ]
      exact rev _ _ (rev _ _ ih)
  exact ⟨fun k => rev _ _ (ev k), ev⟩
