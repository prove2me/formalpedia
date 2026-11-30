-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_loss_rademacher_expected_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:28:07.181907+00:00
-- url     : https://prove2.me/submissions/e0daad30-9aef-4c26-82cc-a03be6cf7ad5

import Theorems.hex_a9.hex_c1.Thm_FoundationsML_MultiClass_margin_loss_rademacher_le_proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory FoundationsML.MultiClass

namespace MLExp

lemma mlf_mem (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) : MarginLossFunction ρ t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_rfl⟩
  · constructor
    · have : t / ρ ≤ 1 := (div_le_one hρ).2 h2
      linarith
    · have : 0 < t / ρ := div_pos (lt_of_not_ge h1) hρ
      linarith
  · exact ⟨le_rfl, by norm_num⟩

lemma sgn_sum_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have h : ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) =
      ∑ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) :=
    (Fintype.sum_bijective (fun σ j => !σ j)
      (Function.Involutive.bijective fun σ => funext fun j => Bool.not_not _) _ _
      fun _ => rfl).symm
  have h2 : ∀ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) =
      -(if σ i then (1 : ℝ) else -1) := by
    intro σ; cases hσ : σ i <;> simp [hσ]
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

/-- the empirical Rademacher average of a nonempty bounded family is nonnegative -/
lemma rad_avg_nonneg {P : Type*} {m : ℕ} (Θ : Set P) (hne : Θ.Nonempty) (a : P → Fin m → ℝ)
    (C : ℝ) (hC : ∀ p ∈ Θ, ∀ i, |a p i| ≤ C) :
    0 ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
  obtain ⟨p0, hp0⟩ := hne
  apply mul_nonneg (by positivity)
  have hbdd : ∀ σ : Fin m → Bool, BddAbove ((fun p => (1 / (m : ℝ)) *
      ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
    intro σ
    refine ⟨(1 / (m : ℝ)) * ∑ _i : Fin m, C, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have := hC p hp i
    split_ifs
    · linarith [le_abs_self (a p i)]
    · linarith [neg_abs_le (a p i)]
  calc (0 : ℝ) = ∑ σ : Fin m → Bool, (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * a p0 i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.sum_mul, sgn_sum_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => le_csSup (hbdd σ) ⟨p0, hp0, rfl⟩

lemma avg_abs_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) (M : ℝ) (h : ∀ i, |c i| ≤ M) :
    |(1 / (m : ℝ)) * ∑ i, c i| ≤ M := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  calc 1 / (m : ℝ) * |∑ i, c i| ≤ 1 / (m : ℝ) * ∑ _i : Fin m, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

lemma erc_abs_le {Z : Type*} {m : ℕ} (hm : 0 < m) (G : Set (Z → ℝ)) (hne : G.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hM : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    |EmpiricalRademacherComplexity G S| ≤ M := by
  obtain ⟨g0, hg0⟩ := hne
  have hF : ∀ σ : Fin m → Bool, ∀ g ∈ G,
      |(1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)| ≤ M := by
    intro σ g hg
    apply avg_abs_le hm
    intro i
    rw [abs_mul]
    have : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [this, one_mul]; exact hM g hg i
  have hsup : ∀ σ : Fin m → Bool, |sSup ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)| ≤ M := by
    intro σ
    have hbdd : BddAbove ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) :=
      ⟨M, by rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg)⟩
    rw [abs_le]; constructor
    · exact le_trans (by linarith [(abs_le.1 (hF σ g0 hg0)).1]) (le_csSup hbdd ⟨g0, hg0, rfl⟩)
    · exact csSup_le ⟨_, g0, hg0, rfl⟩ (by
        rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg))
  unfold EmpiricalRademacherComplexity
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ m)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hsup (fun _ => true))
  calc 1 / (2 : ℝ) ^ m * |∑ σ : Fin m → Bool, _| ≤ 1 / (2 : ℝ) ^ m * ∑ _σ : Fin m → Bool, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hsup σ)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp

end MLExp

open MLExp in
theorem solution {X : Type*} [MeasurableSpace X]
    (D : Measure X) [IsProbabilityMeasure D] (k : ℕ) (hk : 2 ≤ k)
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M)
    (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S)) :
    RademacherComplexity D
        {g : X → ℝ | ∃ h ∈ H, g = fun x => MarginLossFunction ρ (MarginFunction h x (f x))} m ≤
      (2 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m := by
  have hK := fun S => margin_loss_rademacher_le_proj1 k hk H hHb f ρ hρ m S
  unfold RademacherComplexity
  rw [← integral_const_mul]
  obtain ⟨M, hM⟩ := hHb
  rcases H.eq_empty_or_nonempty with hH | hne
  · subst hH
    have e1 : {g : X → ℝ | ∃ h ∈ (∅ : Set (X × Fin k → ℝ)),
        g = fun x => MarginLossFunction ρ (MarginFunction h x (f x))} = ∅ := by
      ext g; simp
    have e2 : Proj1 (∅ : Set (X × Fin k → ℝ)) = ∅ := by
      ext g; simp [Proj1]
    rw [e1, e2]
    simp [EmpiricalRademacherComplexity]
  obtain ⟨h0, hh0⟩ := hne
  apply integral_mono_of_nonneg
  · refine Filter.Eventually.of_forall fun S => ?_
    set G : Set (X → ℝ) :=
      {g : X → ℝ | ∃ h ∈ H, g = fun x => MarginLossFunction ρ (MarginFunction h x (f x))} with hG
    have hGne : G.Nonempty :=
      ⟨fun x => MarginLossFunction ρ (MarginFunction h0 x (f x)), h0, hh0, rfl⟩
    have hGb : ∀ g ∈ G, ∀ i, |(fun g : X → ℝ => fun i : Fin m => g (S i)) g i| ≤ 1 := by
      rintro _ ⟨h, hh, rfl⟩ i
      have := mlf_mem ρ hρ (MarginFunction h (S i) (f (S i)))
      show |MarginLossFunction ρ (MarginFunction h (S i) (f (S i)))| ≤ 1
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    show 0 ≤ EmpiricalRademacherComplexity G S
    unfold EmpiricalRademacherComplexity
    exact rad_avg_nonneg G hGne (fun g i => g (S i)) 1 hGb
  · apply Integrable.const_mul
    refine Integrable.of_bound hHsup.aestronglyMeasurable M (Filter.Eventually.of_forall fun S => ?_)
    rw [Real.norm_eq_abs]
    have hPne : (Proj1 H).Nonempty :=
      ⟨fun x => h0 (x, (⟨0, by omega⟩ : Fin k)), h0, hh0, ⟨0, by omega⟩, rfl⟩
    refine erc_abs_le hm _ hPne S M ?_
    rintro _ ⟨h, hh, y, rfl⟩ i
    exact hM h hh _
  · exact Filter.Eventually.of_forall hK
