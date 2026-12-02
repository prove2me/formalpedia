-- Prove2me | solution 1 for ArbSlowFP.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:52:00.513179+00:00
-- url     : https://prove2.me/submissions/477f2dc4-8f44-447e-85ea-9b52ae082303

import Mathlib
import Definitions.hex_73.hex_57.Def_ArbSlowFP_ValidFrom

section
open Matrix

namespace ArbSlowFP.Dev.L46

variable {ι : Type*}

theorem scoreAfter_add (A : Matrix ι ι ℚ) (u β : ι → ℚ) (w : List ι) :
    scoreAfter A (u + β) w = scoreAfter A u w + β := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    simp only [scoreAfter, List.foldl_cons] at *
    have : play A (u + β) a = play A u a + β := by
      ext i; simp [play]; ring
    rw [this]; exact ih _

theorem scoreAfter_int (A : Matrix ι ι ℚ) (D : ℚ) (hA : ∀ i j, ∃ z : ℤ, D * A i j = z)
    (w : List ι) : ∀ u : ι → ℚ, (∀ j, ∃ z : ℤ, D * u j = z) →
      ∀ j, ∃ z : ℤ, D * scoreAfter A u w j = z := by
  induction w with
  | nil => intro u hu; exact hu
  | cons a w ih =>
    intro u hu
    apply ih
    intro j
    obtain ⟨z1, h1⟩ := hu j
    obtain ⟨z2, h2⟩ := hA j a
    exact ⟨z1 + z2, by simp [play, mul_add, h1, h2]⟩

theorem exists_den [Fintype ι] (A : Matrix ι ι ℚ) (f : ι → ℚ) :
    ∃ D : ℕ, 1 ≤ D ∧ (∀ i j, ∃ z : ℤ, (D : ℚ) * A i j = z) ∧ ∀ j, ∃ z : ℤ, (D : ℚ) * f j = z := by
  classical
  have key : ∀ x : ℚ, x.den ∣ (∏ i, ∏ j, (A i j).den) * ∏ j, (f j).den → 
      ∃ z : ℤ, (((∏ i, ∏ j, (A i j).den) * ∏ j, (f j).den : ℕ) : ℚ) * x = z := by
    intro x ⟨c, hc⟩
    refine ⟨c * x.num, ?_⟩
    rw [hc]; push_cast
    have := Rat.mul_den_eq_num x
    calc ((x.den : ℚ) * c) * x = c * (x * x.den) := by ring
      _ = _ := by rw [this]
  refine ⟨(∏ i, ∏ j, (A i j).den) * ∏ j, (f j).den, ?_, ?_, ?_⟩
  · apply Nat.mul_pos
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
    · exact Finset.prod_pos fun j _ => Rat.den_pos _
  · intro i j; apply key
    apply Dvd.dvd.mul_right
    exact (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i))
  · intro j; apply key
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ j)) _

end ArbSlowFP.Dev.L46

namespace ArbSlowFP

theorem chk_lemma_4_6 {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℚ) (hA : Aᵀ = -A)
    (f : ι → ℚ) (rank : ι → ℕ) (hrank : Function.Injective rank) :
    ∃ β : ι → ℚ, ∀ i : ℕ → ι, IsPriorityRun A rank f i →
      ∀ t, IsUniqueMax (procScore A (f + β) i t) (i t) := by
  obtain ⟨D, hD1, hDA, hDf⟩ := Dev.L46.exists_den A f
  let M : ℕ := Finset.univ.sup rank
  have hM : ∀ i, rank i ≤ M := fun i => Finset.le_sup (f := rank) (Finset.mem_univ i)
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hD1
  refine ⟨fun i => -(rank i : ℚ) / (4 * ((M : ℚ) + 1) * D), ?_⟩
  intro i hi t
  have hpa := hi t
  set a := i t
  set s := procScore A f i t with hs
  have hs' : procScore A (f + fun i => -(rank i : ℚ) / (4 * ((M : ℚ) + 1) * D)) i t
      = s + fun i => -(rank i : ℚ) / (4 * ((M : ℚ) + 1) * D) := by
    simp only [procScore, hs]; exact Dev.L46.scoreAfter_add _ _ _ _
  rw [hs']
  intro j hj
  simp only [Pi.add_apply]
  have hMpos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
  have hε : (0:ℚ) < 1 / (4 * ((M : ℚ) + 1) * D) := by positivity
  have hbeta : ∀ r : ℕ, -(r : ℚ) / (4 * ((M : ℚ) + 1) * D) = -(r : ℚ) * (1 / (4 * ((M : ℚ) + 1) * D)) := by
    intro r; ring
  rw [hbeta, hbeta]
  set ε := 1 / (4 * ((M : ℚ) + 1) * D) with hεdef
  rcases lt_or_eq_of_le (hpa.1 j) with hlt | heq
  · obtain ⟨z1, h1⟩ : ∃ z : ℤ, (D : ℚ) * s j = z :=
      Dev.L46.scoreAfter_int A D hDA ((List.range t).map i) f hDf j
    obtain ⟨z2, h2⟩ : ∃ z : ℤ, (D : ℚ) * s a = z :=
      Dev.L46.scoreAfter_int A D hDA ((List.range t).map i) f hDf a
    have hz : (z1 : ℚ) < z2 := by
      rw [← h1, ← h2]; exact mul_lt_mul_of_pos_left hlt hDpos
    have hz' : (z1 : ℚ) + 1 ≤ z2 := by exact_mod_cast Int.add_one_le_iff.mpr (by exact_mod_cast hz)
    have hgap : 1 ≤ D * (s a - s j) := by rw [mul_sub, h1, h2]; linarith
    have hr1 : (rank a : ℚ) ≤ M := by exact_mod_cast hM a
    have hr2 : (0:ℚ) ≤ rank j := by positivity
    have hMε : (M : ℚ) * ε * (4 * D) < 1 := by
      rw [hεdef]; field_simp; linarith
    have h4 : (rank a : ℚ) * ε * (4 * D) ≤ (M : ℚ) * ε * (4 * D) := by gcongr
    have h5 : (rank a : ℚ) * ε < 1 / D := by
      rw [lt_div_iff₀ hDpos]; nlinarith
    have : (s a - s j) ≥ 1 / D := by
      rw [ge_iff_le, div_le_iff₀ hDpos]; nlinarith
    nlinarith [mul_nonneg hr2 hε.le]
  · have hlt : rank a < rank j := by
      have := hpa.2 j heq
      exact lt_of_le_of_ne this (fun e => hj (hrank e.symm))
    have : (rank a : ℚ) < rank j := by exact_mod_cast hlt
    rw [← heq]
    nlinarith

end ArbSlowFP
end

theorem solution : type_of% @ArbSlowFP.chk_lemma_4_6 := @ArbSlowFP.chk_lemma_4_6
