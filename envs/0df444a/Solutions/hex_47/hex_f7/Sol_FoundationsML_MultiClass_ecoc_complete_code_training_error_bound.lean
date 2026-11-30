-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_complete_code_training_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:16:23.677965+00:00
-- url     : https://prove2.me/submissions/dc22bca2-83c2-41e7-9731-79ed748fce79

import Theorems.hex_5d.hex_9d.Thm_FoundationsML_MultiClass_ecoc_complete_code_distance
import Theorems.hex_dd.hex_e9.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_training_error_bound

open FoundationsML.MultiClass

theorem solution {X : Type*} {m k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (c : ℕ)
    (e : Fin c ≃ {v : Fin k → Bool // v ⟨0, by omega⟩ = true ∧ ∃ i, v i = false})
    (L : ℝ → ℝ) (hL0 : ∀ z, 0 ≤ L z) (hLsym : ∀ z, 2 * L 0 ≤ L z + L (-z)) (hLpos : 0 < L 0)
    (f : Fin c → X → ℝ) (h : X → Fin k)
    (hdec : ∀ x l, ∑ s, L ((if (e s).1 (h x) then (1 : ℝ) else -1) * f s x) ≤
      ∑ s, L ((if (e s).1 l then (1 : ℝ) else -1) * f s x))
    (x : Fin m → X) (y : Fin m → Fin k) :
    c = 2 ^ (k - 1) - 1 ∧
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      ((c : ℝ) / 2 ^ (k - 2)) * ((1 / ((m : ℝ) * c)) *
        ∑ i, ∑ s, L ((if (e s).1 (y i) then (1 : ℝ) else -1) * f s (x i))) / L 0 ∧
    (((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m <
      2 * ((1 / ((m : ℝ) * c)) *
        ∑ i, ∑ s, L ((if (e s).1 (y i) then (1 : ℝ) else -1) * f s (x i))) / L 0 ∨
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m = 0) := by
  classical
  set M : Fin k → Fin c → ℝ := fun l s => if (e s).1 l then (1 : ℝ) else -1 with hMdef
  have hcard : c = 2 ^ (k - 1) - 1 := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_subtype] at h1
    rw [h1]
    exact (ecoc_complete_code_distance k hk ⟨0, by omega⟩ ⟨1, by omega⟩
      (by simp [Fin.ext_iff])).1
  have hdist : ∀ r r' : Fin k, r ≠ r' → (2 : ℝ) ^ (k - 2) ≤ ∑ s, (1 - M r s * M r' s) / 2 := by
    intro r r' hrr
    have hcc := (ecoc_complete_code_distance k hk r r' hrr).2
    apply le_of_eq
    rw [← hcc]
    have e1 : ∑ s, (1 - M r s * M r' s) / 2 = ∑ v : {v : Fin k → Bool //
        v ⟨0, by omega⟩ = true ∧ ∃ i, v i = false},
        (1 - (if v.1 r then (1 : ℝ) else -1) * (if v.1 r' then (1 : ℝ) else -1)) / 2 :=
      Fintype.sum_equiv e _ _ (fun s => rfl)
    rw [e1]
    exact (Finset.sum_subtype (p := fun v : Fin k → Bool => v ⟨0, by omega⟩ = true ∧ ∃ i, v i = false) ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun v => v ⟨0, by omega⟩ = true ∧ ∃ i, v i = false)) (fun v => by simp)
      (fun v : Fin k → Bool =>
        (1 - (if v r then (1 : ℝ) else -1) * (if v r' then (1 : ℝ) else -1)) / 2))
  have hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1 := by
    intro r s; simp only [hMdef]; split_ifs <;> simp
  have hc0 : 0 < c := by
    rw [hcard]
    have : 2 ≤ 2 ^ (k - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hρpos : (0 : ℝ) < 2 ^ (k - 2) := by positivity
  have T1 := (ecoc_loss_decoding_training_error_bound M hM L hL0 hLsym _ hdist f h hdec x y).2
    hm hc0 hLpos hρpos
  refine ⟨hcard, ?_, ?_⟩
  · calc _ ≤ (c : ℝ) * ((1 / ((m : ℝ) * c)) * ∑ i, ∑ s, L (M (y i) s * f s (x i))) /
          (2 ^ (k - 2) * L 0) := T1
      _ = _ := by simp only [hMdef]; field_simp
  · set E := (1 / ((m : ℝ) * c)) * ∑ i, ∑ s, L (M (y i) s * f s (x i)) with hE
    have hE0 : 0 ≤ E := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => hL0 _)
    have hratio : (c : ℝ) / 2 ^ (k - 2) < 2 := by
      rw [div_lt_iff₀ hρpos]
      have h2 : (2 : ℝ) * 2 ^ (k - 2) = 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hc' : (c : ℝ) = 2 ^ (k - 1) - 1 := by
        rw [hcard, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; norm_num
      rw [h2, hc']; linarith
    rcases eq_or_lt_of_le hE0 with hE | hE
    · right
      have hT : ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤ 0 := by
        calc _ ≤ (c : ℝ) * E / (2 ^ (k - 2) * L 0) := T1
          _ = 0 := by rw [← hE]; simp
      exact le_antisymm hT (by positivity)
    · left
      calc _ ≤ (c : ℝ) * E / (2 ^ (k - 2) * L 0) := T1
        _ = ((c : ℝ) / 2 ^ (k - 2)) * E / L 0 := by field_simp
        _ < 2 * E / L 0 := by
            apply div_lt_div_of_pos_right _ hLpos
            exact mul_lt_mul_of_pos_right hratio hE
