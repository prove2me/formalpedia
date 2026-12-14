-- Prove2me | solution 1 for MCAListDecoding.PowersGenerator.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:45:33.554384+00:00
-- url     : https://prove2.me/submissions/3af65f1e-e14e-4f8a-adda-0f6e266a37c7

import Mathlib
import Definitions.hex_bf.hex_f8.Def_MCAListDecoding_PowersGenerator_Code
import Definitions.hex_aa.hex_43.Def_MCAListDecoding_PowersGenerator_Curves

open MCAListDecoding.PowersGenerator

namespace P2M_498d0afa

open MCAListDecoding.PowersGenerator
open Classical

variable {F Alph : Type*} [Field F] [AddCommGroup Alph] [Module F Alph] {n : ℕ}

open Classical in
lemma hamDist_eq_card (u v : Fin n → Alph) :
    hamDist u v = (Finset.univ.filter fun i => u i ≠ v i).card := by
  unfold hamDist
  convert rfl

lemma hamDist_add_card_le (w c : Fin n → Alph) (T : Finset (Fin n))
    (h : ∀ i ∈ T, c i = w i) : hamDist w c + T.card ≤ n := by
  classical
  rw [hamDist_eq_card]
  have hdisj : Disjoint (Finset.univ.filter fun i => w i ≠ c i) T := by
    rw [Finset.disjoint_left]
    intro i hi hiT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (h i hiT).symm
  rw [← Finset.card_union_of_disjoint hdisj]
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

lemma hamDist_comm (u v : Fin n → Alph) : hamDist u v = hamDist v u := by
  classical
  rw [hamDist_eq_card, hamDist_eq_card]
  congr 1
  ext i
  simp [eq_comm]

lemma hamDist_triangle (a b w : Fin n → Alph) :
    hamDist a b ≤ hamDist a w + hamDist w b := by
  classical
  rw [hamDist_eq_card, hamDist_eq_card, hamDist_eq_card]
  calc _ ≤ ((Finset.univ.filter fun i => a i ≠ w i) ∪
        (Finset.univ.filter fun i => w i ≠ b i)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra hcon
        push Not at hcon
        exact hi (hcon.1.trans hcon.2)
    _ ≤ _ := Finset.card_union_le _ _

lemma hamWeight_sub (u v : Fin n → Alph) : hamWeight (u - v) = hamDist u v := by
  classical
  unfold hamWeight
  rw [hamDist_eq_card, hamDist_eq_card]
  congr 1
  ext i
  simp [sub_eq_zero]

end P2M_498d0afa

open P2M_498d0afa in
theorem solution {F Alph : Type*} [Field F] [Fintype F] [AddCommGroup Alph] [Module F Alph]
    [FiniteDimensional F Alph] {n : ℕ} (C : Submodule F (Fin n → Alph)) (hC : C ≠ ⊥)
    (d : ℕ) (hd : 1 ≤ d) (S : Finset F) (hS : S.Nonempty) (u : Fin (d + 1) → Fin n → Alph)
    (e : ℕ) (hΔ : 2 * e < minDist C)
    (x : F) (hx : x ∈ badSeeds C d ((e : ℝ) / n) u S) :
    (∃! c : Fin n → Alph, c ∈ C ∧ hamDist (combinedWord d u x) c ≤ e) ∧
      ((n : ℝ) * (1 - (e : ℝ) / n) ≤ ((agreementSet C d e u x).card : ℝ) ∧
        RestrictMem C (agreementSet C d e u x) (combinedWord d u x) ∧
        ∃ j : Fin (d + 1), ¬ RestrictMem C (agreementSet C d e u x) (u j)) := by
  classical
  have hx' : IsMCABad C d ((e : ℝ) / n) u x := by
    unfold badSeeds at hx
    rw [Finset.mem_filter] at hx
    exact hx.2
  obtain ⟨T, hTcard, ⟨c, hcC, hcT⟩, j, hj⟩ := hx'
  set w := combinedWord d u x with hw
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      apply hC
      subst h
      rw [Submodule.eq_bot_iff]
      intro v _
      funext i
      exact Fin.elim0 i
    · exact h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hT' : (n : ℝ) - e ≤ T.card := by
    have : (n : ℝ) * (1 - (e : ℝ) / n) = n - e := by
      field_simp
    linarith
  have hdist : hamDist w c ≤ e := by
    have h1 := hamDist_add_card_le w c T hcT
    have h2 : ((hamDist w c : ℕ) : ℝ) + T.card ≤ n := by exact_mod_cast h1
    have h3 : ((hamDist w c : ℕ) : ℝ) ≤ e := by linarith
    exact_mod_cast h3
  have huniq : ∀ c' ∈ C, hamDist w c' ≤ e → c' = c := by
    intro c' hc'C hc'd
    by_contra hne
    have hsub : c' - c ∈ C := C.sub_mem hc'C hcC
    have hne0 : c' - c ≠ 0 := sub_ne_zero.mpr hne
    have hmin : minDist C ≤ hamWeight (c' - c) := by
      unfold minDist
      apply Nat.sInf_le
      exact ⟨c' - c, hsub, hne0, rfl⟩
    rw [hamWeight_sub] at hmin
    have htri := hamDist_triangle c' c w
    rw [hamDist_comm c' w] at htri
    omega
  have hex : ∃ c ∈ C, hamDist (combinedWord d u x) c ≤ e := ⟨c, hcC, hdist⟩
  have hdec : decoded C d e u x = c := by
    unfold decoded
    rw [dif_pos hex]
    exact huniq _ hex.choose_spec.1 hex.choose_spec.2
  have hagree : agreementSet C d e u x = Finset.univ.filter fun i => w i = c i := by
    unfold agreementSet agreeSet
    rw [hdec]
  have hTsub : T ⊆ agreementSet C d e u x := by
    rw [hagree]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hcT i hi).symm
  refine ⟨⟨c, ⟨hcC, hdist⟩, fun c' hc' => huniq c' hc'.1 hc'.2⟩, ?_, ?_, ?_⟩
  · calc (n : ℝ) * (1 - (e : ℝ) / n) ≤ T.card := hTcard
      _ ≤ (agreementSet C d e u x).card := by
        exact_mod_cast Finset.card_le_card hTsub
  · refine ⟨c, hcC, ?_⟩
    intro i hi
    rw [hagree] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.symm
  · refine ⟨j, ?_⟩
    rintro ⟨c'', hc''C, hc''⟩
    exact hj ⟨c'', hc''C, fun i hi => hc'' i (hTsub hi)⟩


