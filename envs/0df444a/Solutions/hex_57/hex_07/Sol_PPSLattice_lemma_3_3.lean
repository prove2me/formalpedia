-- Prove2me | solution 1 for PPSLattice.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:01:59.147772+00:00
-- url     : https://prove2.me/submissions/59a794ba-9b03-419d-80a6-00b2019246a9

import Mathlib
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Definitions.hex_4e.hex_1d.Def_PPSLattice_unifInt
import Definitions.hex_62.hex_08.Def_PPSLattice_SD
set_option autoImplicit false

namespace PPS33
open PPSLattice

lemma unif_apply (B : ℕ) (a : ℤ) :
    (unifInt B a).toReal = if a ∈ Finset.Icc (-(B : ℤ)) B then 1 / (2 * B + 1 : ℝ) else 0 := by
  have hne : (Finset.Icc (-(B : ℤ)) (B : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
    rw [Int.card_Icc]; omega
  unfold unifInt MinSumClust.unifOr
  rw [dif_pos hne, PMF.uniformOfFinset_apply]
  split_ifs
  · rw [hc, ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; ring
  · simp

lemma map_apply (B : ℕ) (e a : ℤ) :
    (((unifInt B).map fun z => z + e) a).toReal =
      if a ∈ Finset.Icc (-(B : ℤ) + e) (B + e) then 1 / (2 * B + 1 : ℝ) else 0 := by
  rw [PMF.map_apply, tsum_eq_single (a - e)]
  · rw [if_pos (by ring), unif_apply]
    have : (a - e ∈ Finset.Icc (-(B:ℤ)) B) ↔ (a ∈ Finset.Icc (-(B:ℤ)+e) (B+e)) := by
      simp only [Finset.mem_Icc]; omega
    exact if_congr this rfl rfl
  · intro b hb
    rw [if_neg]; intro h; apply hb; rw [h]; ring

lemma card_sdiff_le (B : ℕ) (e : ℤ) :
    ((Finset.Icc (-(B : ℤ)) B \ Finset.Icc (-(B : ℤ) + e) (B + e)).card : ℤ) ≤ |e| := by
  rcases le_total 0 e with he | he
  · have hs : Finset.Icc (-(B : ℤ)) B \ Finset.Icc (-(B : ℤ) + e) (B + e) ⊆
        Finset.Ico (-(B : ℤ)) (-(B : ℤ) + e) := by
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ico, not_and_or, not_le] at ha ⊢
      omega
    have := Finset.card_le_card hs
    rw [Int.card_Ico] at this
    rw [abs_of_nonneg he]; omega
  · have hs : Finset.Icc (-(B : ℤ)) B \ Finset.Icc (-(B : ℤ) + e) (B + e) ⊆
        Finset.Ioc ((B : ℤ) + e) B := by
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, not_and_or, not_le] at ha ⊢
      omega
    have := Finset.card_le_card hs
    rw [Int.card_Ioc] at this
    rw [abs_of_nonpos he]; omega

lemma sd_le (B : ℕ) (e : ℤ) :
    SD (unifInt B) ((unifInt B).map fun z => z + e) ≤ |(e : ℝ)| / (2 * B + 1 : ℝ) := by
  set I := Finset.Icc (-(B : ℤ)) B
  set J := Finset.Icc (-(B : ℤ) + e) (B + e)
  set N : ℝ := 2 * B + 1
  have hN : 0 < N := by positivity
  have hcI : I.card = 2 * B + 1 := by simp only [I]; rw [Int.card_Icc]; omega
  have hcJ : J.card = 2 * B + 1 := by simp only [J]; rw [Int.card_Icc]; omega
  have hf : ∀ a, |(unifInt B a).toReal - (((unifInt B).map fun z => z + e) a).toReal| =
      (if a ∈ I \ J then 1 / N else 0) + (if a ∈ J \ I then 1 / N else 0) := by
    intro a
    rw [unif_apply, map_apply]
    simp only [Finset.mem_sdiff]
    by_cases h1 : a ∈ I <;> by_cases h2 : a ∈ J <;> simp [h1, h2, I, J, N] at * <;>
      first | positivity | (rw [abs_of_nonneg (by positivity)]) | (rw [abs_neg, abs_of_nonneg (by positivity)]) | skip
  unfold SD
  simp_rw [hf]
  rw [Summable.tsum_add (summable_of_ne_finset_zero (s := I \ J) (fun a ha => if_neg ha))
    (summable_of_ne_finset_zero (s := J \ I) (fun a ha => if_neg ha))]
  rw [tsum_eq_sum (s := I \ J) (fun a ha => if_neg ha),
    tsum_eq_sum (s := J \ I) (fun a ha => if_neg ha)]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_self, Finset.inter_self,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have heq : (J \ I).card = (I \ J).card := by
    have h1 := Finset.card_sdiff_add_card_inter I J
    have h2 := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm] at h2; omega
  rw [heq]
  have hle : ((I \ J).card : ℝ) ≤ |(e : ℝ)| := by
    have := card_sdiff_le B e
    rw [← Int.cast_abs]; exact_mod_cast this
  rw [div_eq_mul_one_div |(e:ℝ)| N]
  have h1N : 0 < 1 / N := by positivity
  nlinarith

end PPS33

open PPSLattice

theorem solution (B1 B2 : ℕ → ℕ) (hB1 : ∀ lam, 0 < B1 lam) (hB2 : ∀ lam, 0 < B2 lam)
    (e1 : ℕ → ℤ) (he1 : ∀ lam, |e1 lam| ≤ (B1 lam : ℤ))
    (hneg : NoisyOWMPC.Negligible fun lam => (B1 lam : ℝ) / (B2 lam : ℝ)) :
    NoisyOWMPC.Negligible fun lam =>
      SD (unifInt (B2 lam)) ((unifInt (B2 lam)).map fun z => z + e1 lam) := by
  have hnn : ∀ lam, 0 ≤ SD (unifInt (B2 lam)) ((unifInt (B2 lam)).map fun z => z + e1 lam) := by
    intro lam; unfold SD
    exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
  have hle : ∀ lam, SD (unifInt (B2 lam)) ((unifInt (B2 lam)).map fun z => z + e1 lam) ≤
      (B1 lam : ℝ) / (B2 lam : ℝ) := by
    intro lam
    refine (PPS33.sd_le _ _).trans ?_
    have hb2 : (0 : ℝ) < B2 lam := by exact_mod_cast hB2 lam
    have he : |(e1 lam : ℝ)| ≤ B1 lam := by
      rw [← Int.cast_abs]; exact_mod_cast he1 lam
    calc |(e1 lam : ℝ)| / (2 * (B2 lam : ℝ) + 1) ≤ (B1 lam : ℝ) / (2 * (B2 lam : ℝ) + 1) :=
          div_le_div_of_nonneg_right he (by positivity)
      _ ≤ (B1 lam : ℝ) / (B2 lam : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hb2 (by linarith)
  refine ⟨hnn, fun c hc => ?_⟩
  obtain ⟨l0, hl0⟩ := hneg.2 c hc
  exact ⟨l0, fun lam hl => (hle lam).trans (hl0 lam hl)⟩
