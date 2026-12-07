-- Prove2me | solution 1 for ChoresEFX.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:23:29.1123+00:00
-- url     : https://prove2.me/submissions/6eaa9bb0-fca0-4fe1-be36-597f3d3e1006

import Mathlib
import Definitions.hex_fa.hex_dd.Def_ChoresEFX_IsAlphaEFX

open ChoresEFX

theorem solution {ι κ : Type*} [DecidableEq κ] (c : ι → κ → ℝ) (hc : ∀ i g, 0 ≤ c i g)
    (k : ℕ) (hk : 1 ≤ k) (i : ι) (B E : Finset κ) (hB : k ≤ B.card) (hdisj : Disjoint B E)
    (hE : ∀ e ∈ E, ∀ b ∈ B, c i e ≤ c i b) :
    resid c k i (B ∪ E) ≤ max 1 ((E.card : ℝ) / (k : ℝ)) * cost c i B := by
  have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b₀, hb₀, hmin⟩ := B.exists_min_image (fun b => c i b) hBne
  set m := c i b₀ with hm
  have hm0 : 0 ≤ m := hc i b₀
  have hcB0 : 0 ≤ cost c i B := Finset.sum_nonneg (fun g _ => hc i g)
  have hbm : (B.card : ℝ) * m ≤ cost c i B := by
    have := Finset.card_nsmul_le_sum B (fun g => c i g) m hmin
    simpa [cost, nsmul_eq_mul] using this
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmk : (k : ℝ) * m ≤ cost c i B := by
    have : (k : ℝ) ≤ B.card := by exact_mod_cast hB
    nlinarith
  unfold resid
  apply Finset.sup'_le
  intro T hT
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨hTS, hTc⟩ := hT
  have hcardS : (B ∪ E).card = B.card + E.card := Finset.card_union_of_disjoint hdisj
  have hTk : T.card = k := by rw [hTc, hcardS]; omega
  -- T splits into T ∩ B and T ∩ E
  have hTsplit : (B ∩ T).card + (E ∩ T).card = k := by
    have hT' : T = (B ∩ T) ∪ (E ∩ T) := by
      ext x; constructor
      · intro hx
        rcases Finset.mem_union.1 (hTS hx) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h, hx⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h, hx⟩)
      · intro hx
        rcases Finset.mem_union.1 hx with h | h
        · exact (Finset.mem_inter.1 h).2
        · exact (Finset.mem_inter.1 h).2
    have hd : Disjoint (B ∩ T) (E ∩ T) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
    have := congrArg Finset.card hT'
    rw [Finset.card_union_of_disjoint hd] at this
    omega
  have hEcard : (E \ T).card + (E ∩ T).card = E.card := Finset.card_sdiff_add_card_inter E T
  -- cost decomposition
  have hsplit : (B ∪ E) \ T = (B \ T) ∪ (E \ T) := Finset.union_sdiff_distrib _ _ _
  have hd2 : Disjoint (B \ T) (E \ T) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
  have hcost : cost c i ((B ∪ E) \ T) = cost c i (B \ T) + cost c i (E \ T) := by
    unfold cost; rw [hsplit, Finset.sum_union hd2]
  have hBsum : cost c i (B \ T) + cost c i (B ∩ T) = cost c i B := by
    unfold cost
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B T), Finset.sdiff_union_inter]
  have hBT : ((B ∩ T).card : ℝ) * m ≤ cost c i (B ∩ T) := by
    have := Finset.card_nsmul_le_sum (B ∩ T) (fun g => c i g) m
      (fun x hx => hmin x (Finset.mem_inter.1 hx).1)
    simpa [cost, nsmul_eq_mul] using this
  have hET : cost c i (E \ T) ≤ ((E \ T).card : ℝ) * m := by
    have := Finset.sum_le_card_nsmul (E \ T) (fun g => c i g) m
      (fun x hx => hE x (Finset.mem_sdiff.1 hx).1 b₀ hb₀)
    simpa [cost, nsmul_eq_mul] using this
  have hcards : ((E \ T).card : ℝ) - (B ∩ T).card = (E.card : ℝ) - k := by
    have h1 : ((E \ T).card : ℝ) + (E ∩ T).card = E.card := by exact_mod_cast hEcard
    have h2 : ((B ∩ T).card : ℝ) + (E ∩ T).card = k := by exact_mod_cast hTsplit
    linarith
  have key : cost c i ((B ∪ E) \ T) ≤ cost c i B + ((E.card : ℝ) - k) * m := by
    rw [hcost]; nlinarith
  rcases le_or_gt (E.card : ℝ) k with hr | hr
  · have : ((E.card : ℝ) - k) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hm0
    calc cost c i ((B ∪ E) \ T) ≤ cost c i B := by linarith
      _ = 1 * cost c i B := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hcB0
  · have hrk : ((E.card : ℝ) - k) * m ≤ ((E.card : ℝ) - k) * (cost c i B / k) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [le_div_iff₀ hkpos]; linarith
    have heq : cost c i B + ((E.card : ℝ) - k) * (cost c i B / k) =
        ((E.card : ℝ) / k) * cost c i B := by
      field_simp; ring
    calc cost c i ((B ∪ E) \ T) ≤ ((E.card : ℝ) / k) * cost c i B := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hcB0
