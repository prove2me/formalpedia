-- Prove2me | solution 1 for StatComplexityDM.PCIGW.pcigw_normalizer_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:29.248213+00:00
-- url     : https://prove2.me/submissions/2ae9fd4f-16cd-4c09-a925-926eb0f2a028

import Mathlib
import Definitions.hex_ef.hex_a3.Def_StatComplexityDM_PCIGW_Algorithm

set_option autoImplicit false

open StatComplexityDM.PCIGW

private theorem inverseGapNormalizer {α : Type*} (support : Finset α)
    (g : α → ℝ) (best : α) (η : ℝ) (hη : 0 < η)
    (hbest : best ∈ support) (hzero : g best = 0)
    (hg : ∀ x ∈ support, 0 ≤ g x) :
    (∃! lam : ℝ, 0 < lam ∧ ∑ x ∈ support, 1 / (lam + η * g x) = 1) ∧
    ∀ lam : ℝ, 0 < lam → (∑ x ∈ support, 1 / (lam + η * g x)) = 1 →
      1 ≤ lam ∧ lam ≤ (support.card : ℝ) := by
  classical
  let F : ℝ → ℝ := fun lam => ∑ x ∈ support, 1 / (lam + η * g x)
  let n : ℝ := support.card
  have hs : support.Nonempty := ⟨best, hbest⟩
  have hnNat : 0 < support.card := Finset.card_pos.mpr hs
  have hn : 0 < n := by
    change (0 : ℝ) < (support.card : ℝ)
    exact_mod_cast hnNat
  have hn1 : 1 ≤ n := by
    change (1 : ℝ) ≤ (support.card : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hnNat)
  have hanti : StrictAntiOn F (Set.Ioi 0) := by
    intro x hx y hy hxy
    apply Finset.sum_lt_sum_of_nonempty hs
    intro i hi
    have hdenlt : x + η * g i < y + η * g i := by linarith
    exact one_div_lt_one_div_of_lt
      (add_pos_of_pos_of_nonneg hx (mul_nonneg hη.le (hg i hi))) hdenlt
  have hcont : ContinuousOn F (Set.Icc 1 n) := by
    dsimp only [F]
    apply continuousOn_finsetSum
    intro i hi
    apply ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const)
    intro x hx
    exact ne_of_gt (add_pos_of_pos_of_nonneg
      (lt_of_lt_of_le zero_lt_one hx.1) (mul_nonneg hη.le (hg i hi)))
  have hF1 : 1 ≤ F 1 := by
    have hi : 1 / (1 + η * g best) ≤ ∑ x ∈ support, 1 / (1 + η * g x) :=
      Finset.single_le_sum
        (fun x hx => div_nonneg zero_le_one
          (add_nonneg zero_le_one (mul_nonneg hη.le (hg x hx)))) hbest
    simpa [F, hzero] using hi
  have hFn : F n ≤ 1 := by
    calc
      F n ≤ ∑ x ∈ support, 1 / n := by
        apply Finset.sum_le_sum
        intro x hx
        exact one_div_le_one_div_of_le hn
          (le_add_of_nonneg_right (mul_nonneg hη.le (hg x hx)))
      _ = n / n := by simp [n, div_eq_mul_inv]
      _ = 1 := div_self (ne_of_gt hn)
  obtain ⟨lam, hband, hsum⟩ := (intermediate_value_Icc' hn1 hcont) ⟨hFn, hF1⟩
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hband.1
  have hunique : ∀ x : ℝ, 0 < x ∧ F x = 1 → x = lam := by
    intro x hx
    exact hanti.injOn hx.1 hlam (hx.2.trans hsum.symm)
  refine ⟨⟨lam, ⟨hlam, hsum⟩, hunique⟩, ?_⟩
  intro x hx hFx
  rw [hunique x ⟨hx, hFx⟩]
  exact hband

theorem solution {S A W : Type*}
    [Fintype S] [Fintype A] [Fintype W]
    [Nonempty S] [Nonempty A] [Nonempty W]
    (H : ℕ) (hH : 1 ≤ H) (d1 : S → ℝ) (rv : W → ℝ)
    (Mbar : StatComplexityDM.TabularPS.TabMDP S A W H)
    (piStar : StatComplexityDM.TabularPS.TabMDP S A W H → StatComplexityDM.TabularPS.Policy S A H)
    (η : ℝ) (cover : Fin H → S → A → StatComplexityDM.TabularPS.Policy S A H)
    (hd1 : StatComplexityDM.LowerBound.IsDist d1)
    (hMbar : StatComplexityDM.TabularPS.IsTabMDP Mbar ∧ RewardsNormalized d1 rv Mbar)
    (hpiStar : IsOptimalSelector d1 rv piStar)
    (hη : 0 < η) (hcover : IsPCIGWCover d1 rv Mbar piStar η cover) :
    (∃! lam : ℝ, 0 < lam ∧
      ∑ π ∈ pcigwPsi Mbar piStar cover,
        pcigwWeight d1 rv Mbar piStar η lam π = 1) ∧
    ∀ lam : ℝ, 0 < lam →
      (∑ π ∈ pcigwPsi Mbar piStar cover,
        pcigwWeight d1 rv Mbar piStar η lam π) = 1 →
      1 ≤ lam ∧ lam ≤ 2 * (H : ℝ) * Fintype.card S * Fintype.card A := by
  classical
  have hgap : ∀ π ∈ pcigwPsi Mbar piStar cover,
      0 ≤ gapBar d1 rv Mbar piStar π := by
    intro π hπ
    change π ∈ (Finset.univ.image
      (fun x : Fin H × S × A => cover x.1 x.2.1 x.2.2)) ∪ {piStar Mbar} at hπ
    rcases Finset.mem_union.mp hπ with hc | hb
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
      exact sub_nonneg.mpr
        ((hpiStar Mbar hMbar.1 hMbar.2).2 _ (hcover.1 x.1 x.2.1 x.2.2))
    · have heq : π = piStar Mbar := Finset.mem_singleton.mp hb
      simp [heq, gapBar]
  have hbest : piStar Mbar ∈ pcigwPsi Mbar piStar cover := by
    unfold pcigwPsi
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
  have hcard : (pcigwPsi Mbar piStar cover).card ≤
      H * Fintype.card S * Fintype.card A + 1 := by
    unfold pcigwPsi
    calc
      _ ≤ (Finset.univ.image
          (fun x : Fin H × S × A => cover x.1 x.2.1 x.2.2)).card + 1 := by
        simpa using Finset.card_union_le
          (Finset.univ.image (fun x : Fin H × S × A => cover x.1 x.2.1 x.2.2))
          {piStar Mbar}
      _ ≤ (Finset.univ : Finset (Fin H × S × A)).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
      _ = _ := by simp [Fintype.card_prod, mul_assoc]
  have hdim : 1 ≤ H * Fintype.card S * Fintype.card A :=
    Nat.succ_le_of_lt (Nat.mul_pos
      (Nat.mul_pos (by omega) (Fintype.card_pos : 0 < Fintype.card S))
      (Fintype.card_pos : 0 < Fintype.card A))
  have hcard2 : (pcigwPsi Mbar piStar cover).card ≤
      2 * (H * Fintype.card S * Fintype.card A) := by omega
  have hcardReal : ((pcigwPsi Mbar piStar cover).card : ℝ) ≤
      2 * (H : ℝ) * Fintype.card S * Fintype.card A := by
    have hc : ((pcigwPsi Mbar piStar cover).card : ℝ) ≤
        2 * ((H * Fintype.card S * Fintype.card A : ℕ) : ℝ) := by
      exact_mod_cast hcard2
    simpa [Nat.cast_mul, mul_assoc] using hc
  obtain ⟨hex, hbounds⟩ := inverseGapNormalizer (pcigwPsi Mbar piStar cover)
    (gapBar d1 rv Mbar piStar) (piStar Mbar) η hη hbest (by simp [gapBar]) hgap
  refine ⟨?_, ?_⟩
  · simpa only [pcigwWeight] using hex
  · intro lam hlam hsum
    have hb := hbounds lam hlam (by simpa only [pcigwWeight] using hsum)
    exact ⟨hb.1, hb.2.trans hcardReal⟩
