-- Prove2me | solution 1 for StatComplexityDM.PCIGW.pcigw_exploration_bias
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:21.24893+00:00
-- url     : https://prove2.me/submissions/142f16e0-f6e5-45fc-b24c-08205d7801c1

import Mathlib
import Definitions.hex_ef.hex_a3.Def_StatComplexityDM_PCIGW_Algorithm

set_option autoImplicit false

open StatComplexityDM.PCIGW

private theorem inverseGapSum_le {α : Type*} (s : Finset α) (g : α → ℝ)
    (η lam : ℝ) (hη : 0 < η) (hlam : 0 < lam)
    (hg : ∀ x ∈ s, 0 ≤ g x) :
    (∑ x ∈ s, (1 / (lam + η * g x)) * g x) ≤ (s.card : ℝ) / η := by
  calc
    _ ≤ ∑ x ∈ s, (1 / η) := by
      apply Finset.sum_le_sum
      intro x hx
      have hden : 0 < lam + η * g x :=
        add_pos_of_pos_of_nonneg hlam (mul_nonneg hη.le (hg x hx))
      calc
        _ = g x / (lam + η * g x) := by ring
        _ ≤ 1 / η := by
          apply (div_le_div_iff₀ hden hη).2
          nlinarith
    _ = _ := by simp [div_eq_mul_inv]

theorem solution {S A W : Type*}
    [Fintype S] [Fintype A] [Fintype W]
    [Nonempty S] [Nonempty A] [Nonempty W]
    (H : ℕ) (hH : 1 ≤ H) (d1 : S → ℝ) (rv : W → ℝ)
    (Mbar : StatComplexityDM.TabularPS.TabMDP S A W H)
    (piStar : StatComplexityDM.TabularPS.TabMDP S A W H → StatComplexityDM.TabularPS.Policy S A H)
    (η lam : ℝ) (cover : Fin H → S → A → StatComplexityDM.TabularPS.Policy S A H)
    (hd1 : StatComplexityDM.LowerBound.IsDist d1)
    (hMbar : StatComplexityDM.TabularPS.IsTabMDP Mbar ∧ RewardsNormalized d1 rv Mbar)
    (hpiStar : IsOptimalSelector d1 rv piStar)
    (hη : 0 < η) (halg : IsPCIGW d1 rv Mbar piStar η cover lam) :
    ∑ π ∈ pcigwPsi Mbar piStar cover,
      pcigwWeight d1 rv Mbar piStar η lam π *
        gapBar d1 rv Mbar piStar π ≤
      2 * (H : ℝ) * Fintype.card S * Fintype.card A / η := by
  classical
  have hgap : ∀ π ∈ pcigwPsi Mbar piStar cover,
      0 ≤ gapBar d1 rv Mbar piStar π := by
    intro π hπ
    change π ∈ (Finset.univ.image
      (fun x : Fin H × S × A => cover x.1 x.2.1 x.2.2)) ∪ {piStar Mbar} at hπ
    rcases Finset.mem_union.mp hπ with hcover | hopt
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hcover
      exact sub_nonneg.mpr
        ((hpiStar Mbar hMbar.1 hMbar.2).2 _ (halg.1.1 x.1 x.2.1 x.2.2))
    · have heq : π = piStar Mbar := Finset.mem_singleton.mp hopt
      simp [heq, gapBar]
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
  calc
    _ ≤ ((pcigwPsi Mbar piStar cover).card : ℝ) / η := by
      exact inverseGapSum_le (pcigwPsi Mbar piStar cover)
        (gapBar d1 rv Mbar piStar) η lam hη halg.2.1 hgap
    _ ≤ _ := div_le_div_of_nonneg_right hcardReal hη.le
