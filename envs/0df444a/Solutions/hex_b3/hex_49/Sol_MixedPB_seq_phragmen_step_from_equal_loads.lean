-- Prove2me | solution 1 for MixedPB.seq_phragmen_step_from_equal_loads
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:05:33.334711+00:00
-- url     : https://prove2.me/submissions/3cfd677d-508f-4be4-85e2-f579eaba244c

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

set_option autoImplicit false

namespace MixedPB
namespace PhragEqualLoads

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma earned_ge (I : Instance n P) (ℓ₀ : ℝ) (q : P) (s : ℝ) (hs : ℓ₀ ≤ s) :
    phragmenEarned I (fun _ => ℓ₀) q s = (supporters I q).card * (s - ℓ₀) := by
  unfold phragmenEarned
  simp only [max_eq_right (sub_nonneg.2 hs), Finset.sum_const, nsmul_eq_mul]

lemma earned_le (I : Instance n P) (ℓ₀ : ℝ) (q : P) (s : ℝ) (hs : s ≤ ℓ₀) :
    phragmenEarned I (fun _ => ℓ₀) q s = 0 := by
  unfold phragmenEarned
  simp only [max_eq_left (sub_nonpos.2 hs), Finset.sum_const_zero]

lemma card_pos (I : Instance n P) (q : P) : (0 : ℝ) < (supporters I q).card := by
  have hne : (supporters I q).Nonempty := by simpa [supporters] using I.support_nonempty q
  exact_mod_cast hne.card_pos

end PhragEqualLoads
end MixedPB

open MixedPB MixedPB.PhragEqualLoads in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (ℓ₀ : ℝ) (p : P) (t : ℝ)
    (ht : phragmenEarned I (fun _ => ℓ₀) p t = I.cost p)
    (hmin : ∀ q, AffordableAt I B S q → ∀ s < t,
      phragmenEarned I (fun _ => ℓ₀) q s < I.cost q) :
    t = ℓ₀ + I.cost p / (supporters I p).card ∧
    ∀ q, AffordableAt I B S q →
      I.cost p / (supporters I p).card ≤ I.cost q / (supporters I q).card := by
  have hcp := I.cost_pos p
  have htl : ℓ₀ < t := by
    by_contra hle
    rw [not_lt] at hle
    rw [earned_le I ℓ₀ p t hle] at ht
    linarith
  rw [earned_ge I ℓ₀ p t htl.le] at ht
  have hteq : t = ℓ₀ + I.cost p / (supporters I p).card := by
    have hk := card_pos I p
    field_simp
    linarith
  refine ⟨hteq, fun q hq => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hkq := card_pos I q
  have hs : ℓ₀ + I.cost q / (supporters I q).card < t := by rw [hteq]; linarith
  have := hmin q hq _ hs
  rw [earned_ge I ℓ₀ q _ (by have := div_pos (I.cost_pos q) hkq; linarith),
    add_sub_cancel_left, mul_div_cancel₀ _ hkq.ne'] at this
  exact lt_irrefl _ this
