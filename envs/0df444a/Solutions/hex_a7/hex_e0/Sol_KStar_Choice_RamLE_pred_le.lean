-- Prove2me | solution 1 for KStar.Choice.RamLE.pred_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:12.439139+00:00
-- url     : https://prove2.me/submissions/980ddfdd-35db-41bd-8c73-ec996b704582

import Definitions.hex_df.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
namespace KStar.Choice
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}
private theorem prime_sub_one_le_ramification_degree {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] {l : ℕ} (hl : l.Prime) {z : L} (hz : IsPrimitiveRoot z l) (P : Ideal (𝓞 E))
    [P.IsPrime] [P.LiesOver (Ideal.span {(l : ℤ)})] :
    l - 1 ≤ P.ramificationIdx ℤ * Module.finrank E L := by
  have := Fact.mk hl
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨⟨Q, hQ1, hQ2⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) P
  have hQ3 : Q.LiesOver (Ideal.span {(l : ℤ)}) := Ideal.LiesOver.trans Q P _
  have hc : IsCyclotomicExtension {l} ℚ (IntermediateField.adjoin ℚ {z}) :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  set R := Q.under (𝓞 (IntermediateField.adjoin ℚ {z}))
  have hR : R.LiesOver (Ideal.span {(l : ℤ)}) := Ideal.LiesOver.tower_bot Q R _
  have h1 := Ideal.ramificationIdx_below_dvd (R := ℤ) R Q
  rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime l _ R] at h1
  have h2 := Nat.le_of_dvd (Ideal.ramificationIdx_pos _ _) h1
  rw [Ideal.ramificationIdx_tower (R := ℤ) P Q] at h2
  refine h2.trans (Nat.mul_le_mul_left _ ?_)
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(l : ℤ)}) (by simpa using hl.ne_zero) P
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have := (IsDedekindDomain.primesOver_finite P (𝓞 L)).fintype
  have h3 := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 L) L] at h3
  rw [← h3]
  refine le_trans ?_ (Finset.single_le_sum (f := fun q : P.primesOver (𝓞 L) =>
    q.1.ramificationIdx (𝓞 E) * q.1.inertiaDeg (𝓞 E)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨Q, hQ1, hQ2⟩))
  exact Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos _ _)
end KStar.Choice
end

set_option autoImplicit false
open NumberField
open KStar KStar.Choice
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}
namespace KStar.Choice
namespace RamLE
theorem _root_.solution {E : Type*} [Field E] [NumberField E] {l e : ℕ} (hl : l.Prime)
    (h : RamLE E l e) : l - 1 ≤ e * rootDeg E l := by
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨P, hP, hPl, he⟩ := h
  have : NumberField (CyclotomicField l E) := IsCyclotomicExtension.numberField {l} E _
  exact (prime_sub_one_le_ramification_degree hl (IsCyclotomicExtension.zeta_spec l E (CyclotomicField l E)) P).trans
    (Nat.mul_le_mul_right _ he)
end RamLE
end KStar.Choice
