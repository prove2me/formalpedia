-- Prove2me | solution 1 for WeilConjectures.Etale.isUnit_ramificationIdx_and_isSeparable_of_isGaloisGroup
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:08.058377+00:00
-- url     : https://prove2.me/submissions/b316c75a-6816-47d6-88d7-7059275ffef6

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnit_ramificationIdx_and_isSeparable_of_isGaloisGroup`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Tameness in a Galois extension of degree invertible in the base -/
theorem _root_.solution
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (hG : IsUnit ((Nat.card G : ℕ) : A))
    (P : Ideal B) [P.IsPrime]
    [Algebra (Localization.AtPrime (P.under A)) (Localization.AtPrime P)]
    [Localization.AtPrime.IsLiesOverAlgebra (P.under A) P] :
    IsUnit ((P.ramificationIdx A : ℕ) : A) ∧
      Algebra.IsSeparable (P.under A).ResidueField P.ResidueField := by
  set p := P.under A

  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
    Ideal.inertiaDegIn_eq_inertiaDeg p P G] at hfund
  have he : P.ramificationIdx A ∣ Nat.card G :=
    ⟨(p.primesOver B).ncard * P.inertiaDeg A, by rw [← hfund]; ring⟩
  have hf : P.inertiaDeg A ∣ Nat.card G :=
    ⟨(p.primesOver B).ncard * P.ramificationIdx A, by rw [← hfund]; ring⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := he
    rw [hk, Nat.cast_mul] at hG
    exact isUnit_of_mul_isUnit_left hG
  · rw [Ideal.inertiaDeg_def] at hf
    have hcard : (Nat.card G : ℕ) ≠ 0 := Nat.card_pos.ne'
    have hpos : 0 < Module.finrank p.ResidueField P.ResidueField :=
      Nat.pos_of_ne_zero fun h0 => hcard (Nat.eq_zero_of_zero_dvd (h0 ▸ hf))
    have : FiniteDimensional p.ResidueField P.ResidueField :=
      Module.finite_of_finrank_pos hpos
    obtain ⟨q, hq⟩ := ExpChar.exists p.ResidueField
    obtain ⟨n, hn⟩ := finInsepDegree_eq_pow p.ResidueField P.ResidueField q

    have hGk : ((Nat.card G : ℕ) : p.ResidueField) ≠ 0 := by
      have : IsUnit ((Nat.card G : ℕ) : p.ResidueField) := by
        simpa using hG.map (algebraMap A p.ResidueField)
      exact this.ne_zero
    have hins : Field.finInsepDegree p.ResidueField P.ResidueField = 1 := by
      rw [hn]
      rcases hq with _ | ⟨hqp⟩
      · simp
      · rcases n with _ | n
        · simp
        · exfalso
          have hdvd : q ∣ Nat.card G := by
            refine dvd_trans (dvd_pow_self q n.succ_ne_zero) (dvd_trans ?_ hf)
            rw [← hn, ← Field.finSepDegree_mul_finInsepDegree]
            exact Dvd.intro_left _ rfl
          exact hGk ((CharP.cast_eq_zero_iff p.ResidueField q _).2 hdvd)
    rw [← Field.finSepDegree_eq_finrank_iff, ← Field.finSepDegree_mul_finInsepDegree, hins,
      mul_one]

end WeilConjectures.Etale

end
