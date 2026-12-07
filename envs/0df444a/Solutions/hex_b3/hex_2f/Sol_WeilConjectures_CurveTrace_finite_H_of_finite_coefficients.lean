-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finite_H_of_finite_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:33:49.100005+00:00
-- url     : https://prove2.me/submissions/ad98f5e1-da3b-49a6-88a1-97b8c5c8495b

import Mathlib
import Definitions.hex_2d.hex_d1.Def_WeilConjectures_CurveTrace_PerfectFiniteCoefficients
import Theorems.hex_7e.hex_77.Thm_WeilConjectures_TraceFormula_Finiteness_cauchySC_shortExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.finite_H_of_finite_coefficients`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

/-- Finite cohomology for all finite coefficients from prime coefficients -/
theorem _root_.solution (E : Ab.{1} ⥤ SmallEtaleAbelianSheaf X)
    [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (n : ℕ)
    (hprime : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ∣ n → ∀ q : ℕ,
      Finite ((E.obj (TorsionColim.zmodAb.{0} ℓ)).H q)) :
    ∀ (M : Ab.{1}), Finite (ToType M) → (∀ m : ToType M, n • m = 0) →
      ∀ q : ℕ, Finite ((E.obj M).H q) := by
  have key : ∀ k : ℕ, ∀ M : Ab.{1}, Finite (ToType M) → Nat.card (ToType M) = k →
      (∀ m : ToType M, n • m = 0) → ∀ q : ℕ, Finite ((E.obj M).H q) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro M hMf hk hM q
      by_cases h1 : k = 1
      · subst h1
        have : Subsingleton (ToType M) := (Nat.card_eq_one_iff_unique.1 hk).1
        have hz := E.map_isZero ((AddCommGrpCat.isZero_iff_subsingleton).2 this)
        have : Subsingleton ((E.obj M).H q) := subsingleton_H_of_isZero hz q
        exact Finite.of_subsingleton
      obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd h1
      have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      have : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := ToType M) ℓ (hk ▸ hdvd)
      have hS := cauchySC_shortExact M ℓ x hx
      have hℓn : ℓ ∣ n := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hM x)
      have hx' : ℓ • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
      let f := zmodToAb M ℓ x hx'
      let Q := (cauchySC M ℓ x hx').X₃
      have hinj : Function.Injective f.hom := (AddCommGrpCat.mono_iff_injective _).1 hS.mono_f
      have hQf : Finite (ToType Q) := Quotient.finite _
      have hcard : Nat.card (ToType M) = Nat.card (ToType Q) * Nat.card f.hom.range :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
      have hR : Nat.card f.hom.range = ℓ := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun y => AddMonoidHom.mem_range (f := f.hom))]
        change Nat.card (Set.range f.hom) = ℓ
        rw [Nat.card_range_of_injective hinj]
        change Nat.card (ULift (ZMod ℓ)) = ℓ
        rw [Nat.card_ulift, Nat.card_zmod]
      have hQ : Nat.card (ToType Q) < k := by
        rw [← hk, hcard, hR]
        have hpos : 0 < Nat.card (ToType Q) := Nat.card_pos
        have htwo := hℓ.two_le
        nlinarith
      have hQn : ∀ m : ToType Q, n • m = 0 := by
        intro m
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective f.hom.range m
        change n • (QuotientAddGroup.mk' f.hom.range y : ToType M ⧸ f.hom.range) = 0
        rw [← (QuotientAddGroup.mk' f.hom.range).map_nsmul, hM y, map_zero]
      have : Finite (((cauchySC M ℓ x hx').map E).X₁.H q) := by
        change Finite ((E.obj (TorsionColim.zmodAb.{0} ℓ)).H q)
        exact hprime ℓ hℓ hℓn q
      have : Finite (((cauchySC M ℓ x hx').map E).X₃.H q) := by
        change Finite ((E.obj Q).H q)
        exact ih _ hQ Q hQf rfl hQn q
      exact finite_H_middle (hS.map_of_exact E) q
  exact fun M hM hn q => key _ M hM rfl hn q

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

end WeilConjectures.CurveTrace
end

end
