-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.CurveDu.bijective_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:04.857601+00:00
-- url     : https://prove2.me/submissions/4a11d6fa-c95c-46d8-afbe-5de42ca513d3

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.CurveDu.bijective_of_gen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.CurveDu

set_option backward.isDefEq.respectTransparency.types false

/-- A homomorphism between groups of order $n$ hitting an element of order divisible by $n$ is bijective -/
theorem _root_.solution {A H : Type*} [AddCommGroup A] [AddCommGroup H] (Dm : A →+ H) (n : ℕ)
    (hn : n ≠ 0) (hA : Nat.card A = n) (hH : Nat.card H = n) (y₀ : A)
    (hk : ∀ k : ℤ, k • Dm y₀ = 0 → (n : ℤ) ∣ k) : Function.Bijective Dm := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact hn)
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact hn)
  have h1 : addOrderOf y₀ ∣ n :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [← hA]; exact card_nsmul_eq_zero')
  have h2 : n ∣ addOrderOf y₀ := by
    have := hk (addOrderOf y₀)
      (by rw [natCast_zsmul, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
    exact_mod_cast this
  have hord : addOrderOf y₀ = n := Nat.dvd_antisymm h1 h2
  have htop : AddSubgroup.zmultiples y₀ = ⊤ :=
    AddSubgroup.eq_top_of_card_eq (H := AddSubgroup.zmultiples y₀)
      (by rw [Nat.card_zmultiples, hord, hA])
  have hinj : Function.Injective Dm := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (by rw [htop]; exact AddSubgroup.mem_top y)
    rw [map_zsmul] at hy
    obtain ⟨m, rfl⟩ := hk k hy
    rw [mul_comm, mul_smul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero, smul_zero]
  exact hinj.bijective_of_nat_card_le (by rw [hA, hH])

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end WeilConjectures.PoincareDuality.CurveDu
end

end
