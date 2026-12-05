-- Prove2me | solution 1 for WeilConjectures.Etale.curve_traceDuality_constLam
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:37.948188+00:00
-- url     : https://prove2.me/submissions/4a55df64-7b2d-4b10-a66d-c3af04bb4998

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Theorems.hex_25.hex_ef.Thm_WeilConjectures_PoincareDuality_curve_hasTraceDuality_prime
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
# Solution of `WeilConjectures.Etale.curve_traceDuality_constLam`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

open WeilConjectures WeilConjectures.Etale in

/-- Poincaré duality for a smooth curve with constant torsion coefficients -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {Cb : Scheme.{0}} [IsIntegral Cb]
    (c : Cb ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i] [IsFinite (i ≫ c)] (hℓ : (ℓ : K) ≠ 0) :
    ∃ Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
        →+ QlZl ℓ,
      ∀ ν : ℕ, TraceDuality ℓ i 1 Tr (const (openCompl i).toScheme (Lam.{0} ℓ ν)) := by
  obtain ⟨Tr, hTr⟩ := WeilConjectures.PoincareDuality.curve_hasTraceDuality_prime ℓ c i hℓ
  refine ⟨Tr, fun ν => hTr _ ?_ ⟨ν + 1, ?_⟩⟩
  · have : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    have : Finite (ToType (Lam.{0} ℓ ν)) := inferInstanceAs (Finite (ULift (ZMod (ℓ ^ (ν + 1)))))
    exact isFiniteLocallyConstant_constant _ _
  · have hΛ : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
      ext ⟨x⟩
      simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero]
      apply ULift.ext
      change (ℓ ^ (ν + 1)) • (x : ZMod (ℓ ^ (ν + 1))) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul, hΛ,
      CategoryTheory.Functor.map_zero]
end

end
