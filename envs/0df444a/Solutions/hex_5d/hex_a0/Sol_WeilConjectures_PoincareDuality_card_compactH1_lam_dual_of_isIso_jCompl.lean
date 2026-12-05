-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.card_compactH1_lam_dual_of_isIso_jCompl
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:34.145238+00:00
-- url     : https://prove2.me/submissions/76790e29-4534-419b-84d4-4e07c6b2ee62

import Mathlib
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_21.hex_d6.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy2
import Theorems.hex_7e.hex_70.Thm_WeilConjectures_CurveTrace_finite_H_const_one
import Theorems.hex_dd.hex_d9.Thm_WeilConjectures_PoincareDuality_card_hom_le_of_killed
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.card_compactH1_lam_dual_of_isIso_jCompl`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false in
/-- Size of the dual of H¹ with compact support, empty boundary -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsIso (jCompl i)]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Nat.card (SmallEtaleCohomology X ((shriek (jCompl i)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν))) 1 →+ QlZl ℓ) ≤
      Nat.card (Ext (const (openCompl i).toScheme (Lam.{0} ℓ ν))
        (qSh ℓ (openCompl i).toScheme) 1) := by
  let U := (openCompl i).toScheme
  let j := jCompl i
  let d : U ⟶ Spec (.of K) := j ≫ c
  haveI : Nonempty U := ⟨inv j (Classical.arbitrary X)⟩
  haveI : IsIntegral U := isIntegral_of_isOpenImmersion j
  haveI : IsProper d := inferInstanceAs (IsProper (jCompl i ≫ c))
  have hsm : SmoothOfRelativeDimension (0 + 1) (jCompl i ≫ c) := inferInstance
  haveI : SmoothOfRelativeDimension 1 d := by simpa only [Nat.zero_add] using hsm
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hn : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hℓ
  let F := const U (Lam.{0} ℓ ν)
  let hc : _ ≃+ Hfin ℓ U ν 1 :=
    (hIso ((ShriekFin.shriekIsoPushforward j).app F) 1).trans (HFiniteEquiv j F 1)
  haveI : Finite (Hfin ℓ U ν 1) := CurveTrace.finite_H_const_one d (ℓ ^ (ν + 1)) hn
  rw [Nat.card_congr (hc.addMonoidHomCongrLeft (N := QlZl ℓ)).toEquiv,
    Nat.card_congr (extQEquiv ℓ U ν 1).toEquiv]
  apply card_hom_le_of_killed K ℓ ν hn
  intro x
  rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (ν + 1))), ZMod.natCast_self, zero_smul]

end WeilConjectures.PoincareDuality
end

end
