-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedShriek_isZero_restr
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:32:26.508326+00:00
-- url     : https://prove2.me/submissions/42aee26b-0673-4ebc-8ccd-b5198e473ad5

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedShriek_isZero_restr`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable (n : ℕ)
  {Y Y' : Scheme.{0}}
  (g : Y' ⟶ Y)
  [IsFinite g]
  (σ : Y ⟶ Y)
  [IsIso σ]
  (σ' : Y' ⟶ Y')
  [IsIso σ']

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

include ιZ S1 in
/-- Extension by zero of a closed pushforward vanishes off the closed part -/
theorem _root_.solution (M : SmallEtaleAbelianSheaf Zh) :
    IsZero ((restr (jCompl ib)).obj ((shriek ι).obj ((smallEtalePushforward ip).obj M))) := by
  have := closedShriek_isEmpty ι ib ip ιZ S1
  have h₁ : IsZero ((restr (pullback.fst ι (jCompl ib))).obj ((smallEtalePushforward ip).obj M)) :=
    isZero_restr_pushforward (pullback.fst ι (jCompl ib)) ip M
  have h₂ : IsZero ((smallEtalePullback (pullback.fst ι (jCompl ib))).obj
      ((smallEtalePushforward ip).obj M)) :=
    h₁.of_iso ((restrIsoPullback (pullback.fst ι (jCompl ib))).app _).symm
  have h₃ : IsZero ((smallEtalePullback (jCompl ib)).obj
      ((shriek ι).obj ((smallEtalePushforward ip).obj M))) :=
    ((shriek (pullback.snd ι (jCompl ib))).map_isZero h₂).of_iso
      ((shriekBaseChangeIso ι (jCompl ib)).app _)
  exact h₃.of_iso ((restrIsoPullback (jCompl ib)).app _)

variable (σ : Xb ⟶ Xb)
  (σZ : Zb ⟶ Zb)

variable {Z U : Scheme.{0}}
  (iZ : Z ⟶ U)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}}
  (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι]
  (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib]
  (ip : Zh ⟶ Ub)
  [IsClosedImmersion ip]
  (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ]
  (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U)

variable (σ : Xb ⟶ Xb)
  [IsIso σ]
  (σZ : Zb ⟶ Zb)
  [IsIso σZ]

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
