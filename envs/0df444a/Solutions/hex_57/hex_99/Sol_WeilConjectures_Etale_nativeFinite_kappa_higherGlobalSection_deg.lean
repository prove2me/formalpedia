-- Prove2me | solution 1 for WeilConjectures.Etale.nativeFinite_kappa_higherGlobalSection_deg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:34:58.458154+00:00
-- url     : https://prove2.me/submissions/eeadf36f-b968-4661-a6e5-4abbb2462c79

import Mathlib
import Theorems.hex_84.hex_12.Thm_WeilConjectures_PoincareDuality_TraceFK_sheafIso_section_square_cancel
import Theorems.hex_2f.hex_6a.Thm_WeilConjectures_Etale_nativeFinite_Gamma_higherGlobalSection_deg
import Theorems.hex_f3.hex_d2.Thm_WeilConjectures_Etale_nativeFinite_kappa_homology_action_deg

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteKappaHomologyAction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeFinite_kappa_higherGlobalSection_deg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)


open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The composite $\kappa$ on global sections in degree $n+1$ -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (n : ℕ) (z : F.H (n + 1)) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((n + 1 : ℕ) : ℤ)
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let a := rightDerivedPlusReadNatIso H (n + 1) ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) (n + 1)).symm
    let b := rightDerivedPlusReadNatIso G (n + 1) ≪≫
      (higherDirectImageRightDerivedNatIso q (n + 1)).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    κ.hom.app (op (topEtale S))
      (higherGlobalSection (p ≫ q) (n + 1) (extPrecompIso eP F (n + 1) z)) =
    higherGlobalSection q (n + 1)
      (extPrecompIso eQ (Pp.obj F) (n + 1) ((HFiniteEquiv p F (n + 1)).symm z)) := by
  intro SP H₂ Pp G H a b u α κ eP eQ
  exact sheafIso_section_square_cancel κ _ _ _
    (nativeFinite_kappa_homology_action_deg p q R n) (topEtale S) _ _
    (nativeFinite_Gamma_higherGlobalSection_deg p q R n z)

end WeilConjectures.Etale
end

end
