-- Prove2me | solution 1 for WeilConjectures.Etale.nonempty_higherDirectImage_comp_iso_of_preservesHomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:33:55.060586+00:00
-- url     : https://prove2.me/submissions/71da3572-0dbd-47dc-b685-6f354f5ad38a

import Mathlib
import Definitions.hex_2a.hex_d3.Def_WeilConjectures_Etale_ProperBaseChangeInj
import Theorems.hex_10.hex_f8.Thm_WeilConjectures_P1Proper_N18_isZero_higherDirectImage_succ_of_preservesHomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nonempty_higherDirectImage_comp_iso_of_preservesHomology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Higher direct images of a composite through an exact direct image -/
theorem _root_.solution
    {X Y Z : Scheme.{0}} (π : Y ⟶ X) [(smallEtalePushforward π).PreservesHomology] (p : X ⟶ Z)
    (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Nonempty ((WeilConjectures.Etale.higherDirectImage (π ≫ p) q).obj G ≅
      (WeilConjectures.Etale.higherDirectImage p q).obj ((smallEtalePushforward π).obj G)) := by
  cases q with
  | zero =>
    exact ⟨(WeilConjectures.Etale.higherDirectImageZeroIso (π ≫ p)).app G ≪≫
      ((smallEtalePushforwardComp π p).app G).symm ≪≫
      ((WeilConjectures.Etale.higherDirectImageZeroIso p).app
        ((smallEtalePushforward π).obj G)).symm⟩
  | succ n =>
    exact ⟨WeilConjectures.Etale.ProperBaseChange.higherDirectImageCompIso π p G
      (WeilConjectures.P1Proper.N18.isZero_higherDirectImage_succ_of_preservesHomology π G)
      n⟩
end

end
