-- Prove2me | solution 1 for WeilConjectures.Etale.shriekAdj_counit_comp_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:09.739182+00:00
-- url     : https://prove2.me/submissions/9bfb61f3-7f99-4c70-9c14-5abe979ec6b2

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekAdj_counit_comp_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- The counit of extension by zero along a composite of étale maps -/
theorem _root_.solution {W U P : Scheme.{0}} (ι : W ⟶ U) [Etale ι] (j : U ⟶ P) [Etale j]
    (M : SmallEtaleAbelianSheaf P) :
    (shriekAdj (ι ≫ j)).counit.app M =
      (shriekCompIso ι j).hom.app ((restr (ι ≫ j)).obj M) ≫
        (shriek j).map ((shriek ι).map ((restrCompIso ι j).hom.app M)) ≫
          (shriek j).map ((shriekAdj ι).counit.app ((restr j).obj M)) ≫ (shriekAdj j).counit.app M := by
  have h := NatTrans.congr_app (Adjunction.leftAdjointUniq_hom_counit (shriekAdj (ι ≫ j))
    (((shriekAdj ι).comp (shriekAdj j)).ofNatIsoRight (restrCompIso ι j).symm)) M
  rw [← h, NatTrans.comp_app, Functor.whiskerLeft_app]
  refine congrArg (fun t => t ≫ _) (rfl : (shriekCompIso ι j).hom.app ((restr (ι ≫ j)).obj M) = _) |>.symm.trans ?_
  rw [← Adjunction.homEquiv_symm_id, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    Adjunction.homEquiv_counit, Adjunction.comp_counit_app]
  simp only [Iso.symm_inv, Category.id_comp, Functor.comp_map]

end WeilConjectures.Etale
end

end
