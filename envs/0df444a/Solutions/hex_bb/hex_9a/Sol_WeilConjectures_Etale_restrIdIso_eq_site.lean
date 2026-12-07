-- Prove2me | solution 1 for WeilConjectures.Etale.restrIdIso_eq_site
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:19.463306+00:00
-- url     : https://prove2.me/submissions/a726d05e-0fe7-4cfc-bdde-41592ab99233

import Mathlib
import Theorems.hex_c3.hex_a3.Thm_WeilConjectures_Etale_conjugateEquiv_etaleMapIdIso_hom
import Theorems.hex_2d.hex_ea.Thm_WeilConjectures_Etale_conjugateEquiv_restrIdIso_hom
import Theorems.hex_fc.hex_26.Thm_WeilConjectures_Homological_conjugateEquiv_sheafPushforwardContinuousNatTrans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrIdIso_eq_site`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open private FiniteFields.Etale.smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

namespace WeilConjectures.Etale

variable {X : Scheme.{0}}

/-- The identification $1^*\cong\mathrm{id}$ through the étale site -/
theorem _root_.solution (X : Scheme.{0}) :
    (restrIdIso X).hom =
      (Functor.sheafPushforwardContinuousIso (etaleMapIdIso X) Ab.{1} (smallEtaleSiteTopology X)
        (smallEtaleSiteTopology X)).hom := by
  apply (conjugateEquiv Adjunction.id (restrAdj (𝟙 X))).injective
  rw [conjugateEquiv_restrIdIso_hom]
  have h := conjugateEquiv_sheafPushforwardContinuousNatTrans (smallEtaleSiteTopology X)
    (smallEtaleSiteTopology X) Ab.{1} Adjunction.id (etaleMapAdj (𝟙 X)) (etaleMapIdIso X).inv
  have hc : conjugateEquiv (etaleMapAdj (𝟙 X)) Adjunction.id (etaleMapIdIso X).inv =
      (FiniteFields.Etale.smallEtaleBaseChangeIdIso X).hom := by
    rw [← cancel_epi (FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv, Iso.inv_hom_id,
      ← conjugateEquiv_etaleMapIdIso_hom, conjugateEquiv_comp, Iso.inv_hom_id]
    exact conjugateEquiv_id _
  rw [hc] at h
  have key : ∀ β : restr (𝟙 X) ⟶ 𝟭 _,
      conjugateEquiv Adjunction.id (restrAdj (𝟙 X)) β =
        conjugateEquiv ((Adjunction.id : 𝟭 (SmallEtaleSite X) ⊣ 𝟭 _).sheafPushforwardContinuous
          (E := Ab.{1}) (smallEtaleSiteTopology X) (smallEtaleSiteTopology X))
          ((etaleMapAdj (𝟙 X)).sheafPushforwardContinuous (E := Ab.{1}) (smallEtaleSiteTopology X)
            (smallEtaleSiteTopology X)) β := by
    intro β
    ext F U x
    simp [conjugateEquiv_apply_app, Adjunction.sheafPushforwardContinuous, restrAdj]
    rfl
  rw [key]
  change _ = conjugateEquiv _ _ (Functor.sheafPushforwardContinuousNatTrans (etaleMapIdIso X).inv Ab.{1}
    (smallEtaleSiteTopology X) (smallEtaleSiteTopology X))
  erw [h]
  simp only [smallEtalePushforwardId, Functor.sheafPushforwardContinuousId', Iso.trans_inv]
  exact Category.id_comp _

end WeilConjectures.Etale
end

end
