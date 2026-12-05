-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.lcComap_mapPB_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:42.921089+00:00
-- url     : https://prove2.me/submissions/5c8c3f6c-b0bf-4054-a373-95630b0f59ba

import Mathlib
import Definitions.hex_21.hex_de.Def_WeilConjectures_Etale_SubalgebraFibreProductMap
import Theorems.hex_d7.hex_c4.Thm_WeilConjectures_Etale_Embed_locallyConstant_comap_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.lcComap_mapPB_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.Etale.Embed

open HenselPair (specAlg lcComap)

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A C K : Type u} [CommRing A] [CommRing C] [CommRing K] [Algebra A C] [Algebra A K]

variable [Algebra.Smooth A C]

/-- Locally constant functions on $\operatorname{Spec}(C\otimes_AB)$ inject into those on $\operatorname{Spec}(C\otimes_AK)$ -/
theorem _root_.solution {M : Type v} [AddCommGroup M] (B : Subalgebra A K) :
    Function.Injective (lcComap M (mapPB (specAlg A C) (specAlg A K) (specAlg A B) (specAlg B K)
      (specAlg_comp_specAlg B))) := by
  have hinj : Function.Injective (mapSub A C K B) := by
    change Function.Injective (LinearMap.lTensor C B.val.toLinearMap)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  rw [mapPB_spec]
  have h1 := (HenselPair.bijective_lcComap_of_isIso M (pullbackSpecIso A C B).inv).1
  have h2 := (HenselPair.bijective_lcComap_of_isIso M (pullbackSpecIso A C K).hom).1
  have h3 : Function.Injective (lcComap M
      (Spec.map (CommRingCat.ofHom (mapSub A C K B).toRingHom))) :=
    locallyConstant_comap_injective (mapSub A C K B).toRingHom hinj
  intro F₁ F₂ h
  rw [HenselPair.lcComap_comp, HenselPair.lcComap_comp, HenselPair.lcComap_comp,
    HenselPair.lcComap_comp] at h
  exact h1 (h3 (h2 h))

end WeilConjectures.Etale.Embed
end

end
