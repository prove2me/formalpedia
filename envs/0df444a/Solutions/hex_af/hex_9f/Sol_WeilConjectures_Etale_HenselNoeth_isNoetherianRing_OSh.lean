-- Prove2me | solution 1 for WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:35:28.757721+00:00
-- url     : https://prove2.me/submissions/7eac4525-c755-4e04-924f-de0d05c6a66c

import Mathlib
import Definitions.hex_4d.hex_f4.Def_WeilConjectures_Etale_AdicCompletionFlat
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_fe.hex_ea.Def_WeilConjectures_Etale_AdicCompletionFlatHeavy
import Theorems.hex_7c.hex_c4.Thm_WeilConjectures_Etale_HenselNoeth_flat_comp_of_flat
import Theorems.hex_d7.hex_06.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_of_isAdicComplete_span

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.Etale.HenselNoeth

set_option backward.isDefEq.respectTransparency.types false

universe u

section Nbhd

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

variable {s}

variable {R R0 : CommRingCat.{u}}
  {g : Spec R ⟶ S}
  [Etale g]
  {ψ : R ⟶ CommRingCat.of Ω}
  {h : Spec.map ψ ≫ g = s}
  {g0 : Spec R0 ⟶ S}
  [Etale g0]

variable (s)

end Nbhd

section Affine

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The strict henselization of a noetherian ring at a geometric point is noetherian -/
theorem _root_.solution [IsNoetherianRing A] : IsNoetherianRing (OSh s) := by
  have hJ : (Jsh s).FG := Ideal.FG.map (IsNoetherian.noetherian _) _
  have hm := maximalIdeal_OSh_eq s
  have hjac : Jsh s ≤ Ideal.jacobson ⊥ := hm ▸ IsLocalRing.maximalIdeal_le_jacobson _
  have : (Jsh s).IsMaximal := hm ▸ IsLocalRing.maximalIdeal.isMaximal _
  let := Ideal.Quotient.field (Jsh s)
  have : IsNoetherianRing (OSh s ⧸ Jsh s) := inferInstance
  refine isNoetherianRing_of_forall_fin (Jsh s) hJ hjac fun l x ↦ ?_
  obtain ⟨R, g, _, ψ, h, b, xs, hxs⟩ := exists_refine s (.of A) (𝟙 _) (ψA s) (hA s) x
  let : Algebra A R := (nbhdHom b).hom.toAlgebra
  have : Algebra.Etale A R := RingHom.etale_algebraMap.mp (nbhdHom_etale b)
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  refine ⟨R, inferInstance, (ιR s R g ψ h).hom, xs, hxs,
    flat_comp_of_flat (Jsh s) hJ _ (flat_ιR s R g ψ h) ((RingHom.ker (ψA s).hom).map
      (nbhdHom b).hom) ?_⟩
  rw [Ideal.map_map, ← CommRingCat.hom_comp, nbhdHom_ιR]

end Affine

end WeilConjectures.Etale.HenselNoeth
end

end
