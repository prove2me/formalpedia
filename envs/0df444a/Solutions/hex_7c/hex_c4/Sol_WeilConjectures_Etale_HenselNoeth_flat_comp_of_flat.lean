-- Prove2me | solution 1 for WeilConjectures.Etale.HenselNoeth.flat_comp_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:34:05.36526+00:00
-- url     : https://prove2.me/submissions/d2fb9400-d0d2-4c5c-9a85-d06aaa921848

import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat
import Definitions.hex_4d.hex_f4.Def_WeilConjectures_Etale_AdicCompletionFlat
import Definitions.hex_fe.hex_ea.Def_WeilConjectures_Etale_AdicCompletionFlatHeavy
import Theorems.hex_91.hex_3d.Thm_WeilConjectures_Etale_HenselNoeth_flat_of_quotients
import Theorems.hex_d7.hex_06.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_of_isAdicComplete_span

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselNoeth.flat_comp_of_flat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselNoeth

universe u

variable {S : Type u} [CommRing S] (J : Ideal S)

/-- Flatness of a noetherian ring into the completion of a flat algebra -/
theorem _root_.solution (hJ : J.FG) [IsNoetherianRing (S ⧸ J)] {B : Type u} [CommRing B]
    [IsNoetherianRing B] (ψ : B →+* S) (hψ : ψ.Flat) (I : Ideal B) (hI : I.map ψ = J) :
    ((algebraMap S (AdicCompletion J S)).comp ψ).Flat := by
  have := isNoetherianRing_adicCompletion J hJ
  have hmap : I.map ((algebraMap S (AdicCompletion J S)).comp ψ) =
      J.map (algebraMap S (AdicCompletion J S)) := by
    rw [← Ideal.map_map, hI]
  refine flat_of_quotients ψ _ hψ I (hmap ▸ map_algebraMap_le_jacobson J hJ) (fun m t ↦ ?_)
    (fun m s hs ↦ ?_)
  · rw [hmap]
    exact adic_exists_sub_mem J hJ m t
  · rw [hmap] at hs
    rw [hI]
    exact mem_pow_of_algebraMap_adic J m s hs

end WeilConjectures.Etale.HenselNoeth
end

end
