-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_pullbackH_of_universalHomeo
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:40.548129+00:00
-- url     : https://prove2.me/submissions/1e842d23-0925-45b8-b97f-7e9c72f30387

import Mathlib
import Definitions.hex_fd.hex_9a.Def_WeilConjectures_Etale_CohPullbackIso
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo
import Theorems.hex_60.hex_45.Thm_WeilConjectures_PoincareDuality_TraceFK_res_freeTerminal_coefficient
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_pullbackH_of_universalHomeo`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Étale cohomology is invariant under universal homeomorphisms -/
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] (Λ : Ab.{1}) (q : ℕ) :
    Function.Bijective (pullbackH f Λ q) := by
  let a := extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X))
    (const X Λ) q
  let b := extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y) (termIsTerminal Y))
    (const Y Λ) q
  have hr := WeilConjectures.HigherDirectImage.Res.bijective_res_of_universalHomeo f (const X Λ) q
  have hc := CohPb.ext_postcomp_bijective
    (X := freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) (constIso f Λ) q
  have key : ∀ y, (GabberAffine.res f (const X Λ) q (a y)).comp (Ext.mk₀ (constIso f Λ).hom)
      (add_zero q) = b (pullbackH f Λ q y) := by
    intro y
    rw [pullbackH_eq_coeff]
    exact WeilConjectures.PoincareDuality.TraceFK.res_freeTerminal_coefficient f (const X Λ) (const Y Λ)
      (constIso f Λ).hom q y
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · apply a.injective
    apply hr.1
    apply hc.1
    change (GabberAffine.res f (const X Λ) q (a x)).comp (Ext.mk₀ (constIso f Λ).hom) (add_zero q) =
      (GabberAffine.res f (const X Λ) q (a y)).comp (Ext.mk₀ (constIso f Λ).hom) (add_zero q)
    rw [key, key, h]
  · obtain ⟨w, hw⟩ := hc.2 (b z)
    obtain ⟨v, hv⟩ := hr.2 w
    obtain ⟨x, hx⟩ := a.surjective v
    refine ⟨x, b.injective ?_⟩
    rw [← key, hx, hv]
    exact hw

end WeilConjectures.Etale
end

end
