-- Prove2me | solution 1 for WeilConjectures.Etale.locallyProjective_of_finite_over_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:58.022152+00:00
-- url     : https://prove2.me/submissions/8b144878-a3d7-4873-92f3-ee14f34c34ce

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Theorems.hex_f5.hex_41.Thm_AlgebraicGeometry_section_is_closed_immersion
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.locallyProjective_of_finite_over_spec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.Etale

/-- A finite morphism to a scheme finite over a finitely generated algebra is locally projective -/
theorem _root_.solution (K : Type) [Field K] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {Z Q : Scheme.{0}} (ζ : Z ⟶ Q) [IsFinite ζ]
    (s : Q ⟶ Spec (.of B)) [IsFinite s] : LocallyProjective K ζ := by
  let w : Spec (.of B) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K B))
  haveI : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hZ : LocallyProjective K (ζ ≫ s) := locallyProjective_of_finite_spec K B (ζ ≫ s)
  have h1 := WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst s (ζ ≫ s) w hZ
  let γ : Z ⟶ pullback s (ζ ≫ s) := pullback.lift ζ (𝟙 Z) (by simp)
  have hγ : γ ≫ pullback.snd s (ζ ≫ s) = 𝟙 Z := pullback.lift_snd _ _ _
  haveI : IsClosedImmersion γ := AlgebraicGeometry.section_is_closed_immersion (pullback.snd s (ζ ≫ s)) γ hγ
  have h2 := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed γ h1
  rwa [pullback.lift_fst] at h2

end WeilConjectures.Etale
end

end
