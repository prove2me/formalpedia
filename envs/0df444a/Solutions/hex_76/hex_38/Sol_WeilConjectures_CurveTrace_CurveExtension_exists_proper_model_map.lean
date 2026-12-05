-- Prove2me | solution 1 for WeilConjectures.CurveTrace.CurveExtension.exists_proper_model_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:10.786294+00:00
-- url     : https://prove2.me/submissions/f576b7ec-fb80-4b1e-9491-483119d9df0d

import Mathlib
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Theorems.hex_42.hex_4f.Thm_WeilConjectures_CurveTrace_CurveExtension_extend_generic
import Theorems.hex_13.hex_03.Thm_WeilConjectures_CurveTrace_CurveExtension_generic_comp_base
import Theorems.hex_c1.hex_2a.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.CurveExtension.exists_proper_model_map`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k))

variable [SmoothOfRelativeDimension 1 c] [PerfectField k] [Infinite k]

/-- A smooth curve maps to the proper model of its function field -/
theorem _root_.solution :
    letI : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ∃ (M : CurveModel k X.functionField) (g : X ⟶ M.C),
      g ≫ M.toBase = c ∧ genericMap X ≫ g =
        Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫ genericMap M.C := by
  letI : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField k X.functionField
    (exists_transcendental_finiteDimensional c)
  let f : Spec X.functionField ⟶ M.C :=
    Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫ genericMap M.C
  have hf : f ≫ M.toBase = genericMap X ≫ c := by
    dsimp only [f]
    rw [Category.assoc, generic_comp_base, generic_comp_base, ← Spec.map_comp]
    congr 1
    ext a
    change M.ffEquiv.symm (baseToFunctionField M.toBase a) = baseToFunctionField c a
    rw [← M.ffEquiv_algebraMap a, RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨g, hg, hgf⟩ := extend_generic c M.toBase f hf
  exact ⟨M, g, hg, hgf⟩

end WeilConjectures.CurveTrace.CurveExtension
end

end
