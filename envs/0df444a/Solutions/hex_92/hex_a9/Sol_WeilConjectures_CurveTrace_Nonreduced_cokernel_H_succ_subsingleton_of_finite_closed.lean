-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.cokernel_H_succ_subsingleton_of_finite_closed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:17:03.008196+00:00
-- url     : https://prove2.me/submissions/cd41f01d-af30-478a-a240-f71cd06c4b65

import Mathlib
import Definitions.hex_32.hex_e0.Def_WeilConjectures_CurveTrace_HcCoeffHeavy2
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.cokernel_H_succ_subsingleton_of_finite_closed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Cohomology in positive degree of a cokernel supported on a finite closed subset vanishes -/
theorem _root_.solution
    {k : Type} [Field k] [IsSepClosed k] {Y T : Scheme.{0}}
    (b : Y ⟶ Spec (.of k)) (i : T ⟶ Y) [IsClosedImmersion i] [IsFinite (i ≫ b)]
    {F G : SmallEtaleAbelianSheaf Y} (t : F ⟶ G)
    (h : IsIso ((restr (jCompl i)).map t)) (q : ℕ) :
    Subsingleton ((cokernel t).H (q + 1)) := by
  let C := cokernel t
  let R := restr (jCompl i)
  let _ : R.IsLeftAdjoint := (restrAdj (jCompl i)).isLeftAdjoint
  have : IsIso (R.map t) := h
  have hz : IsZero (R.obj C) :=
    (isZero_cokernel_of_epi (R.map t)).of_iso (PreservesCokernel.iso R t)
  let S := excisionComplex i C
  have hS := excision_shortExact i C
  have hz₁ : IsZero S.X₁ := (shriek (jCompl i)).map_isZero hz
  have : Mono S.g := (ShortComplex.exact_iff_mono S (hz₁.eq_of_src _ _)).mp hS.exact
  have : Epi S.g := hS.epi_g
  have : IsIso S.g := isIso_of_mono_of_epi S.g
  let e := (Sheaf.functorH (smallEtaleSiteTopology Y) (q + 1)).mapIso (asIso S.g)
  let e' := HClosedEquiv i ((smallEtalePullback i).obj C) (q + 1)
  have hV := WeilConjectures.CurveTrace.subsingleton_H_succ_of_isFinite
    (i ≫ b) ((smallEtalePullback i).obj C) q
  exact ⟨fun x y => e.addCommGroupIsoToAddEquiv.injective (e'.injective
    (hV.elim _ _))⟩

end WeilConjectures.CurveTrace.Nonreduced
end

end
