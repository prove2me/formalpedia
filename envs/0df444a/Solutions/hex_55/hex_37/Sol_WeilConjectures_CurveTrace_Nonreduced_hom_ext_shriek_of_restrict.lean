-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.hom_ext_shriek_of_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:11.689802+00:00
-- url     : https://prove2.me/submissions/dc2bca0e-341c-48d7-9007-0c0a14cba3e5

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.hom_ext_shriek_of_restrict`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in

/-- Maps into an extension by zero are determined on the open subset -/
theorem _root_.solution {Y P : Scheme.{0}} (jY : Y ⟶ P) [IsOpenImmersion jY]
    {H : SmallEtaleAbelianSheaf P} {M : SmallEtaleAbelianSheaf Y} (φ ψ : H ⟶ (shriek jY).obj M)
    (h : (smallEtalePullback jY).map φ = (smallEtalePullback jY).map ψ) : φ = ψ := by

  have hin : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y),
      (Scheme.pointSmallEtale (t ≫ jY)).sheafFiber.map φ =
        (Scheme.pointSmallEtale (t ≫ jY)).sheafFiber.map ψ := by
    intro Ω _ _ t
    rw [← cancel_mono ((sheafFiberPullbackIso jY t).hom.app ((shriek jY).obj M)),
      (sheafFiberPullbackIso jY t).hom.naturality, (sheafFiberPullbackIso jY t).hom.naturality]
    simp only [Functor.comp_map, h]
  have hP := isConservative_pointSmallEtale_ulift (fun x : P ↦ algPt P x) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, algPt_default P x⟩)
  refine (hP.jointlyFaithful Ab.{1}).map_injective (fun Φ ↦ ?_)
  obtain ⟨_, ⟨x⟩⟩ := Φ
  change (Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt P x))).sheafFiber.map φ =
    (Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt P x))).sheafFiber.map ψ
  rw [← cancel_mono ((sheafFiberUliftIso (Scheme.pointSmallEtale (algPt P x))).hom.app _),
    (sheafFiberUliftIso _).hom.naturality, (sheafFiberUliftIso _).hom.naturality]
  congr 1
  by_cases hx : algPt P x default ∈ Set.range jY
  · have hr : Set.range (algPt P x) ⊆ Set.range jY := by
      rintro _ ⟨a, rfl⟩
      rwa [Subsingleton.elim a default]
    have e := hin (IsOpenImmersion.lift jY (algPt P x) hr)
    rwa [IsOpenImmersion.lift_fac] at e
  · exact (isZero_shriekStalkOffOpen jY (algPt P x) hx M).eq_of_tgt _ _

end WeilConjectures.CurveTrace.Nonreduced
end

end
