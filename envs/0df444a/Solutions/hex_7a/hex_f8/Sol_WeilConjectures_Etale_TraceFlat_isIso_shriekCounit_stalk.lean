-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.isIso_shriekCounit_stalk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:32:55.65309+00:00
-- url     : https://prove2.me/submissions/1753bd4f-d677-4d7e-a62c-b7281bf1dbeb

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.isIso_shriekCounit_stalk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end Square

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

local notation "s" => u ≫ (a ≫ f)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

section Section

variable {P : Scheme.{0}}
  (d : V ⟶ P)
  [IsOpenImmersion d]
  [IsClosedImmersion d]
  (p : P ⟶ V)

end Section
end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V P C : Scheme.{0}}
  (d : V ⟶ P)
  [IsOpenImmersion d]
  [IsClosedImmersion d]
  (p : P ⟶ V)
  (b : P ⟶ C)
  (a : V ⟶ C)
  {K : Type}
  [Field K]
  [IsAlgClosed K]
  (u : Spec (.of K) ⟶ V)

set_option backward.isDefEq.respectTransparency.types false in

/-- The counit of $j_!\dashv j^{*}$ is an isomorphism at points of the open -/
theorem _root_.solution {U Y : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j]
    (v : Spec (.of K) ⟶ U) (H : SmallEtaleAbelianSheaf Y) :
    IsIso ((Scheme.pointSmallEtale (v ≫ j)).sheafFiber.map ((shriekAdj j).counit.app H)) := by
  let ε := (shriekAdj j).counit.app H
  let ι := (shriekAdj j).unit.app ((restr j).obj H)
  have ht : ι ≫ (restr j).map ε = 𝟙 _ := (shriekAdj j).right_triangle_components H
  haveI : IsIso (ι ≫ (restr j).map ε) := by rw [ht]; infer_instance
  haveI : IsIso ι := inferInstanceAs (IsIso ((shriekAdj j).unit.app ((restr j).obj H)))
  haveI : IsIso ((restr j).map ε) := IsIso.of_isIso_comp_left ι _
  haveI : IsIso ((smallEtalePullback j).map ε) :=
    (isIso_map_iff_of_iso (restrIsoPullback j) ε).mp inferInstance
  exact (isIso_map_iff_of_iso (sheafFiberPullbackIso j v) ε).mpr
    (inferInstanceAs (IsIso ((Scheme.pointSmallEtale v).sheafFiber.map
      ((smallEtalePullback j).map ε))))

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

variable (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)


end WeilConjectures.Etale.TraceFlat
end
end
end
end
end
end

end
