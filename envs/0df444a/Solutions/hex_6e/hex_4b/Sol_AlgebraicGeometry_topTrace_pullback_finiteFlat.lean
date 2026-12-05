-- Prove2me | solution 1 for AlgebraicGeometry.topTrace_pullback_finiteFlat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T12:57:57.901525+00:00
-- url     : https://prove2.me/submissions/917d7abe-f8b7-407d-ba30-5328518de51a

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_dd.hex_20.Def_WeilConjectures_Etale_ProLimitSep
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6c.hex_fe.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy1
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_af.hex_30.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy1
import Definitions.hex_68.hex_11.Def_WeilConjectures_PoincareDuality_CurveTraceExtDualAux
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Definitions.hex_af.hex_9a.Def_WeilConjectures_PoincareDuality_ProperTopTrace
import Definitions.hex_f7.hex_9e.Def_WeilConjectures_PoincareDuality_ProperTopTraceHeavy
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero
import Theorems.hex_5a.hex_f4.Thm_WeilConjectures_Etale_properTrace_transfer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.topTrace_pullback_finiteFlat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.ExtQ (iotaQ)
open scoped AlgebraicGeometry
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.TraceFlat

/-- Under `HFiniteEquiv`, the unit of `f^* ⊣ f_*` on a constant sheaf corresponds to the pullback in cohomology. -/
theorem finiteCohomology_unit {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (A : Ab.{1}) (m : ℕ) (z : SmallEtaleCohomology Y (const Y A) m) :
    HFiniteEquiv f ((smallEtalePullback f).obj (const Y A)) m
        (Sheaf.H.map ((smallEtalePullbackPushforwardAdjunction f).unit.app (const Y A)) m z) =
      hIso (constIso f A).symm m (pullbackH f A m z) := by
  simp only [HFiniteEquiv, AddEquiv.ofBijective_apply, HFinite, AddMonoidHom.comp_apply,
    AddMonoidHom.mk'_apply, extAdj_apply, Sheaf.H.map_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    hIso_apply, Iso.symm_hom,
    pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have ht := (smallEtalePullbackPushforwardAdjunction f).left_triangle_components (const Y A)
  rw [ht, Iso.hom_inv_id]

/-- The transfer of a finite morphism of constant rank `δ` composed with the pullback is multiplication by `δ`. -/
theorem transferH_pullback {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (T : FiniteTrace f) (δ : ℕ) (hδ : ∀ y : Y, f.finrank y = δ) (A : Ab.{1}) (m : ℕ)
    (z : SmallEtaleCohomology Y (const Y A) m) :
    transferH f T A m (pullbackH f A m z) = δ • z := by
  change Sheaf.H.map (T.hom.app (const Y A)) m
    ((HFiniteEquiv f ((smallEtalePullback f).obj (const Y A)) m).symm
      (hIso (constIso f A).symm m (pullbackH f A m z))) = _
  rw [← finiteCohomology_unit f A m z, AddEquiv.symm_apply_apply,
    ← Sheaf.H.map_comp_apply, T.rank δ hδ]
  exact H_map_nsmul_id (const Y A) δ m z

end WeilConjectures.Etale.TraceFlat

/-- SGA 4 XVIII 2.9, (Var 3) and (Var 4 (I)): on a proper, smooth, irreducible variety over an algebraically
closed field, the top-degree trace, after a trivialisation of `Q(n)`, multiplies the pullback by a finite flat
endomorphism of constant rank `δ` by `δ` -/
theorem solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) (n : ℕ) [IsProper g] [SmoothOfRelativeDimension n g]
    [IrreducibleSpace X] (hℓ : (ℓ : K) ≠ 0) (hproj : TraceFormula.Additivity.LocallyProjective K g) :
    ∃ Tr : SmallEtaleCohomology X (qSh ℓ X) (2 * n) ≃+ QlZl ℓ,
      ∀ (π : X ⟶ X) (_ : π ≫ g = g) (δ : ℕ),
        IsFinite π → Flat π → (∀ x : X, π.finrank x = δ) →
          ∀ z, Tr (pullbackH π (qAb ℓ) (2 * n) z) = δ • Tr z := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f := g)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace g
  let t := properTopLevels ℓ hℓ g hproj n
  let w := @asIso _ _ _ _ t.1 (t.2 inferInstance)
  let H := Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * n)
  have : PreservesColimit (CurveTr.Dsh ℓ X) H := CurveTr.preserves_H ℓ X (2 * n)
  let hc := isColimitOfPreserves H (CurveTr.isColimitQSh ℓ X)
  let e := hc.coconePointsIsoOfNatIso (CurveTr.isColimitQ ℓ) w
  refine ⟨e.addCommGroupIsoToAddEquiv.trans AddEquiv.ulift, ?_⟩
  intro π hπ δ hfin hflat hrank z
  haveI := hfin
  haveI := hflat
  haveI : LocallyOfFinitePresentation π :=
    inferInstance
  obtain ⟨ν, y, rfl⟩ := Concrete.isColimit_exists_rep _ hc z
  change (e.hom (pullbackH π (qAb ℓ) (2 * n)
    (Sheaf.H.map ((Const X).map (iotaQ ℓ ν)) (2 * n) y))).down = δ • (e.hom
    (Sheaf.H.map ((Const X).map (iotaQ ℓ ν)) (2 * n) y)).down
  rw [pullbackH_naturality]
  have hlevel (x : SmallEtaleCohomology X (const X (Lam.{0} ℓ ν)) (2 * n)) :
      e.hom (Sheaf.H.map ((Const X).map (iotaQ ℓ ν)) (2 * n) x) =
        iotaQ ℓ ν (t.1.app ν x) := by
    exact congrArg (fun (f : H.obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ qAb ℓ) ↦ f x)
      (IsColimit.comp_coconePointsIsoOfNatIso_hom hc (CurveTr.isColimitQ ℓ) w ν)
  rw [hlevel, hlevel, WeilConjectures.Etale.properTrace_transfer ℓ hℓ g hproj π hπ n,
    transferH_pullback π _ δ hrank]
  let a : H.obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ Lam.{0} ℓ ν := t.1.app ν
  change (iotaQ ℓ ν (a (δ • y))).down = δ • (iotaQ ℓ ν (a y)).down
  exact congrArg ULift.down
    ((congrArg (iotaQ ℓ ν).hom (map_nsmul a.hom δ y)).trans
      (map_nsmul (iotaQ ℓ ν).hom δ (a y)))

end
