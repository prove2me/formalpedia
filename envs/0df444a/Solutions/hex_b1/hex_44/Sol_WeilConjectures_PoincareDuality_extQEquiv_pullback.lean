-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.extQEquiv_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:15:18.204488+00:00
-- url     : https://prove2.me/submissions/bce1407a-ca75-4dcc-b09e-7774907fc870

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_df.hex_14.Def_WeilConjectures_Etale_ExtTorsDuality
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_51.Def_WeilConjectures_Etale_TorsionInjectiveAcyclic
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_68.hex_11.Def_WeilConjectures_PoincareDuality_CurveTraceExtDualAux
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.extQEquiv_pullback`

Milne, Lectures on Étale Cohomology, 14.20; SGA 4, Exp. XVIII, 3.2.6. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ExtQ

open WeilConjectures.Etale WeilConjectures.Etale.ExtTors
open WeilConjectures.TraceFormula.Assembly (iotaLam mulEll mulEll_intCast)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (X : Scheme.{0})

lemma jIso_hom_ι (ν : ℕ) :
    (jIso ℓ X ν).hom ≫ kernel.ι ((ℓ ^ (ν + 1)) • 𝟙 (qSh ℓ X)) = (F X).map (iotaQ ℓ ν) := by
  have := SQ_mono ℓ ν
  rw [jIso, Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

end WeilConjectures.PoincareDuality.ExtQ

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Assembly (iotaLam)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Pullback

variable {X Y : Scheme.{0}} (g : Y ⟶ X)

end Pullback

section ExtQEquiv

open WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ

variable (X : Scheme.{0})

/-- **Compatibility with `g^*`** (Tôhoku 2.2.1, uniqueness of morphisms of effaceable δ-functors; SGA 4 V):
`ExtTors.stage_map` for the exact functor `g^*` (`g^*Λ_X ≅ Λ_X`, `g^*ℤ_X ≅ ℤ_X` by `constIso`, natural), then
`g^*(Q[n]) ≅ (g^*Q)[n]` (`tIso`) and the naturality of `constIso` for `Λ → Q`. -/
theorem _root_.solution (g : X ⟶ X) (ν s : ℕ) (y : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s) :
    extQEquiv ℓ X ν s (pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y) =
      pullbackFin ℓ g ν s (extQEquiv ℓ X ν s y) := by
  have hnatπ := (smallEtalePullbackConstantIso g).hom.naturality (piAb ℓ ν)
  have hnatQ := (smallEtalePullbackConstantIso g).hom.naturality (iotaQ ℓ ν)
  simp only [Functor.comp_map] at hnatπ hnatQ
  have hc : piSh ℓ X ν ≫ (constIso g (Lam.{0} ℓ ν)).inv =
      (constIso g ZAb).inv ≫ (smallEtalePullback g).map (piSh ℓ X ν) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hnatπ.symm
  have hQ := epi_q ℓ X ν
  have hFQ := epi_F (smallEtalePullback g) (ℓ ^ (ν + 1)) hQ
  have h1 : pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y =
      (tT (smallEtalePullback g) (constIso g (Lam.{0} ℓ ν)) (qSh ℓ X) y).comp
        (Ext.mk₀ (constIso g (qAb ℓ)).hom) (add_zero s) := by
    simp only [tT, Ext.comp_assoc_of_third_deg_zero]
    rfl
  have h2 : (smallEtalePullback g).map (jIso ℓ X ν).hom ≫
      (tIso (smallEtalePullback g) (ℓ ^ (ν + 1)) (qSh ℓ X)).hom ≫
        torsMap _ (constIso g (qAb ℓ)).hom =
      (constIso g (Lam.{0} ℓ ν)).hom ≫ (jIso ℓ X ν).hom := by
    rw [← cancel_mono (kernel.ι ((ℓ ^ (ν + 1)) • 𝟙 (qSh ℓ X)))]
    simp only [Category.assoc, torsMap_ι]
    rw [tIso_hom_ι_assoc, ← Functor.map_comp_assoc, jIso_hom_ι]
    exact hnatQ
  have key : (tIso (smallEtalePullback g) (ℓ ^ (ν + 1)) (qSh ℓ X)).hom ≫
      torsMap _ (constIso g (qAb ℓ)).hom ≫ (jIso ℓ X ν).inv =
      (smallEtalePullback g).map (jIso ℓ X ν).inv ≫ (constIso g (Lam.{0} ℓ ν)).hom := by
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]
    exact (Iso.eq_inv_comp ((smallEtalePullback g).mapIso (jIso ℓ X ν))).2 h2
  show ((stg ℓ X ν s).e (qSh ℓ X) hQ (pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y)).comp
      (Ext.mk₀ (jIso ℓ X ν).inv) (add_zero s) =
    pullbackExt g ZAb (Lam.{0} ℓ ν) s
      (((stg ℓ X ν s).e (qSh ℓ X) hQ y).comp (Ext.mk₀ (jIso ℓ X ν).inv) (add_zero s))
  rw [h1, (stg ℓ X ν s).nat _ _ hFQ hQ (constIso g (qAb ℓ)).hom,
    stage_map (piSh ℓ X ν) (piSh_zero ℓ X ν) (piSh_shortExact ℓ X ν) (inj_epi ℓ X ν)
      (smallEtalePullback g) (constIso g (Lam.{0} ℓ ν)) (constIso g ZAb) hc s (qSh ℓ X) hQ y]
  simp only [tU, pullbackExt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc]
  rw [key]

end ExtQEquiv

end WeilConjectures.PoincareDuality
