-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_indep_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T21:26:13.453324+00:00
-- url     : https://prove2.me/submissions/81c61c4a-cee8-400b-9b3c-7f1f9ebd0e54

import Mathlib
import Definitions.hex_6b.hex_98.Def_WeilConjectures_Etale_ChartLineAtHeavy
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_d2.hex_b0.Thm_WeilConjectures_Etale_lerayIndependentHigher_zero_qfTraceConst
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_0c.hex_b1.Thm_WeilConjectures_Etale_lerayShriekCorner_changeFirst

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_indep_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The line chart trace does not depend on the finite model of the chart -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    {x : X ⟶ Spec (.of K)} (hu : u ≫ (P1.ιU K ≫ P1.π K) = x)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (a' : Model u) [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (c : Model x) (hc : LocallyProjective K c.p) :
    chartLineAt ℓ hℓ K u a ha hu c hc = chartLineAt ℓ hℓ K u a' ha' hu c hc := by
  let w := Spec.map (CommRingCat.ofHom (algebraMap K K))
  letI : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : IsLocallyNoetherian (Spec (.of (Polynomial K))) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (Polynomial K))))
  have hr : LocallyProjective K (P1.π K) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K K (Iso.refl (Spec (.of K)))
  letI : SmoothOfRelativeDimension 1 (P1.ιU K ≫ P1.π K) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU K ≫ P1.π K))
  have hdim₀ (A : Model u) (y : Spec (.of (Polynomial K))) :
      topologicalKrullDim ↥((A.j ≫ A.p).base ⁻¹' {y}) ≤ 0 := by
    have : LocallyQuasiFinite (A.j ≫ A.p) := A.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
    have hdis := (A.j ≫ A.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((A.j ≫ A.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim (s : Spec (.of K)) : topologicalKrullDim ↥((P1.ιU K ≫ P1.π K).base ⁻¹' {s}) ≤ 1 :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (P1.ιU K ≫ P1.π K) 1 s
  have hfac (A : Model u) : c.j ≫ c.p = ((A.j ≫ A.p) ≫ P1.ιU K) ≫ P1.π K := by
    rw [c.fac, A.fac, Category.assoc, hu]
  have hY : IsUnit (ℓ : Γ(Spec (.of (Polynomial K)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) ≫ w) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := isUnit_natCast w ℓ hℓ
  haveI : ∀ n, ((lerayShriekAb a.j a.p).obj
      ((CurveTr.Dsh ℓ X ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj n)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun n ↦ finiteFirst_isLE_first ℓ a.j a.p n
  haveI : ∀ n, ((lerayShriekAb a'.j a'.p).obj
      ((CurveTr.Dsh ℓ X ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj n)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun n ↦ finiteFirst_isLE_first ℓ a'.j a'.p n
  haveI : LocallyOfFiniteType (a.p ≫ P1.ιU K ≫ P1.π K ≫ w) := inferInstance
  haveI : LocallyOfFiniteType (a'.p ≫ P1.ιU K ≫ P1.π K ≫ w) := inferInstance
  have hf : a.j ≫ a.p = a'.j ≫ a'.p := a.fac.trans a'.fac.symm
  have ka : chartLineAt ℓ hℓ K u a ha hu c hc =
      (lerayNativeLevelsNatIso w c.j c.p (P1.ιU K) (P1.π K) a.j a.p hc hr ha (hfac a) 1 0 ℓ
        hdim (hdim₀ a) hY hS).hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
        ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a))
        (RfShriek.higher (P1.ιU K) (P1.π K) (2 * 1)) ≫ (affineLineTop ℓ hℓ K).hom := rfl
  have ka' : chartLineAt ℓ hℓ K u a' ha' hu c hc =
      (lerayNativeLevelsNatIso w c.j c.p (P1.ιU K) (P1.π K) a'.j a'.p hc hr ha' (hfac a') 1 0 ℓ
        hdim (hdim₀ a') hY hS).hom ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
        ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a'))
        (RfShriek.higher (P1.ιU K) (P1.π K) (2 * 1)) ≫ (affineLineTop ℓ hℓ K).hom := rfl
  rw [ka, ka',
    lerayNativeLevelsNatIso_eq_shriekCorner w c.j c.p (P1.ιU K) (P1.π K) a.j a.p hc hr ha (hfac a) 1 0 ℓ
      hdim (hdim₀ a) hY hS,
    lerayNativeLevelsNatIso_eq_shriekCorner w c.j c.p (P1.ιU K) (P1.π K) a'.j a'.p hc hr ha' (hfac a') 1 0 ℓ
      hdim (hdim₀ a') hY hS,
    lerayShriekCorner_changeFirst w c.j c.p (P1.ιU K) (P1.π K) a.j a.p a'.j a'.p hc hr ha ha' hf
      (hfac a) (hfac a') 1 0 ℓ hdim hS]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Functor.isoWhiskerRight_hom]
  refine congrArg (fun t ↦ _ ≫ _ ≫ t) ?_
  rw [← Functor.whiskerRight_comp_assoc]
  refine congrArg (fun t ↦ Functor.whiskerRight t _ ≫ _) ?_
  exact (lerayIndependentHigher_zero_qfTraceConst ℓ (P1.ιU K ≫ P1.π K ≫ w) u a a' ha ha' hf).symm

end WeilConjectures.Etale
end

end
