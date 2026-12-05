-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_isIso_of_connected_fibres
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:12:18.232337+00:00
-- url     : https://prove2.me/submissions/4c34a8f4-7158-437c-b369-96635a5db544

import Mathlib
import Theorems.hex_79.hex_71.Thm_WeilConjectures_Etale_chartData_fibre
import Theorems.hex_aa.hex_5d.Thm_WeilConjectures_Etale_chartLineAt_baseChange
import Theorems.hex_67.hex_80.Thm_WeilConjectures_Etale_chartLineAt_isIso_of_isIntegral
import Theorems.hex_1e.hex_2e.Thm_WeilConjectures_Etale_exists_algHom_of_section
import Theorems.hex_fd.hex_10.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint
import Theorems.hex_b6.hex_79.Thm_WeilConjectures_Etale_isIso_iff_closed_fiber_geometric_stalks
import Theorems.hex_18.hex_df.Thm_AlgebraicGeometry_eq_specMap_comp_pointOfClosedPoint_of_apply_closedPoint_eq

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_isIso_of_connected_fibres`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

private theorem v1_isClosed_of_isClosed_asFiber {K : Type} [Field K] {S : Scheme.{0}}
    (π : S ⟶ Spec (.of K)) (z : S) (hz : IsClosed ({π.asFiber z} : Set (π.fiber (π z)))) :
    IsClosed ({z} : Set S) := by
  have hpre : IsClosed (π ⁻¹' {π z}) := by
    have : ({π z} : Set (Spec (.of K))) = Set.univ :=
      Set.eq_univ_of_forall (fun y => Subsingleton.elim y (π z))
    rw [this, Set.preimage_univ]
    exact isClosed_univ
  have h1 := (π.fiberHomeo (π z)).isClosedMap _ hz
  rw [Set.image_singleton] at h1
  have h2 := hpre.isClosedMap_subtype_val _ h1
  rw [Set.image_singleton, Scheme.Hom.fiberHomeo_apply, Scheme.Hom.fiberι_asFiber] at h2
  exact h2

private theorem v1_isIso_of_rationalPoints {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}}
    (π : S ⟶ Spec (.of K)) [LocallyOfFiniteType π] {F G : SmallEtaleAbelianSheaf S} (f : F ⟶ G)
    (h : ∀ x : Spec (.of K) ⟶ S, x ≫ π = 𝟙 _ → IsIso ((smallEtalePullback x).map f)) :
    IsIso f := by
  rw [isIso_iff_closed_fiber_geometric_stalks π]
  intro Ω _ _ s hs
  have hpt : s default = s (IsLocalRing.closedPoint Ω) := congrArg s (Subsingleton.elim _ _)
  have hz : IsClosed ({s (IsLocalRing.closedPoint Ω)} : Set S) := by
    rw [← hpt]
    exact v1_isClosed_of_isClosed_asFiber π _ hs
  have hsp : s ≫ π = Spec.map (CommRingCat.ofHom (Spec.preimage (s ≫ π)).hom) := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have ht := eq_specMap_comp_pointOfClosedPoint_of_apply_closedPoint_eq _ π s hsp _ hz rfl
  set t := Spec.map (CommRingCat.ofHom (Spec.preimage (s ≫ π)).hom)
  set x := pointOfClosedPoint π (s (IsLocalRing.closedPoint Ω)) hz
  have hxπ : x ≫ π = 𝟙 _ := pointOfClosedPoint_comp π _ hz
  have := h x hxπ
  rw [ht, ← NatIso.naturality_2 (sheafFiberPullbackIso x t) f]
  simp only [Functor.comp_map]
  infer_instance

/-- The line chart trace is an isomorphism when the geometric fibres are connected -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (B : Type) [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial B))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    {x : X ⟶ Spec (.of B)} (hx : u ≫ (P1.ιU B ≫ P1.π B) = x) [SmoothOfRelativeDimension 1 x]
    (hfib : ∀ φ : B →ₐ[K] K,
      ConnectedSpace ↥(pullback x (Spec.map (CommRingCat.ofHom φ.toRingHom)) : Scheme.{0}) ∧
        Nonempty ↥(pullback x (Spec.map (CommRingCat.ofHom φ.toRingHom)) : Scheme.{0}))
    (c : Model x) (hc : LocallyProjective K c.p) (ν : ℕ) :
    IsIso ((chartLineAt ℓ hℓ B u a ha hx c hc).app ν) := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine v1_isIso_of_rationalPoints (Spec.map (CommRingCat.ofHom (algebraMap K B))) _ fun xpt hxpt ↦ ?_
  obtain ⟨φ, rfl⟩ := exists_algHom_of_section xpt hxpt
  obtain ⟨g', hJ, hP, Xs, vX, us, -, xs, aus, -, cs, vPu, -, vPc, hXs, hFl, hLfp, hLqf, -, -, -,
    hAf, hAproj, -, -, hcs, hus, -, hJa, hPa, -, -, hJc, hPc⟩ := chartData_fibre φ u u hx hx a a c hc

  have hpb : IsPullback vX xs x (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    have h := hJc.paste_vert hPc
    rwa [cs.fac, c.fac] at h
  obtain ⟨hconn, hne⟩ := hfib φ
  have : SmoothOfRelativeDimension 1 (pullback.snd x (Spec.map (CommRingCat.ofHom φ.toRingHom))) :=
    letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
      smoothOfRelativeDimension_isStableUnderBaseChange 1
    MorphismProperty.pullback_snd _ _ inferInstance
  have : IsIntegral (pullback x (Spec.map (CommRingCat.ofHom φ.toRingHom))) :=
    WeilConjectures.CurveTrace.integral_of_connected_smooth_curve
      (pullback.snd x (Spec.map (CommRingCat.ofHom φ.toRingHom)))
  have : Nonempty Xs := ⟨hpb.isoPullback.inv.base hne.some⟩
  have : IsIntegral Xs := isIntegral_of_isOpenImmersion hpb.isoPullback.hom

  have e := chartLineAt_baseChange ℓ hℓ φ u a ha hx c hc us aus hAproj hus cs hcs hJa hPa hJ hP hJc hPc ν
  have hφs : Function.Surjective φ.toRingHom := fun k ↦ ⟨algebraMap K B k, φ.commutes k⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hφs
  have hL : (ℓ ^ (ν + 1)) • 𝟙 ((CurveTr.Lseq ℓ).obj ν) = 0 := by
    ext y
    change ((ℓ ^ (ν + 1)) • y : ULift.{1} (ZMod (ℓ ^ (ν + 1)))) = 0
    apply ULift.ext
    change (ℓ ^ (ν + 1)) • y.down = 0
    rw [nsmul_eq_mul]
    simp
  have hF : (ℓ ^ (ν + 1)) • 𝟙 ((CurveTr.Dsh ℓ X).obj ν) = 0 := by
    change (ℓ ^ (ν + 1)) • 𝟙 ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).obj ((CurveTr.Lseq ℓ).obj ν)) = 0
    rw [← (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map_id, ← Functor.map_nsmul, hL, Functor.map_zero]
  have hn : 0 < ℓ ^ (ν + 1) := pow_pos (Fact.out : ℓ.Prime).pos _
  have hβ : IsIso ((higherShriekBaseChangeLevels ℓ c.j c.p cs.j cs.p hJc hPc (2 * 1)).app ν) := by
    have h1 : IsIso ((higherShriekBaseChange c.j c.p cs.j cs.p hJc hPc (2 * 1)).app
        ((CurveTr.Dsh ℓ X).obj ν)) := by
      rw [higherShriekBaseChange_app]
      exact isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint K K c.j c.p hc
        (Spec.map (CommRingCat.ofHom φ.toRingHom)) hPc cs.j hJc _ hn hF (2 * 1)
    simp only [higherShriekBaseChangeLevels, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
    infer_instance
  have hTs : IsIso ((chartLineAt ℓ hℓ K us aus hAproj hus cs hcs).app ν) :=
    chartLineAt_isIso_of_isIntegral ℓ hℓ us aus hAproj hus cs hcs ν
  have : IsIso ((smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
      ((chartLineAt ℓ hℓ B u a ha hx c hc).app ν) ≫
      (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom) := by
    rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right _
    (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom

end WeilConjectures.Etale
end

end
