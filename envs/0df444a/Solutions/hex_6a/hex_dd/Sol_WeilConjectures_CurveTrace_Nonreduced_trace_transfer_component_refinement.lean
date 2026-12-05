-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.trace_transfer_component_refinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T12:00:54.641625+00:00
-- url     : https://prove2.me/submissions/f7dd8ffc-cc5d-4d02-9860-ee1b3a0ee48a

import Mathlib
import Theorems.hex_66.hex_3d.Thm_WeilConjectures_PoincareDuality_TraceFK_chartCurveTrace_finiteRefinement
import Theorems.hex_39.hex_9f.Thm_WeilConjectures_CurveTrace_Nonreduced_compactTransfer_eq_mul_reduced
import Theorems.hex_08.hex_19.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_pullback_comp
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
import Theorems.hex_c9.hex_ea.Thm_WeilConjectures_CurveTrace_Nonreduced_pullback_forgetSupport_transferCoeff
import Theorems.hex_db.hex_e9.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_reduction_forget_support
import Theorems.hex_21.hex_79.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionRestriction_transferCoeff
import Theorems.hex_80.hex_6b.Thm_WeilConjectures_CurveTrace_Nonreduced_refinementLeray_reading
import Theorems.hex_67.hex_eb.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_eq_kummerDegree_of_smooth
import Theorems.hex_34.hex_d6.Thm_WeilConjectures_CurveTrace_Nonreduced_tU_natural

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.trace_transfer_component_refinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

namespace WeilConjectures.CurveTrace.Nonreduced

local notation "PB" => smallEtalePullback

private theorem tU_phi {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : Y ⟶ X) (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k))
    (h : f ≫ c = d) (n : ℕ) [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    (PB f).map (phi c n hζ) ≫ muRestriction f n = (constIso f (ZN n)).hom ≫ phi d n hζ := by
  have hid : CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) := rfl
  have hh : f ≫ c = d ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [hid, Spec.map_id, Category.comp_id, h]
  have hφ := flat_naturality f (phi c n hζ) (phi d n hζ)
    (betaConst f (ZN n)) (betaMu f n) (phi_betaMu f c d (RingHom.id k) hh n hζ hζ)
  rw [show flat f (betaConst f (ZN n)) = (constIso f (ZN n)).hom from
    ((adjG f).homEquiv _ _).symm_apply_apply _] at hφ
  exact hφ

set_option maxHeartbeats 400000 in

private theorem tU_target {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k))
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p] (h : j ≫ p = u ≫ jY)
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ n) [IsIso (muRestriction jY n)]
    [IsIso (muRestriction (j ≫ p) n)]
    (z : (compactH j 2).obj ((smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    forgetSupport jY n (compactTransfer j p ((shriek jY).obj (mu Y n)) z) =
      Sheaf.H.map (phi pY n hζ) 2 (compactTransfer j p (const P (ZN n))
        ((compactH j 2).map (transferCoeff u jY j p h n ≫ inv (phi (j ≫ p ≫ pY) n hζ) ≫
          (constIso (j ≫ p) (ZN n)).inv) z)) := by
  let fs := (shriek jY).map ((asIso (muRestriction jY n)).inv ≫
    ((restrIsoPullback jY).app (mu P n)).inv) ≫ (shriekAdj jY).counit.app (mu P n)
  have hz : z = (compactH j 2).map (𝟙 _) z := by rw [CategoryTheory.Functor.map_id]; rfl
  change Sheaf.H.map fs 2 (compactTransfer j p ((shriek jY).obj (mu Y n)) z) = _
  rw [hz, WeilConjectures.CurveTrace.Nonreduced.tU_natural j p fs (𝟙 _) z, WeilConjectures.CurveTrace.Nonreduced.tU_natural j p (phi pY n hζ), Category.id_comp]
  congr 2
  have hco := pullback_forgetSupport_transferCoeff u jY j p h pY n hn
  have hφ := tU_phi (j ≫ p) pY (j ≫ p ≫ pY) (Category.assoc _ _ _) n hζ
  have hP : (constIso (j ≫ p) (ZN n)).inv ≫ (PB (j ≫ p)).map (phi pY n hζ) =
      phi (j ≫ p ≫ pY) n hζ ≫ inv (muRestriction (j ≫ p) n) := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hφ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, hP, IsIso.inv_hom_id_assoc, ← hco, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-- Transfer read on a component open through a smooth refinement -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {U Y Q P Ub : Scheme.{0}}
    (u : U ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY) [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (jU : U ⟶ Q) [IsOpenImmersion jU] (p : Q ⟶ P) [IsFinite p] (h : jU ≫ p = u ≫ jY)
    [Flat (jU ≫ p)] [LocallyOfFinitePresentation (jU ≫ p)] [IrreducibleSpace U]
    (d : ℕ) (hd : ∀ i, genericMultiplicity U i = d)
    [SmoothOfRelativeDimension 1 (reducedOpenMap jU ≫ reductionInclusion Q ≫ p ≫ pY)]
    [Flat (reducedOpenMap jU ≫ reductionInclusion Q ≫ p)]
    [LocallyOfFinitePresentation (reducedOpenMap jU ≫ reductionInclusion Q ≫ p)]
    [IrreducibleSpace (reducedOpen jU)]
    (jUb : reducedOpen jU ⟶ Ub) [IsOpenImmersion jUb] {r : Ub ⟶ reduction Q} [IsFinite r]
    (hr : IsPullback (𝟙 _) jUb (reducedOpenMap jU) r)
    [Flat (r ≫ reductionInclusion Q ≫ p)] [LocallyOfFinitePresentation (r ≫ reductionInclusion Q ≫ p)]
    [IsDominant (r ≫ reductionInclusion Q ≫ p)]
    (c : Ub ⟶ Spec (.of k)) (hc : (r ≫ reductionInclusion Q ≫ p) ≫ pY = c) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [IsIntegral Ub]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) [IsIso (muRestriction jU n)] (DY : Construction jY pY n hn)
    (z : (compactH jU 2).obj ((smallEtalePullback (jU ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    trace DY (compactTransfer jU p ((shriek jY).obj (mu Y n)) z) =
      d • WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod c n hn
        (pullbackCoeff (r ≫ reductionInclusion Q) (betaMu (r ≫ reductionInclusion Q) n) 2
          (forgetSupport jU n ((compactH jU 2).map (transferCoeff u jY jU p h n) z))) := by
  have : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n

  have : IsReduced P := AlgebraicGeometry.isReduced_of_smooth_of_field pY
  have : IrreducibleSpace P := by
    rw [irreducibleSpace_def]
    have h1 := (IrreducibleSpace.isIrreducible_univ Y).image jY jY.continuous.continuousOn
    rw [Set.image_univ] at h1
    simpa [hYdense.closure_range] using h1.closure
  have : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian pY

  have : IsIso (muRestriction jY n) := muRestriction_isIso jY pY n hn
  have : IsIso (muRestriction (reducedOpenMap jU) n) :=
    muRestriction_isIso (reducedOpenMap jU) (reductionInclusion Q ≫ p ≫ pY) n hn
  have : IsIso (muRestriction (reducedOpenMap jU ≫ reductionInclusion Q ≫ p) n) :=
    muRestriction_isIso (reducedOpenMap jU ≫ reductionInclusion Q ≫ p) pY n hn
  let F := (shriek jY).obj (mu Y n)
  have hR : reducedOpenMap jU ≫ reductionInclusion Q ≫ p = (reducedSourceMap jU ≫ u) ≫ jY := by
    rw [← Category.assoc, ← pullback.condition]
    simp only [Category.assoc, h]

  rw [compactTransfer_eq_mul_reduced u jY pY jU p h d hd n hn z]
  refine (map_nsmul (trace DY) d _).trans ?_
  congr 1
  let zR := (compactH (reducedOpenMap jU) 2).map (reducedModelCoeff jU p F) (reductionRestrictionCoeff jU _ z)
  let κR := transferCoeff (reducedSourceMap jU ≫ u) jY (reducedOpenMap jU) (reductionInclusion Q ≫ p) hR n
  let z' := (compactH (reducedOpenMap jU) 2).map κR zR

  have hRHS : pullbackCoeff (r ≫ reductionInclusion Q) (betaMu (r ≫ reductionInclusion Q) n) 2
      (forgetSupport jU n ((compactH jU 2).map (transferCoeff u jY jU p h n) z)) =
      pullbackCoeff r (betaMu r n) 2 (forgetSupport (reducedOpenMap jU) n z') := by
    have h1 := q2_reduction_forget_support jU (p ≫ pY) n hn ((compactH jU 2).map (transferCoeff u jY jU p h n) z)
    have h2 := reductionRestriction_transferCoeff u jY jU p h hR pY n hn z
    rw [kummer_pullback_comp (reductionInclusion Q) r (p ≫ pY) n hn 2, h1, h2]
  rw [hRHS]

  let z₀ := Sheaf.H.map ((shriek (reducedOpenMap jU)).map
    (inv (phi (reducedOpenMap jU ≫ (reductionInclusion Q ≫ p) ≫ pY) n hζ))) 2 z'
  have hz₀ : (compactH (reducedOpenMap jU) 2).map (κR ≫
      inv (phi (reducedOpenMap jU ≫ (reductionInclusion Q ≫ p) ≫ pY) n hζ) ≫
      (constIso (reducedOpenMap jU ≫ reductionInclusion Q ≫ p) (ZN n)).inv) zR =
      Sheaf.H.map ((shriek (reducedOpenMap jU)).map
        (constIso (reducedOpenMap jU ≫ reductionInclusion Q ≫ p) (ZN n)).inv) 2 z₀ := by
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  have hc' : r ≫ (reductionInclusion Q ≫ p) ≫ pY = c := by
    rw [← hc]
    simp only [Category.assoc]
  rw [trace_eq_kummerDegree_of_smooth jY pY hYdense n hn DY,
    tU_target (reducedSourceMap jU ≫ u) jY pY (reducedOpenMap jU) (reductionInclusion Q ≫ p) hR n hn hζ zR, hz₀,
    ← refinementLeray_reading jUb (reducedOpenMap jU) hr (reductionInclusion Q ≫ p)
      ((reductionInclusion Q ≫ p) ≫ pY) c hc' n hζ z']
  exact WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_finiteRefinement jUb (reducedOpenMap jU) hr
    (reductionInclusion Q ≫ p) c pY hc n hn hζ z₀

end WeilConjectures.CurveTrace.Nonreduced
end

end
