-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_indep_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:28:09.788335+00:00
-- url     : https://prove2.me/submissions/55e0fe6d-2391-455e-abc1-91f7c263df0d

import Mathlib
import Theorems.hex_4f.hex_42.Thm_WeilConjectures_Etale_pushforwardIso_unit_const
import Theorems.hex_c3.hex_8c.Thm_WeilConjectures_Etale_relativeChartAt_indep_of_field
import Theorems.hex_0c.hex_e4.Thm_WeilConjectures_Etale_relativeChartAt_indep_zero_field
import Theorems.hex_8c.hex_f2.Thm_WeilConjectures_Etale_relativeChartAt_zero_unit

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_indep_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso) in

private theorem z_unit_mono (ℓ : ℕ) [Fact ℓ.Prime] {S X : Scheme.{0}} (π : X ⟶ S) [IsIso π] (ν : ℕ) :
    Mono ((smallEtalePullbackPushforwardAdjunction π).unit.app ((CurveTr.Dsh ℓ S).obj ν) ≫
      (smallEtalePushforward π).map (constIso π ((CurveTr.Lseq ℓ).obj ν)).hom) := by
  have hui := pushforwardIso_unit_const (asIso π).symm ((CurveTr.Lseq ℓ).obj ν)
  have h0 : Mono ((smallEtalePullbackPushforwardAdjunction (asIso π).symm.inv).unit.app
      (const S ((CurveTr.Lseq ℓ).obj ν))) := (IsSplitMono.mk' ⟨_, hui⟩).mono
  have h1 : Mono ((smallEtalePullbackPushforwardAdjunction π).unit.app ((CurveTr.Dsh ℓ S).obj ν)) := h0
  exact mono_comp _ _

set_option backward.isDefEq.respectTransparency.types false in

private theorem z_local (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {W : Scheme.{0}} [TopologicalSpace.NoetherianSpace W]
    (uW vW : W ⟶ Spec (.of (MvPolynomial (Fin 0) K)))
    [Flat uW] [LocallyOfFinitePresentation uW] [LocallyQuasiFinite uW]
    [Flat vW] [LocallyOfFinitePresentation vW] [LocallyQuasiFinite vW]
    {fW : W ⟶ Spec (.of K)} [IsIso fW]
    (huW : uW ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = fW) (hvW : vW ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = fW)
    (aW : Model uW) [IsFinite aW.p] (haW : LocallyProjective K aW.p)
    (avW : Model vW) [IsFinite avW.p] (havW : LocallyProjective K avW.p)
    (D D' : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))) (hD : LocallyProjective K D.p) (hD' : LocallyProjective K D'.p)
    (cW : Model fW) (hcW : LocallyProjective K cW.p) :
    relativeChartAt ℓ hℓ K 0 uW aW haW D hD huW cW hcW = relativeChartAt ℓ hℓ K 0 vW avW havW D' hD' hvW cW hcW := by
  haveI : IsIso (cW.j ≫ cW.p) := by rw [cW.fac]; infer_instance
  haveI : IsClosedImmersion (cW.j ≫ cW.p) := inferInstance
  haveI : IsClosedImmersion cW.j := IsClosedImmersion.of_comp cW.j cW.p
  have h1 := fun ν : ℕ => relativeChartAt_zero_unit ℓ hℓ uW aW haW D hD huW cW hcW ν
  have h2 := fun ν : ℕ => relativeChartAt_zero_unit ℓ hℓ vW avW havW D' hD' hvW cW hcW ν
  refine NatTrans.ext (funext fun ν => ?_)
  haveI := z_unit_mono ℓ (cW.j ≫ cW.p) ν
  exact (cancel_mono _).1 ((h1 ν).trans (h2 ν).symm)

set_option backward.isDefEq.respectTransparency.types false in

/-- Independence of the chart trace in relative dimension zero -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin 0) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {f : X ⟶ Spec (.of A)} [SmoothOfRelativeDimension 0 f]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))) = f)
    (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))) = f)
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A)))))
    (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ A 0 u au hau C hC hu c hc = relativeChartAt ℓ hℓ A 0 v av hav C' hC' hv c hc := by
  refine relativeChartAt_indep_of_field ℓ hℓ A 0 ?_ u v hu hv au hau av hav C C' hC hC' c hc
  intro Xs _ us vs _ _ _ _ _ _ fs _ hus hvs aus _ haus avs _ havs Cs C's hCs hC's cs hcs
  exact relativeChartAt_indep_zero_field ℓ hℓ (z_local ℓ hℓ) us vs hus hvs aus haus avs havs Cs C's hCs hC's cs hcs

end WeilConjectures.Etale
end

end
