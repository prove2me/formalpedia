-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_fibre_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:49:48.528778+00:00
-- url     : https://prove2.me/submissions/e9e3da65-cd41-42d8-b905-c897b2380eaa

import Mathlib
import Theorems.hex_83.hex_b0.Thm_WeilConjectures_Etale_chartLineAt_indep_model
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec
import Theorems.hex_0a.hex_18.Thm_WeilConjectures_Etale_chartLineAt_fibre_transfer_literal

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_fibre_transfer`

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
open WeilConjectures.CurveTrace.Nonreduced

namespace WeilConjectures.Etale

local notation "𝔸¹[" K "]" => Spec (CommRingCat.of (@Polynomial K (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K)))))

set_option backward.isDefEq.respectTransparency.types false in

private theorem rr_main (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {x : X ⟶ Spec (.of K)}
    {P M : Scheme.{0}} (j : X ⟶ P) (hj : IsOpenImmersion j) (q : P ⟶ Spec (.of K)) (hq : IsProper q)
    (fac : j ≫ q = x) (pΓ : P ⟶ P1 K) [IsFinite pΓ]
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ 𝔸¹[K]) [IsFinite r]
    (hA : IsPullback t r pΓ (P1.ιU K)) (hit : i ≫ t = j) (hqp : pΓ ≫ P1.π K = q)
    (hc : LocallyProjective K ({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).p)
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    (hu : (i ≫ r) ≫ (P1.ιU K ≫ P1.π K) = x)
    (hΓ : ({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ = (i ≫ r : X ⟶ Spec (.of (Polynomial K))) ≫ P1.ιU K)
    [Flat (({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ)] [LocallyOfFinitePresentation (({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).j ≫ pΓ)]
    (hr : LocallyProjective K r) (ν : ℕ) (z : (compactH ({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).j 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((chartLineAt ℓ hℓ K (i ≫ r : X ⟶ Spec (.of (Polynomial K))) (openFiniteModel (Y := Spec (.of (Polynomial K))) i r) hr hu ({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x) hc).app ν)
        (higherFibreClass ({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).p (𝟙 (Spec (.of K))) 2 _ z) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _
          (compactTransfer ({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).j pΓ
            ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial K)))).obj ν))
            ((compactH ({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).j 2).map
              (chartCoeff (A := Spec (.of (Polynomial K))) (i ≫ r) (P1.ιU K) ({ P := P, j := j, p := q, open_j := hj, proper_p := hq, fac := fac } : Model x).j pΓ hΓ
                ((CurveTr.Lseq ℓ).obj ν)) z))) := by
  subst hit hqp
  exact WeilConjectures.Etale.chartLineAt_fibre_transfer_literal ℓ hℓ pΓ i t r hA fac hj hq hc hu hΓ hr ν z

set_option backward.isDefEq.respectTransparency.types false in

/-- On the fibre over $\operatorname{Spec}K$, the line chart trace is the transfer followed by the trace of the line -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    {x : X ⟶ Spec (.of K)} (hu : u ≫ (P1.ιU K ≫ P1.π K) = x)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (c : Model x) (hc : LocallyProjective K c.p)
    (pΓ : c.P ⟶ P1 K) [IsFinite pΓ] (hΓ : c.j ≫ pΓ = u ≫ P1.ιU K) (hΓp : pΓ ≫ P1.π K = c.p)
    [Flat (c.j ≫ pΓ)] [LocallyOfFinitePresentation (c.j ≫ pΓ)]
    (ν : ℕ) (z : (compactH c.j 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((chartLineAt ℓ hℓ K u a ha hu c hc).app ν)
        (higherFibreClass c.p (𝟙 (Spec (.of K))) 2 _ z) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _
          (compactTransfer c.j pΓ
            ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (Spec (.of (Polynomial K)))).obj ν))
            ((compactH c.j 2).map (chartCoeff u (P1.ιU K) c.j pΓ hΓ ((CurveTr.Lseq ℓ).obj ν)) z))) := by

  obtain ⟨M, t, r, i, hA, hit, hir, _, _, _⟩ : ∃ (M : Scheme.{0}) (t : M ⟶ c.P)
      (r : M ⟶ Spec (.of (Polynomial K))) (i : X ⟶ M), IsPullback t r pΓ (P1.ιU K) ∧ i ≫ t = c.j ∧
        i ≫ r = u ∧ IsOpenImmersion t ∧ IsFinite r ∧ IsOpenImmersion i := by
    have : IsOpenImmersion (pullback.lift c.j u hΓ ≫ pullback.fst pΓ (P1.ιU K)) := by
      rw [pullback.lift_fst]; infer_instance
    exact ⟨pullback pΓ (P1.ιU K), pullback.fst _ _, pullback.snd _ _, pullback.lift c.j u hΓ,
      IsPullback.of_hasPullback _ _, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, inferInstance,
      inferInstance, IsOpenImmersion.of_comp _ (pullback.fst pΓ (P1.ιU K))⟩
  subst hir
  have hr : LocallyProjective K r := locallyProjective_of_finite_spec K (Polynomial K) r
  rw [chartLineAt_indep_model ℓ hℓ (i ≫ r) hu a ha (openFiniteModel i r) hr c hc]
  obtain ⟨P, j, q, fac⟩ := c
  exact rr_main ℓ hℓ j _ q _ fac pΓ i t r hA hit hΓp hc hu hΓ hr ν z

end WeilConjectures.Etale
end

end
