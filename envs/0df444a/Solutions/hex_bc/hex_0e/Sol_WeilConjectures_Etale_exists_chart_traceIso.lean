-- Prove2me | solution 1 for WeilConjectures.Etale.exists_chart_traceIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:57:17.548995+00:00
-- url     : https://prove2.me/submissions/d05dbc16-0b72-4c7c-ad02-33c91040a0ce

import Mathlib
import Theorems.hex_51.hex_1c.Thm_WeilConjectures_Etale_chartTraceIsoConclusion_succ
import Theorems.hex_09.hex_95.Thm_WeilConjectures_Etale_exists_curve_chart_traceIso_alg
import Theorems.hex_7d.hex_b4.Thm_WeilConjectures_Etale_polynomialLine_succIso_over
import Theorems.hex_ce.hex_eb.Thm_WeilConjectures_Etale_relativeChartAt_one_isIso_of_chartLineAt

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_chart_traceIso`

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

private lemma v6_lqf {U' Y : Scheme.{0}} (u : U' ⟶ Y) [Etale u] : LocallyQuasiFinite u := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U₁ V₁ e₁
  have := u.etale_appLE U₁.2 V₁.2 e₁
  algebraize [(u.appLE U₁ V₁ e₁).hom]
  exact (inferInstance : Algebra.QuasiFinite Γ(Y, U₁) Γ(U', V₁))

set_option backward.isDefEq.respectTransparency.types false in

private theorem v6_base {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}} (π : S ⟶ Spec (.of K))
    [LocallyOfFiniteType π] (f : X ⟶ S) [SmoothOfRelativeDimension 1 f] (x : X)
    (hx : IsClosed ({x} : Set X)) : ChartTraceIsoConclusion π 1 f x := by
  obtain ⟨B, iB, aB, ftB, U, affU, noU, toX, etX, toS, etS, xB, sm1, w, wet, wlqf, hw, y, hy, hcom, hπ, -, hlin⟩ :=
    exists_curve_chart_traceIso_alg π f x hx
  let vY : Spec (.of (Polynomial B)) ⟶ Spec (.of (Polynomial (MvPolynomial (Fin 0) B))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv B (Fin 0)).toRingHom))
  haveI : IsIso vY := by
    have : IsIso (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv B (Fin 0)).toRingHom)) :=
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv B (Fin 0))).toCommRingCatIso.isIso_hom
    infer_instance
  obtain ⟨u, hudef⟩ : ∃ u : U ⟶ Spec (.of (MvPolynomial (Fin 1) B)),
      u = w ≫ vY ≫ (relativePolynomialSuccIso B 0).hom := ⟨_, rfl⟩
  have uet : Etale u := by rw [hudef]; infer_instance
  have ulqf : LocallyQuasiFinite u := v6_lqf u
  have hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 1) B))) = xB := by
    rw [hudef, ← hw, Category.assoc, ← polynomialLine_succIso_over B, Category.assoc]
  refine ⟨B, iB, aB, ftB, U, affU, noU, toX, etX, toS, etS, xB, u, uet, ulqf, hu, y, hy, hcom, hπ, ?_⟩
  intro ℓ _ hℓ a _ ha C hC c hc ν
  exact relativeChartAt_one_isIso_of_chartLineAt ℓ hℓ B w hw ν
    (fun aw _ haw c hc => hlin ℓ hℓ aw haw c hc ν) u hudef a ha C hC hu c hc

/-- Trace clause of Theorem 2.14: locally, chart traces of smooth morphisms are isomorphisms -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}} (π : S ⟶ Spec (.of K))
    [LocallyOfFiniteType π] (d : ℕ) (hd : 1 ≤ d) (f : X ⟶ S) [SmoothOfRelativeDimension d f]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (U : Scheme.{0}) (_ : IsAffine U) (_ : TopologicalSpace.NoetherianSpace U)
      (toX : U ⟶ X) (_ : Etale toX) (toS : Spec (.of B) ⟶ S) (_ : Etale toS) (xB : U ⟶ Spec (.of B))
      (u : U ⟶ Spec (.of (MvPolynomial (Fin d) B))) (_ : Etale u) (_ : LocallyQuasiFinite u)
      (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B))) = xB) (y : U),
      toX y = x ∧ toX ≫ f = xB ≫ toS ∧ toS ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
        (C : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B)))))
        (hC : LocallyProjective K C.p) (c : Model xB) (hc : LocallyProjective K c.p) (ν : ℕ),
        IsIso ((relativeChartAt ℓ hℓ B d u a ha C hC hu c hc).app ν) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  suffices H : ∀ k : ℕ, ∀ {X S : Scheme.{0}} (π : S ⟶ Spec (.of K)) [LocallyOfFiniteType π] (f : X ⟶ S)
      [SmoothOfRelativeDimension (k + 1) f] (x : X), IsClosed ({x} : Set X) →
        ChartTraceIsoConclusion π (k + 1) f x from H k π f x hx
  intro k
  induction k with
  | zero => intro X S π _ f _ x hx; exact v6_base π f x hx
  | succ n ih =>
    intro X S π _ f _ x hx
    exact chartTraceIsoConclusion_succ n (fun π _ f _ x hx => ih π f x hx) π f x hx

end WeilConjectures.Etale
end

end
