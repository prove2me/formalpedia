-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNorm_fibrePoints
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:35.630631+00:00
-- url     : https://prove2.me/submissions/38e375a6-0e97-44d4-b161-fde5f9a83858

import Mathlib
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Theorems.hex_77.hex_f4.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_eq_finrank_of_spec
import Theorems.hex_74.hex_28.Thm_WeilConjectures_Etale_TraceFlat_geometricFibrePoints_apply_default
import Theorems.hex_02.hex_0e.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_geometricWeights

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNorm_fibrePoints`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The norm of a finite algebra over an algebraically closed field -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
    {B : CommRingCat.{0}} (ψ : CommRingCat.of K ⟶ B) (hfin : ψ.hom.Finite)
    (e : pullback s f ≅ Spec B) (he : e.hom ≫ Spec.map ψ = pullback.fst s f)
    (x : B) :
    let : Algebra K B := ψ.hom.toAlgebra
    let : Module.Finite K B := hfin
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    Algebra.norm K x =
      ∏ t : FibPt f s, geometricFibrePoints f s ψ e he t x ^ fibreWeight f s t := by
  let : Algebra K B := ψ.hom.toAlgebra
  let : Module.Finite K B := hfin
  let : Finite (FibPt f s) := fibPt_finite
  let : Fintype (FibPt f s) := Fintype.ofFinite _
  let : IsArtinianRing B := IsArtinianRing.of_finite K B
  let : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let : Fintype (B →ₐ[K] K) := Fintype.ofEquiv (PrimeSpectrum B) (pointPrimeEquiv K B).symm
  let β := geometricFibrePoints f s ψ e he
  refine (chartNorm_geometricWeights x).trans (Fintype.prod_equiv β _ _ ?_).symm
  intro t
  change β t x ^ fibreWeight f s t = β t x ^ pointWeight (β t)
  apply congrArg (β t x ^ ·)
  have hpoint := geometricFibrePoints_apply_default f s ψ hfin e he t
  exact (fibreWeight_eq_finrank_of_spec f s t ψ hfin e he).symm.trans
    (congrArg (fun p : PrimeSpectrum B ↦ Module.finrank K (Localization.AtPrime p.asIdeal))
      hpoint.symm)

end WeilConjectures.PoincareDuality.TraceFK
end

end
