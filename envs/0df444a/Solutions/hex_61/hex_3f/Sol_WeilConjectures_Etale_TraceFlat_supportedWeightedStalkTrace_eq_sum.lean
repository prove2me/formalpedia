-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.supportedWeightedStalkTrace_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:00.019475+00:00
-- url     : https://prove2.me/submissions/286844a3-87d8-4956-95c8-128b7e675fc4

import Mathlib
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.supportedWeightedStalkTrace_eq_sum`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Stalk

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  {K : Type} [Field K] [IsSepClosed K]

end Stalk

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)

variable {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)


variable [IsFinite p]

/-- The supported weighted stalk trace as a weighted sum of components -/
theorem _root_.solution :
    supportedWeightedStalkTrace j p s F =
      ∑ᶠ t : FibPt p s, fibreWeight p s t • supportedStalkComponent j p s F t := by
  classical
  let : Finite (FibPt p s) := fibPt_finite
  let : Fintype (FibPt p s) := Fintype.ofFinite _
  rw [supportedWeightedStalkTrace, weightedStalkTrace, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Preadditive.comp_nsmul]
  refine congrArg (fun a ↦ fibreWeight p s t • a) ?_
  change _ ≫ (_ ≫ _) = _ ≫ (_ ≫ _)
  rw [← Category.assoc, CurveTrace.finiteStalkMap_naturality, Category.assoc]

end WeilConjectures.Etale.TraceFlat
end

end
