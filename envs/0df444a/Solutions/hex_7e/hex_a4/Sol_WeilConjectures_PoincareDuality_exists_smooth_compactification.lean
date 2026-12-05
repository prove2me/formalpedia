-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.exists_smooth_compactification
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:17.92287+00:00
-- url     : https://prove2.me/submissions/4da72bfe-7e4a-4c52-bdd3-dae6bb0fcb3e

import Mathlib
import Definitions.hex_62.hex_2f.Def_WeilConjectures_CurveTrace_PerfectFiniteLcc
import Definitions.hex_a3.hex_ad.Def_WeilConjectures_CurveTrace_LccCurveCompactificationHeavy
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.exists_smooth_compactification`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality

/-- Smooth compactification of a curve -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K]
    {W : Scheme.{0}} (w : W ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 w] [IsSeparated w]
    [LocallyOfFiniteType w] [QuasiCompact w] [IrreducibleSpace W] :
    ∃ (C : Scheme.{0}) (c : C ⟶ Spec (.of K)) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : IsIntegral C) (ι : W ⟶ C) (_ : IsOpenImmersion ι),
      ι ≫ c = w ∧ (Set.range ι.base)ᶜ.Finite := by
  have : ConnectedSpace W :=
    connectedSpace_iff_univ.2 (IrreducibleSpace.isIrreducible_univ W).isConnected
  have : IsIntegral W := CurveTrace.integral_of_connected_smooth_curve w
  obtain ⟨C, d, j, hC, hd, hs, hj, hfac, -⟩ :=
    CurveTrace.CurveExtension.exists_finite_boundary_compactification w
  refine ⟨C, d, hd, hs, hC, j, hj, hfac, ?_⟩
  have : QuasiCompact d := inferInstance
  exact AlgebraicCurve.finite_compl_of_isOpen d j.opensRange
    ⟨j.base (Classical.arbitrary W), Set.mem_range_self _⟩

end WeilConjectures.PoincareDuality
end

end
