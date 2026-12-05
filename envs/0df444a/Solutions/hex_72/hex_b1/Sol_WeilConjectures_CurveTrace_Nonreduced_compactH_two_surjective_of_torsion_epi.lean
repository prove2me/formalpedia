-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.compactH_two_surjective_of_torsion_epi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:50:55.282146+00:00
-- url     : https://prove2.me/submissions/d65db601-b205-4b42-9797-7d66399e8d0e

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Theorems.hex_37.hex_6c.Thm_WeilConjectures_CurveTrace_Nonreduced_compactH_curve_vanishing_of_nsmul_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.compactH_two_surjective_of_torsion_epi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hDim : topologicalKrullDim U ≤ 1) (n : ℕ) (hn : (n : K) ≠ 0)

namespace WeilConjectures.CurveTrace.Nonreduced

include p hDim hn in

/-- $H^2_c$ of an epimorphism of $n$-torsion sheaves on a curve is surjective -/
theorem _root_.solution
    {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G) [Epi u]
    (hNF : n • 𝟙 F = 0) :
    Function.Surjective ((compactH j 2).map u) := by
  have hk : n • 𝟙 (kernel u) = 0 := by
    apply (cancel_mono (kernel.ι u)).1
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp,
      ← Category.comp_id (kernel.ι u), ← Preadditive.comp_nsmul, hNF, comp_zero]
  have hv := compactH_curve_vanishing_of_nsmul_zero j p 1 le_rfl hDim n hn
    (kernel u) hk 3 (by decide)
  have hs : (ShortComplex.mk (kernel.ι u) u (kernel.condition u)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel u) }
  have := RfShriek.preservesFiniteLimits_shriek j
  have hs' := hs.map_of_exact (shriek j)
  intro z
  change ∃ x, Sheaf.H.map ((shriek j).map u) 2 x = z
  exact Ext.covariant_sequence_exact₃ _ hs' z rfl (@Subsingleton.elim _ hv _ _)

end WeilConjectures.CurveTrace.Nonreduced
end

end
