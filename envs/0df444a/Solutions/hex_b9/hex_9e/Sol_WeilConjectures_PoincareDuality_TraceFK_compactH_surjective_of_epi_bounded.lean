-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.compactH_surjective_of_epi_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:05:05.369893+00:00
-- url     : https://prove2.me/submissions/31897400-3dad-4f81-9451-ff36bc91bd47

import Mathlib
import Definitions.hex_15.hex_f2.Def_WeilConjectures_PoincareDuality_TraceFKBoundedTopExactHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.compactH_surjective_of_epi_bounded`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Top compactly supported cohomology is right exact -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hproj : TraceFormula.Additivity.LocallyProjective K p) (d : ℕ)
    [SmoothOfRelativeDimension d (j ≫ p)] (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G) [Epi u]
    (N : ℕ) (hN : ℓ ^ N • 𝟙 F = 0) :
    Function.Surjective ((compactH j (2 * d)).map u) := by
  have hk : ℓ ^ N • 𝟙 (kernel u) = 0 := by
    apply (cancel_mono (kernel.ι u)).1
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp,
      ← Category.comp_id (kernel.ι u), ← Preadditive.comp_nsmul, hN, comp_zero]
  have hv := compactH_vanishing_bounded j p hproj d
    (TraceFormula.NoetherProj.topologicalKrullDim_le_of_smooth (j ≫ p) d)
    ℓ hℓ (kernel u) N (2 * d + 1) hk (Nat.lt_succ_self _)
  have hs : (ShortComplex.mk (kernel.ι u) u (kernel.condition u)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel u) }
  haveI := RfShriek.preservesFiniteLimits_shriek j
  have hs' := hs.map_of_exact (shriek j)
  intro z
  change ∃ x, Sheaf.H.map ((shriek j).map u) (2 * d) x = z
  refine Ext.covariant_sequence_exact₃ _ hs' z rfl ?_
  exact @Subsingleton.elim _ hv _ _

end WeilConjectures.PoincareDuality.TraceFK
end

end
