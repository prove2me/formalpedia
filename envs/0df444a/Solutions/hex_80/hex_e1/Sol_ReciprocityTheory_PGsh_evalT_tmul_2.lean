-- Prove2me | solution 2 for ReciprocityTheory.PGsh.evalT_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:18:44.218515+00:00
-- url     : https://prove2.me/submissions/d4692189-c39e-46de-ac10-aa661800486a

import Definitions.hex_b5.hex_b3.Def_ReciprocityTheory_DualLattices_ModuliPointsState
import Definitions.hex_8a.hex_41.Def_ReciprocityTheory_DualLattices_NilSurjOfSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
variable {M : Type u} [AddCommGroup M] [Module R₀ M]
theorem solution {A : Type u} [CommRing A] [Algebra R₀ A] (H : M →ₗ[R₀] A) (K : Submodule R₀ A)
    (g : M) (k : K) : evalT H K (g ⊗ₜ k) = H g * k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
