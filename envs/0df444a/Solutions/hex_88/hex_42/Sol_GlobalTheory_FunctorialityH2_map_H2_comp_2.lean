-- Prove2me | solution 2 for GlobalTheory.FunctorialityH2.map_H2_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:41:54.015196+00:00
-- url     : https://prove2.me/submissions/a8c931d7-9cea-4d0f-a861-f4a4ec35811b

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.FunctorialityH2
variable {R : Type*} [CommRing R] {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable {M' : Type*} [AddCommGroup M'] [Module R M'] [TopologicalSpace M']
  [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
variable {M'' : Type*} [AddCommGroup M''] [Module R M''] [TopologicalSpace M'']
  [IsTopologicalAddGroup M''] [ContinuousConstSMul R M'']
variable (rho : Representation R G M) (rho' : Representation R G M')
  (rho'' : Representation R G M'')
theorem solution (u : M →ₗ[R] M') (hu : Continuous u)
    (hue : ∀ g m, u (rho g m) = rho' g (u m)) (v : M' →ₗ[R] M'') (hv : Continuous v)
    (hve : ∀ g m, v (rho' g m) = rho'' g (v m)) (hvu : Continuous (v ∘ₗ u))
    (hvue : ∀ g m, (v ∘ₗ u) (rho g m) = rho'' g ((v ∘ₗ u) m)) :
    mapH2 rho rho'' (v ∘ₗ u) hvu hvue =
      mapH2 rho' rho'' v hv hve ∘ₗ mapH2 rho rho' u hu hue := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold mapH2; try unfold rho; first | fun_prop | continuity | measurability | simp_all | aesop)
