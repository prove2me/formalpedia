-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_of_pos_20ee9aca1e16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:31.071097+00:00
-- url     : https://prove2.me/submissions/f9b005dd-bd43-4a20-b003-963361ba18ce

import Mathlib
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization NumberField
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable (A : Type u) [CommRing A] (N : ℕ)
variable {A N}
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution (p : Spec (.of A)) {f : MvPolynomial (Fin (N + 1)) A} {n : ℕ}
    (hn : 0 < n) (hf : f ∈ ProjSpace.grading A N n) :
    f ∈ ((baseSection A N).base p).asHomogeneousIdeal ↔
      MvPolynomial.eval (Pi.single 0 1) f ∈ p.asIdeal := by
  have h := Proj.fromOfGlobalSections_preimage_basicOpen (ProjSpace.grading A N) (baseEval A N)
    (baseEval_irrelevant A N) hn hf
  have h' : p ∈ (baseSection A N) ⁻¹ᵁ Proj.basicOpen (ProjSpace.grading A N) f ↔
      p ∈ (Spec (.of A)).basicOpen (baseEval A N f) := by
    rw [baseSection, h]
  rw [baseEval, RingHom.comp_apply, basicOpen_eq_of_affine] at h'
  rw [← not_iff_not]
  exact h'
end GroundTheory.Heights₂.Heights.ProjScheme
