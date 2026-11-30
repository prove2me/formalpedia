-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_projPoint_mk_1d6b438f1cac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:36:48.066266+00:00
-- url     : https://prove2.me/submissions/c8140513-8dfd-441b-9a6c-e9d6cd685680

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Theorems.hex_13.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_projPointOf_smul_81dec619837d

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
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
variable {A : Type*} [CommRing A]
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (hw : w ≠ 0) :
    projPoint ρ (Projectivization.mk ℂ w hw) = projPointOf ρ w hw := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ (Projectivization.rep_nonzero _) hw).1
    (Projectivization.mk_rep (Projectivization.mk ℂ w hw))
  rw [projPoint]
  have e : (Projectivization.mk ℂ w hw).rep = (c : ℂ) • w := hc.symm
  simp_rw [e]
  exact projPointOf_smul ρ hw (Units.ne_zero _)
end GroundTheory.Heights₂.Heights
