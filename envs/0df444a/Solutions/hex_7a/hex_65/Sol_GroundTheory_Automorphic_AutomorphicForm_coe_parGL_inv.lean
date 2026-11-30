-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.coe_parGL_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:33:21.840522+00:00
-- url     : https://prove2.me/submissions/d3c6ebe3-c3bc-4ba0-9d91-842758f0b5a3

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {n : ℕ} {S : Finset ℕ} {R : Type*} [CommRing R]
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (X : PPos n S → R) :
    (((parGL X)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = (parMatrix X).adjugate := by
  change (parMatrix X)⁻¹ = _
  rw [Matrix.inv_def, det_parMatrix, Ring.inverse_one, one_smul]
end GroundTheory.Automorphic.AutomorphicForm
