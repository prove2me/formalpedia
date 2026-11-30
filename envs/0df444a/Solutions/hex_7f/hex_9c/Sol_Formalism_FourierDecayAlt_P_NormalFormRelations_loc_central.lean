-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:42:28.197786+00:00
-- url     : https://prove2.me/submissions/4a9e0118-6f3d-42a5-a528-9118bfc69051

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (X : MA.A P (MA.DQ P)) (h : ∀ i j, ∃ z : ℂ, X i j = algebraMap ℂ _ z) : X ∈ locAlg P := by
  intro U _ f hf ρ q hq
  refine (map_sum (evA q) (fun π' => (X ρ π').1 (f π')) Finset.univ).trans (Finset.sum_eq_zero fun π' _ => ?_)
  obtain ⟨z, hz⟩ := h ρ π'
  rw [hz]
  show z * MA.evQ P (f π') q = 0
  rw [hf π' q hq, mul_zero]
end Formalism.FourierDecayAlt.P.NormalFormRelations
