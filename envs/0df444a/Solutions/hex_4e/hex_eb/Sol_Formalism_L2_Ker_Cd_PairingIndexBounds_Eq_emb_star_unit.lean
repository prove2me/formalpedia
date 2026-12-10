-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.emb_star_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:13:00.998018+00:00
-- url     : https://prove2.me/submissions/11a1bd6c-ccae-4021-8186-fdd5d76c7f1f

import Definitions.hex_77.hex_c6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdealAlt
import Definitions.hex_e0.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_CharacterFactorUnitaryAction
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : Car}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution (τ : D.what₂.Tau) (x : D.host.E) (hx : letI := D.host.cmStar; x * star x = 1) :
    (letI := D.host.cmStar; TaylorLogMetric.embT D τ (star x)) = (TaylorLogMetric.embT D τ x)⁻¹ := by
  letI := D.host.cmStar
  have h := congrArg (TaylorLogMetric.embT D τ) hx
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
