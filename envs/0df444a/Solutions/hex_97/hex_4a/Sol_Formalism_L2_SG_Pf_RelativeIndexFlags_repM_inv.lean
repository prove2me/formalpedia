-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelativeIndexFlags.repM_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:14:25.53293+00:00
-- url     : https://prove2.me/submissions/77550c97-3688-4c32-b01f-7fe261389c5e

import Mathlib
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_04.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_ExistsUpUni
import Theorems.hex_04.hex_53.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_apply_comb
import Theorems.hex_7a.hex_23.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_sum_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
variable {f : Fin (r + 1) → S.V}
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
theorem _root_.solution {n : S.V ≃ₗ[E] S.V} {N : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (h : RepM f n N)
    (hN : IsUnit N.det) : RepM f n⁻¹ N⁻¹ := fun b => by
  have key : n (∑ c, N⁻¹ c b • f c) = f b := by
    rw [apply_comb h, Matrix.mul_nonsing_inv N hN, sum_one]
  rw [← key]
  exact n.symm_apply_apply _
end Formalism.L2.SG.Pf.RelativeIndexFlags
