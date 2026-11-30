-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvU.diagPow_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:46:49.257712+00:00
-- url     : https://prove2.me/submissions/0f1136a5-7bb7-4669-9b38-edea77a31278

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_70.hex_c8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifA
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
import Theorems.hex_f9.hex_51.Thm_DiscreteGroups_sglob_LConvU_diagPow_add
import Theorems.hex_e2.hex_cd.Thm_DiscreteGroups_sglob_LConvU_diagPow_zero
import Theorems.hex_24.hex_5a.Thm_GroundTheory_Automorphic_Parabolic_diagPow_add
import Theorems.hex_25.hex_a7.Thm_GroundTheory_Automorphic_Parabolic_diagPow_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan
  GroundTheory.Automorphic.Parabolic ValuativeRel Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace DiscreteGroups.sglob.LConvU
theorem _root_.solution (μ : Fin n → ℤ) : diagPow F n (-μ) = (diagPow F n μ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← diagPow_add, neg_add_cancel, diagPow_zero]
end DiscreteGroups.sglob.LConvU
