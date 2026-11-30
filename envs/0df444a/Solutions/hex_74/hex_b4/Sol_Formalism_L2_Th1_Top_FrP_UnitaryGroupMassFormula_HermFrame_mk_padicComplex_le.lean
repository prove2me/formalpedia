-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.mk_padicComplex_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:16:25.296886+00:00
-- url     : https://prove2.me/submissions/2984498c-3b20-4f63-883b-d0beaedff508

import Definitions.hex_58.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_IsUnitaryK
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Theorems.hex_94.hex_6f.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_mk_le_of_denseRange
import Theorems.hex_f8.hex_68.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_mk_padicAlgCl_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Cardinal
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution (p : ℕ) [Fact p.Prime] : #ℂ_[p] ≤ 𝔠 := by
  calc #ℂ_[p] ≤ #(ℕ → PadicAlgCl p) := mk_le_of_denseRange UniformSpace.Completion.denseRange_coe
    _ = #(PadicAlgCl p) ^ ℵ₀ := by rw [← power_def, Cardinal.mk_nat]
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_right (mk_padicAlgCl_le p)
    _ = 𝔠 := continuum_power_aleph0
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
