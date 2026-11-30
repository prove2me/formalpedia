-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_famD_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:13:33.530983+00:00
-- url     : https://prove2.me/submissions/13558da2-b5fa-475e-8503-69ef66ccd308

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (G : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) R.Kf) (hG : ∀ s, IsUnit (G s).det) (c : R.Kf)
    (hc : c ≠ 0) (s : Fin n') : IsLattice R.O (famD R.O G c s) := by
  refine ⟨_, ?_, rfl⟩
  rw [Matrix.det_mul]
  exact (hG s).mul (lb_D_det _ _ _ hc)
end Formalism.MainNotions.flipOneThree.Pf
