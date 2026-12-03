-- Prove2me | solution 1 for Formalism.L2.G.Model.weyl_dualWeyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:05:56.267583+00:00
-- url     : https://prove2.me/submissions/34f9da8a-6d0e-4a70-9ad8-44320dfbc451

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Theorems.hex_5e.hex_78.Thm_Formalism_L2_G_Model_finrank_dualWeyl
import Theorems.hex_cb.hex_02.Thm_Formalism_L2_G_Model_weylQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.L2.G.Model
theorem _root_.solution (K : Type) [Field K] (n : ℕ) (nu : Fin n → ℕ) (h : Antitone nu) :
    (Module.finrank K (dualWeyl K n n nu) : ℚ) =
      ∏ i : Fin n, ∏ j : Fin n,
        if i < j then ((nu i : ℚ) - (nu j : ℚ) + (j : ℚ) - (i : ℚ)) / ((j : ℚ) - (i : ℚ)) else 1 := by
  rw [finrank_dualWeyl K n nu, weylQ n (fun t => (nu t : ℤ)) (fun a b hab => Nat.cast_le.mpr (h hab))]
  push_cast
  rfl
end Formalism.L2.G.Model
