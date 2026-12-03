-- Prove2me | solution 2 for Formalism.L2.G.Model.finrank_dualWeyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:19.995785+00:00
-- url     : https://prove2.me/submissions/0bf84bc7-a455-4a25-a2e5-472a299a612d

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Theorems.hex_e3.hex_b8.Thm_Formalism_L2_G_Model_card_ssIdx
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite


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
theorem _root_.solution (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ) :
    Module.finrank K (dualWeyl K k k ν) = dGT k (fun t => (ν t : ℤ)) := by
  obtain ⟨b, hb, -⟩ := Formalism.GradedWeylDivisibility.sSBasis K k k ν
  haveI : Fintype ↥(ssIdx k k ν) := (Formalism.GradedWeylDivisibility.sSIdxFinite k k ν).fintype
  rw [← hb.2.1, finrank_span_eq_card hb.1, ← Nat.card_eq_fintype_card, card_ssIdx]
end Formalism.L2.G.Model
