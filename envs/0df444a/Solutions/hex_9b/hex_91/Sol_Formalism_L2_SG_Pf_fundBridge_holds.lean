-- Prove2me | solution 1 for Formalism.L2.SG.Pf.fundBridge_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:46:46.847061+00:00
-- url     : https://prove2.me/submissions/42eb18fd-1b52-45cb-8ab7-8ba2d4ac8eb4

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : FundBridge X := by
  haveI := X.B.sf
  haveI := X.B.haar
  haveI := Formalism.L2.SG.Count.muA_isHaar X.B.I X.B.μf
  show IsFundamentalDomain (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) X.B.fund (X.B.I.muA X.B.μf)
  obtain ⟨hmeas, hcov, hdisj⟩ := X.B.fund_spec
  refine IsFundamentalDomain.mk'' hmeas.nullMeasurableSet
    (Filter.Eventually.of_forall fun y => ?_) (fun g hg => ?_) (fun g => ?_)
  · obtain ⟨γ, hγ, hy⟩ := hcov y
    exact ⟨⟨γ, hγ⟩, hy⟩
  · have hg' : (g : X.B.I.GA) ≠ 1 := fun h => hg (Subtype.ext h)
    exact hdisj g g.2 hg'
  · exact (measurePreserving_mul_left (X.B.I.muA X.B.μf) (g : X.B.I.GA)).quasiMeasurePreserving
end Formalism.L2.SG.Pf
