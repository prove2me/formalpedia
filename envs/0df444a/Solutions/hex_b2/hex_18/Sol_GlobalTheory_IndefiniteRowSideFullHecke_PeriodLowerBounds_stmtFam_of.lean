-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds.stmtFam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:53:06.131458+00:00
-- url     : https://prove2.me/submissions/56bbae83-b708-4f8f-acf0-df11e3daa73e

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators
namespace GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
theorem _root_.solution (h : Stmt) {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) : FamilyErrorExponentBound Fm C1 := fun hC x hx i =>
  have h1 := h _ (Fm.L x i) (Fm.ex x hx i).errX (Fm.ex x hx i).lev Fm.GK Fm.cX.err C1
    (Fm.ex x hx i).fdef (Fm.ex x hx i).err hC
  ⟨h1.1, fun hP => ⟨(h1.2 hP).1, (h1.2 hP).2 (Fm.nuDef x hx i)⟩⟩
end GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
