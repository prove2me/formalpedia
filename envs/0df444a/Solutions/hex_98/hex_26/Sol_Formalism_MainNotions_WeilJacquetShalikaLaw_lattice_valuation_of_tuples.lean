-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.lattice_valuation_of_tuples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:47:54.198465+00:00
-- url     : https://prove2.me/submissions/48eaa45f-d92f-494b-988c-87f06d37018f

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_a7.hex_30.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_used_muAt
import Theorems.hex_b3.hex_4e.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_lowS_eq_lowFE
import Theorems.hex_71.hex_3d.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_LatTied_tw
import Theorems.hex_d5.hex_e2.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_vKge_muAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
variable {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
  {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {sp : ℝ}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw
theorem _root_.solution (W : TwLoc D Y) (hE : ErrDefs D L Xe lev K ce) (h : TupleLatticeValuation D L X Y K Dx W lev Xe ce 0) :
    BaseChangeDefiniteGood D L X Y K := by
  intro hT hL u w hg F hF
  have h1 := h hE (D.what₂.muAt w) (used_muAt D w) hT ((LatTied_tw W _ hT).2 hL) u w hg (Dx.Qp_muAt w) F hF
  rw [vKge_muAt, lowS_eq_lowFE hE.edef, zero_mul, add_zero] at h1
  exact h1
end Formalism.MainNotions.WeilJacquetShalikaLaw
