-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.off_level_bound_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:47:57.138301+00:00
-- url     : https://prove2.me/submissions/1a7cdae9-b474-47e5-b412-e7c560186f8a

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
import Theorems.hex_72.hex_b2.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_off_level_bound
import Theorems.hex_01.hex_cf.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_gainD_le_gainS
import Theorems.hex_dc.hex_95.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_gIdx_of_served
import Theorems.hex_0a.hex_db.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_local_compatibility_family
import Theorems.hex_7f.hex_ea.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_isCs_drop
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
namespace Formalism.MainNotions.WeilJacquetShalikaLaw
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x)
    (hC : ∀ (u : (Fm.D x i).what₂.Word) (p : ℕ), Cand (Fm.D x i) (Fm.L x i) Fm.GK p → p ≠ ((Fm.D x i).mem u).A.T →
      GIdx (Fm.D x i).host ((Fm.D x i).mem u).A.T p)
    (hP : PairInt (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw)
    (h : Conclusion1 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK (Fm.ex x hx i).cmp (Fm.X x i) (Fm.ex x hx i).tw
      (Fm.ex x hx i).lev (Fm.ex x hx i).errX Fm.cX.err 1) :
    ∀ u (w : (Fm.D x i).what₂.places.Pl), (Fm.D x i).what₂.places.resChar w ≠ ((Fm.D x i).mem u).A.T →
      (Fm.D x i).what₂.places.resChar w ∉ ({(Fm.D x i).host.g 0, (Fm.D x i).host.g 1} : Finset ℕ) →
      ∀ φ : ((Fm.D x i).div.Nu u).V, φ ∈ (Fm.L x i).NuLat u →
      ∀ F ∈ ((Fm.D x i).what₂.Mtilde ((Fm.D x i).what₂.muAt w)).carrier, F ∈ (Fm.D x i).what₂.V0 ((Fm.D x i).what₂.muAt w) →
        ∃ y : (Fm.D x i).what₂.LL,
          (Fm.D x i).what₂.embLL y = (Fm.D x i).what₂.perCol u ((Fm.D x i).what₂.muAt w) ((Fm.D x i).jN u φ) F ∧
          (y = 0 ∨ ur (Fm.D x i) w ((Fm.L x i).sg u w) ≤ (vAdd ((Fm.D x i).plEq w) y : ℝ)) := by
  exact off_level_bound hP (Fm.ex x hx i).err (local_compatibility_family Fm x hx i) (Fm.ex x hx i).lat.served
    (Fm.nuDef x hx i).1 (fun u w hw hVV => gIdx_of_served hC u w hw hVV)
    (fun w j hj => gainD_le_gainS (Fm.fills x hx i) (fun p hp hc => isCs_drop Fm x hx i p hp hc) w j hj) h
end Formalism.MainNotions.WeilJacquetShalikaLaw
