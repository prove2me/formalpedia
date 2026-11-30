-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.bad_share_of_extension_proposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:53:58.855587+00:00
-- url     : https://prove2.me/submissions/4a89e8d3-8c98-4032-8b56-3f5e9159cbf6

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_74.hex_15.Thm_Formalism_MainNotions_G_Joints_depth_bound_of_extension
import Theorems.hex_45.hex_f4.Thm_Formalism_MainNotions_G_Joints_badShare_spec
import Theorems.hex_67.hex_23.Thm_Formalism_MainNotions_G_Joints_noZeroSMul_mvPoly
import Theorems.hex_30.hex_94.Thm_Formalism_MainNotions_G_Joints_depthD_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C₀ CH CA CE1 CE2 Cm Ckap Ct Cc : ℝ) (hCA : 0 ≤ CA)
    (h : Formalism.MainNotions.ColumnSystems.HerrExtensionClass D C₀ CH CH CH CH CH CE1 CE2 Cm Ckap Ct Cc) :
    Formalism.MainNotions.flipOneThree.admB2 D C₀ CH CA CE1 CE2 Cm Ckap Ct Cc := by
  refine depth_bound_of_extension D C₀ CH CA CE1 CE2 Cm Ckap Ct Cc h ?_
  intro X _ O _ _ _ hX j
  have hY := hX.1.1
  have hkp := hX.1.2.1
  have hm : 1 ≤ X.m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne X.m)
  have hp : 1 < X.p := by
    have hk : (2 : ℝ) ≤ X.k := by
      unfold Formalism.MainNotions.ColumnSystems.Loc.k; have : (1 : ℝ) ≤ (X.m : ℝ) := by exact_mod_cast hm
      linarith
    have hk2 : (4 : ℝ) ≤ X.k ^ 2 := by nlinarith
    have hY2 : (1 : ℝ) ≤ X.Y ^ 2 := by nlinarith
    have : (4 : ℝ) ≤ (X.p : ℝ) := by
      have := mul_le_mul hk2 hY2 (by norm_num) (by positivity)
      linarith
    exact_mod_cast (show (1 : ℝ) < X.p by linarith)
  have := noZeroSMul_mvPoly O (BVar (2 * segS X.TT j + 1) X.m (X.seg C₀ CE1 CE2 j).t)
  obtain ⟨h0, hg⟩ := badShare_spec X.p (segForm O X.p X.m (X.seg C₀ CE1 CE2 j))
    (segLat O X.p X.m (X.seg C₀ CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (X.m0 Cm))
    (Formalism.MainNotions.flipOneThree.depthD CA X.p X.a X.TT.card X.N1 X.m X.Y)
  exact ⟨depthD_nonneg CA hCA X.p X.a X.TT.card X.N1 X.m X.Y hp hm, h0, hg⟩
end Formalism.MainNotions.G.Joints
