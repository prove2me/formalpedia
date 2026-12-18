-- Prove2me | solution 1 for GlobalTheory.ArithmeticHeightTower.Read1.form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:24.842316+00:00
-- url     : https://prove2.me/submissions/b7e4f720-2c76-4150-826f-4eff6f3ad0c5

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_fc.hex_b8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_Bridge
import Definitions.hex_4a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArFormExistsOfInt
import Definitions.hex_9c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMixOfBaseInt
import Definitions.hex_47.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HeightProjectionOfInt
import Definitions.hex_36.hex_93.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_ExistsMetricExtB
import Theorems.hex_e8.hex_a1.Thm_GlobalTheory_ArithmeticHeightTower_Read1_exists_ambientZ
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArInt_Model_IsConst_isSelfInter
import Theorems.hex_27.hex_f1.Thm_GlobalTheory_ArInt_isometric_comb_congr
import Theorems.hex_67.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_BaseZ_arFormExists_of_int
import Theorems.hex_cb.hex_f5.Thm_GlobalTheory_FlagZ_IsHh_isSelfInter
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_HermLB_Isometric_isSelfInter
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Set MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.ArithmeticHeightTower GlobalTheory.ArithmeticHeightTower.Read1
open GlobalTheory.Amb GlobalTheory.AmbMetric GlobalTheory.Published GlobalTheory.Published.Amb
namespace GlobalTheory.ArithmeticHeightTower.Read1
theorem _root_.solution (H : FormZ) : ArFormExists := by
  apply GlobalTheory.CompanionTheory.Ar.BaseZ.arFormExists_of_int
  intro X _ p D hX ι _ L
  obtain ⟨m, n, i, hci, hi, M, hM, hI⟩ := exists_ambientZ hX L
  haveI := hci
  subst hi
  obtain ⟨Φ, hΦ1, hΦ2⟩ := H m n X i D hX ι M hM
  refine ⟨Φ, fun c => ?_, hΦ2⟩
  exact (GlobalTheory.ArInt.isometric_comb_congr (fun j => hI j) c).isSelfInter hX (hΦ1 c)
end GlobalTheory.ArithmeticHeightTower.Read1
