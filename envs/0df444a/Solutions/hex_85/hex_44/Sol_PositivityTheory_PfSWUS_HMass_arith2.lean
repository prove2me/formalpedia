-- Prove2me | solution 1 for PositivityTheory.PfSWUS.HMass.arith2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:04.75716+00:00
-- url     : https://prove2.me/submissions/30fce2d0-d55a-4cb9-a4a4-eaebbff3dae7

import Definitions.hex_5f.hex_a0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_Reduce
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_e5.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductLocalDensitiesConverges
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
import Definitions.hex_e2.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddBlockAnisotropic
import Definitions.hex_69.hex_01.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfRankSmallOrZero
import Definitions.hex_74.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteVolumeInductionCompactSum
import Definitions.hex_06.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SiegelDensitiesLowAOf
import Theorems.hex_c6.hex_1b.Thm_CompanionTheory_SWFin_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HMass
namespace PositivityTheory.PfSWUS.HMass
theorem _root_.solution {x y q A B : ℝ} (hq : 1 ≤ q) (hx : |x - 1| ≤ A / q ^ 2) (hy : |y - 1| ≤ B / q ^ 2) :
    |x * y - 1| ≤ (|A| + |B| + |A| * |B|) / q ^ 2 := by
  have hq0 : 0 < q ^ 2 := by positivity
  set e : ℝ := 1 / q ^ 2 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one hq0]
    nlinarith
  have hx' : |x - 1| ≤ |A| * e := by
    refine hx.trans ?_
    rw [he, mul_one_div]
    exact div_le_div_of_nonneg_right (le_abs_self A) hq0.le
  have hy' : |y - 1| ≤ |B| * e := by
    refine hy.trans ?_
    rw [he, mul_one_div]
    exact div_le_div_of_nonneg_right (le_abs_self B) hq0.le
  have hA : 0 ≤ |A| := abs_nonneg A
  have hB : 0 ≤ |B| := abs_nonneg B
  have hdec : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by ring
  have hprod : |(x - 1) * (y - 1)| ≤ |A| * |B| * e := by
    rw [abs_mul]
    calc |x - 1| * |y - 1| ≤ (|A| * e) * (|B| * e) :=
          mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
      _ = |A| * |B| * e * e := by ring
      _ ≤ |A| * |B| * e * 1 := mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = |A| * |B| * e := by ring
  have htri : |x * y - 1| ≤ |(x - 1) * (y - 1)| + |x - 1| + |y - 1| := by
    rw [hdec]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hfin : (|A| + |B| + |A| * |B|) / q ^ 2 = (|A| + |B| + |A| * |B|) * e := by rw [he, mul_one_div]
  rw [hfin]
  nlinarith
end PositivityTheory.PfSWUS.HMass
