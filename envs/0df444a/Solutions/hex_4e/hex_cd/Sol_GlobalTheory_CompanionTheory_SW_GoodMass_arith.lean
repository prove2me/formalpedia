-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GoodMass.arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:53:23.481424+00:00
-- url     : https://prove2.me/submissions/5614f67d-6d79-44e2-919a-6f3b55720a30

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_8a.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SplitAnisotropic
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_8d.hex_b2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsGramFiberMeasuresStatement
import Definitions.hex_32.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlacesStatement
import Definitions.hex_37.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAllStatement
import Definitions.hex_ac.hex_b9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberMeasuresAgreeAlmostAllStatement
import Definitions.hex_8e.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesCongruentTargetAlmostAllStatement
import Definitions.hex_fd.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBlockOneAlmostAllStatement
import Definitions.hex_4d.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankZeroGramFiberMeasureStatement
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GoodMass
namespace GlobalTheory.CompanionTheory.SW.GoodMass
theorem _root_.solution {x y q C : ℝ} {k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) (hx : |x - 1| ≤ 2 / q ^ k)
    (hy : |y - 1| ≤ C / q ^ 2) : |x * y - 1| ≤ (3 * |C| + 2) / q ^ 2 := by
  have hq0 : 0 < q ^ 2 := by positivity
  set e : ℝ := 1 / q ^ 2 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one hq0]
    nlinarith
  have hx' : |x - 1| ≤ 2 * e := by
    refine hx.trans ?_
    rw [he, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hq0 (pow_le_pow_right₀ hq hk)
  have hy' : |y - 1| ≤ |C| * e := by
    refine hy.trans ?_
    rw [he, mul_one_div]
    exact div_le_div_of_nonneg_right (le_abs_self C) hq0.le
  have hC : 0 ≤ |C| := abs_nonneg C
  have hdec : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by ring
  have hprod : |(x - 1) * (y - 1)| ≤ 2 * |C| * e := by
    rw [abs_mul]
    calc |x - 1| * |y - 1| ≤ (2 * e) * (|C| * e) :=
          mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
      _ = 2 * |C| * e * e := by ring
      _ ≤ 2 * |C| * e * 1 := by
          exact mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = 2 * |C| * e := by ring
  have htri : |x * y - 1| ≤ |(x - 1) * (y - 1)| + |x - 1| + |y - 1| := by
    rw [hdec]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hfin : (3 * |C| + 2) / q ^ 2 = (3 * |C| + 2) * e := by rw [he, mul_one_div]
  rw [hfin]
  nlinarith
end GlobalTheory.CompanionTheory.SW.GoodMass
