-- Prove2me | solution 1 for GlobalTheory.Mass.PrimMeanRow.num_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:23.334115+00:00
-- url     : https://prove2.me/submissions/1c3de3ec-9e3b-4611-b68e-a808bbb5b255

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMass
import Definitions.hex_40.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticesMoveWithIsometries
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_e0.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumMonoSubadditive
import Definitions.hex_1a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatInIsLattice
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_76.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLatticeOfUnimodularLandherrStatement
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Definitions.hex_f5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeMassRatioStatement
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRowLatticeOrthogonalSplitPrimeStatement
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanCountPrimitiveSublatticesOverGenus
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.PrimMeanRow
namespace GlobalTheory.Mass.PrimMeanRow
theorem _root_.solution (c₀ C L rd HH de N E : ℝ) (k m f : ℕ) (hc : 0 < c₀) (hC : 16 ≤ C) (hC' : 1 / c₀ ≤ C) (hL : 0 ≤ L)
    (hrd : 1 ≤ rd) (hrd' : Real.log rd ≤ L / c₀) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hH : Real.exp L ^ (C * (m : ℝ) ^ 2 * f) ≤ HH) (hde : 1 ≤ de) (hN : 1 ≤ N) (hE : 0 ≤ E) :
    (9 * rd) ^ (k * f) * de ^ k ≤ (de / N) ^ k * (de * N) ^ E * ((C * k) ^ (k * f) * (HH * N) ^ (C * k)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hf' : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hN0 : 0 < N := by linarith
  have h1 : rd ^ f ≤ HH := by
    refine le_trans ?_ hH
    rw [← Real.exp_mul, ← Real.exp_log (show 0 < rd by linarith), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have a1 : L / c₀ ≤ L * C := by
      rw [div_eq_mul_one_div]; gcongr
    have a2 : L * C ≤ L * C * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    calc (f : ℝ) * Real.log rd ≤ f * (L * C * (m : ℝ) ^ 2) := by gcongr; linarith
      _ = _ := by ring
  have h0 : 1 ≤ rd ^ f := one_le_pow₀ hrd
  have h2 : (rd ^ f * N) ^ k ≤ (HH * N) ^ (C * k) := by
    calc (rd ^ f * N) ^ k ≤ (HH * N) ^ k := by gcongr
      _ = (HH * N) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by nlinarith)
  have h3 : 1 ≤ (de * N) ^ E := Real.one_le_rpow (by nlinarith) hE
  have h4 : (9 : ℝ) ^ (k * f) ≤ (C * k) ^ (k * f) := by gcongr; nlinarith
  calc (9 * rd) ^ (k * f) * de ^ k = (de / N) ^ k * 1 * (9 ^ (k * f) * (rd ^ f * N) ^ k) := by
        rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm f k]; field_simp
    _ ≤ _ := by gcongr
end GlobalTheory.Mass.PrimMeanRow
