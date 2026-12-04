-- Prove2me | solution 1 for GlobalTheory.DegCnt.PairMean.mid_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:13:35.803981+00:00
-- url     : https://prove2.me/submissions/faceffe5-73eb-4504-93ac-21ec6d35e316

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_e7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLatticeStatement
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairsIsometryNoFixedVectorCountBoundStatement
import Definitions.hex_8a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountIsometryPairsWithGivenFixedSpaceStatement
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_d0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscNResNeZero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PairMean
namespace GlobalTheory.DegCnt.PairMean
theorem _root_.solution (m A c D X Y : ℝ) (g n s k f j x x' : ℕ) (hm : 0 ≤ m) (hA : 0 ≤ A) (hc : 0 ≤ c) (hD : 1 ≤ D)
    (hX : X = (x : ℝ) * x') (hX1 : 1 ≤ X) (hY : Y = X * D ^ 2) (hg : 2 ≤ g) (hn : 1 ≤ n) (hnD : (n : ℝ) ≤ D * X)
    (hs : s ≤ k) :
    m * (A * 16 ^ (s * k * f)) * ((n : ℝ) / D) ^ ((k : ℝ) / 2) * ((n : ℝ) * D) ^ (5 * (s : ℝ) + 5 + 2 * c) *
      (((2 / (g : ℝ)) ^ (2 * s * f) * D * x * x' / n) ^ ((k : ℝ) / 2) * X ^ (2 * (s : ℝ) + 2 * c + 1) *
        Y ^ (3 * (2 * j + 1)) * ((4 * s * f : ℕ) : ℝ) ^ (4 * s * f)) ≤
    m * X ^ ((k : ℝ) / 2) * Y ^ (6 * (j : ℝ) + 9 + 4 * c) * A *
      ((32 / (g : ℝ)) ^ (k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * f) * Y ^ 7) ^ s := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have g0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have D0 : 0 < D := by linarith
  have X0 : 0 < X := by linarith
  have hXY : X ≤ Y := by rw [hY]; exact le_mul_of_one_le_right X0.le (one_le_pow₀ hD)
  have Y0 : 0 < Y := by linarith
  have e1 : ((n : ℝ) / D) ^ ((k : ℝ) / 2) * ((2 / (g : ℝ)) ^ (2 * s * f) * D * x * x' / n) ^ ((k : ℝ) / 2) =
      (2 / (g : ℝ)) ^ (s * k * f) * X ^ ((k : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have : (n : ℝ) / D * ((2 / (g : ℝ)) ^ (2 * s * f) * D * x * x' / n) = (2 / (g : ℝ)) ^ (2 * s * f) * X := by
      rw [hX]; field_simp
    rw [this, Real.mul_rpow (by positivity) X0.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast]
    congr 2
    push_cast
    ring
  have b1 : ((n : ℝ) * D) ^ (5 * (s : ℝ) + 5 + 2 * c) ≤ Y ^ (5 * (s : ℝ) + 5 + 2 * c) :=
    Real.rpow_le_rpow (by positivity) (by rw [hY]; nlinarith) (by positivity)
  have b2 : X ^ (2 * (s : ℝ) + 2 * c + 1) ≤ Y ^ (2 * (s : ℝ) + 2 * c + 1) :=
    Real.rpow_le_rpow X0.le hXY (by positivity)
  have b3 : ((4 * s * f : ℕ) : ℝ) ^ (4 * s * f) ≤ ((4 * k * f : ℕ) : ℝ) ^ (4 * s * f) := by gcongr
  have e2 : Y ^ (5 * (s : ℝ) + 5 + 2 * c) * Y ^ (2 * (s : ℝ) + 2 * c + 1) * Y ^ (3 * (2 * j + 1)) =
      Y ^ (6 * (j : ℝ) + 9 + 4 * c) * (Y ^ 7) ^ s := by
    rw [← pow_mul, ← Real.rpow_natCast Y (3 * _), ← Real.rpow_natCast Y (7 * _), ← Real.rpow_add Y0,
      ← Real.rpow_add Y0, ← Real.rpow_add Y0]
    congr 1
    push_cast
    ring
  have e3 : (16 : ℝ) ^ (s * k * f) * (2 / (g : ℝ)) ^ (s * k * f) = ((32 / (g : ℝ)) ^ (k * f)) ^ s := by
    rw [← mul_pow, ← pow_mul]
    congr 1 <;> ring
  have e4 : ((4 * k * f : ℕ) : ℝ) ^ (4 * s * f) = (((4 * k * f : ℕ) : ℝ) ^ (4 * f)) ^ s := by
    rw [← pow_mul]; congr 1; ring
  calc _ = m * A * 16 ^ (s * k * f) * (((n : ℝ) / D) ^ ((k : ℝ) / 2) *
        ((2 / (g : ℝ)) ^ (2 * s * f) * D * x * x' / n) ^ ((k : ℝ) / 2)) *
        (((n : ℝ) * D) ^ (5 * (s : ℝ) + 5 + 2 * c) * X ^ (2 * (s : ℝ) + 2 * c + 1) * Y ^ (3 * (2 * j + 1))) *
        ((4 * s * f : ℕ) : ℝ) ^ (4 * s * f) := by ring
    _ ≤ m * A * 16 ^ (s * k * f) * ((2 / (g : ℝ)) ^ (s * k * f) * X ^ ((k : ℝ) / 2)) *
        (Y ^ (5 * (s : ℝ) + 5 + 2 * c) * Y ^ (2 * (s : ℝ) + 2 * c + 1) * Y ^ (3 * (2 * j + 1))) *
        ((4 * k * f : ℕ) : ℝ) ^ (4 * s * f) := by rw [e1]; gcongr
    _ = m * X ^ ((k : ℝ) / 2) * A * ((16 : ℝ) ^ (s * k * f) * (2 / (g : ℝ)) ^ (s * k * f)) *
        (Y ^ (5 * (s : ℝ) + 5 + 2 * c) * Y ^ (2 * (s : ℝ) + 2 * c + 1) * Y ^ (3 * (2 * j + 1))) *
        ((4 * k * f : ℕ) : ℝ) ^ (4 * s * f) := by ring
    _ = _ := by rw [e2, e3, e4, mul_pow, mul_pow]; ring
end GlobalTheory.DegCnt.PairMean
