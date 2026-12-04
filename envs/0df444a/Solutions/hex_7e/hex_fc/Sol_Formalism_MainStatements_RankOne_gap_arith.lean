-- Prove2me | solution 1 for Formalism.MainStatements.RankOne.gap_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:15:27.578747+00:00
-- url     : https://prove2.me/submissions/e4021305-3865-4e4e-a234-89242d443c39

import Definitions.hex_12.hex_09.Def_CompanionTheory_AutomorphicTheory_RankOneTori_Factor
import Definitions.hex_44.hex_e3.Def_CompanionTheory_AutomorphicTheory_RankOneTori_BeRankScale
import Definitions.hex_17.hex_4c.Def_CompanionTheory_AutomorphicTheory_RankOneTori_NzTranslate
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_bb.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OneBesselTor
import Definitions.hex_47.hex_68.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KFinOfLowUnitH
import Definitions.hex_f4.hex_bb.Def_CompanionTheory_AutomorphicTheory_RankOneTori_FrameBesselBoundOfLargeConstants
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.FourierDecayAlt Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.L2.SG.Pf.OBT Formalism.BasicNotions
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}
set_option maxHeartbeats 1600000
namespace Formalism.MainStatements.RankOne
theorem _root_.solution (hk : 1 ≤ k) {C : ℝ} (hC : 100 ≤ C) :
    ThreeDimData.GapOK k r (C * ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)) ∧
    Pv.AmpDD.GapCell k r (C * ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set n : ℝ := ((2 * r + k + 1 : ℕ) : ℝ) with hn
  have hne : n = 2 * r + k + 1 := by rw [hn]; push_cast; ring
  set m : ℝ := 2 * ((r : ℝ) + 1) with hm
  have hme : ((2 * r + 2 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have hm2 : 2 ≤ m := by linarith
  have hmn : m ≤ n := by linarith
  set s := Real.sqrt m with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith)
  have hpow : m ^ ((9 : ℝ) / 2) = m ^ 4 * s := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
    norm_num
  set X : ℝ := ((3 * (r + 1) : ℕ) : ℝ) * n ^ 2 + n ^ 3 with hX
  have hn1 : 1 ≤ n := by linarith
  have hXn : n ^ 3 ≤ X := by rw [hX]; exact le_add_of_nonneg_left (by positivity)
  have hn3 : 1 ≤ n ^ 3 := one_le_pow₀ hn1
  have hn23 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
  have hm4 : 4 ≤ m ^ 2 := by nlinarith
  set Y : ℝ := m ^ 2 * n ^ 3 with hY
  have hY4 : 4 * n ^ 3 ≤ Y := mul_le_mul_of_nonneg_right hm4 (by positivity)
  have ha : ThreeDimData.aOf r (C * m ^ ((9 : ℝ) / 2) * X) = C * m ^ 4 * X / 8 := by
    unfold ThreeDimData.aOf
    rw [hpow, ← hm, ← hs]
    field_simp
  have hbig : 400 * Y ≤ C * m ^ 4 * X := by
    have e1 : 4 * Y ≤ m ^ 4 * X := by
      calc 4 * Y ≤ m ^ 2 * Y := mul_le_mul_of_nonneg_right hm4 (by positivity)
        _ = m ^ 4 * n ^ 3 := by rw [hY]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hXn (by positivity)
    calc 400 * Y = 100 * (4 * Y) := by ring
      _ ≤ C * (m ^ 4 * X) := mul_le_mul hC e1 (by positivity) (by linarith)
      _ = _ := by ring
  have hdN : ThreeDimData.dN k r ≤ n ^ 2 := by unfold ThreeDimData.dN; rw [hne]; nlinarith
  have hdN0 : 0 ≤ ThreeDimData.dN k r := by unfold ThreeDimData.dN; nlinarith
  have hAS : ThreeDimData.AS k r ≤ n ^ 3 := by
    unfold ThreeDimData.AS
    have : ((2 * r + k : ℕ) : ℝ) ≤ n := by push_cast; linarith
    calc _ ≤ n * n ^ 2 := mul_le_mul this hdN hdN0 (by linarith)
      _ = _ := by ring
  have hAS0 : 0 ≤ ThreeDimData.AS k r := mul_nonneg (Nat.cast_nonneg _) hdN0
  have hAG : ThreeDimData.AG k r ≤ 4 * n ^ 3 := by
    unfold ThreeDimData.AG
    have : ((k : ℝ) + r) * ((r : ℝ) + 1) ≤ n * n := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e : n ^ 2 = n * n := by ring
    calc _ = 4 * (((k : ℝ) + r) * ((r : ℝ) + 1)) := by ring
      _ ≤ _ := by linarith
  have hAG0 : 0 ≤ ThreeDimData.AG k r := by unfold ThreeDimData.AG; positivity
  have hM : ThreeDimData.Mexp r ≤ m ^ 2 / 2 := by
    have e : m ^ 2 / 2 = 2 * ((r : ℝ) ^ 2 + r + 1) + 2 * r := by rw [hm]; ring
    unfold ThreeDimData.Mexp
    linarith
  have h1 : 2 * ThreeDimData.Mexp r * (ThreeDimData.AS k r + ThreeDimData.AG k r) ≤ 5 * Y := by
    calc _ ≤ m ^ 2 * (5 * n ^ 3) := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = _ := by rw [hY]; ring
  have h2 : 9 * ((r : ℝ) + 1) * n ^ 2 ≤ 9 * n ^ 3 := by
    have : ((r : ℝ) + 1) * n ^ 2 ≤ n * n ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc _ = 9 * (((r : ℝ) + 1) * n ^ 2) := by ring
      _ ≤ 9 * (n * n ^ 2) := by linarith
      _ = _ := by ring
  have h3 : 10 * ((r : ℝ) + 1) ^ 2 * (ThreeDimData.AS k r + ThreeDimData.AG k r) ≤ 50 * Y / 4 := by
    have e : 10 * ((r : ℝ) + 1) ^ 2 = 10 * m ^ 2 / 4 := by rw [hm]; ring
    calc _ ≤ 10 * m ^ 2 / 4 * (5 * n ^ 3) := by
          rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [hY]; ring
  rw [hme]
  refine ⟨⟨hk, ?_, ?_, ?_⟩, ?_⟩
  · rw [hpow]
    have : C * m ^ 4 * X ≤ C * (m ^ 4 * s) * X := by
      have h0 : 0 ≤ C * m ^ 4 * X := by linarith
      calc _ ≤ C * m ^ 4 * X * s := le_mul_of_one_le_right h0 hs1
        _ = _ := by ring
    linarith
  · rw [ha]; linarith
  · rw [ha]; linarith
  · unfold Pv.AmpDD.GapCell
    rw [ha]; linarith
end Formalism.MainStatements.RankOne
