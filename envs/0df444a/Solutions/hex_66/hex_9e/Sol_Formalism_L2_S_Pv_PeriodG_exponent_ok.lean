-- Prove2me | solution 1 for Formalism.L2.S.Pv.PeriodG.exponent_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T17:16:39.744538+00:00
-- url     : https://prove2.me/submissions/a5492c5c-8926-4f9b-a13b-27ac68dda850

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Theorems.hex_ad.hex_9b.Thm_Formalism_L2_S_Pv_PeriodG_thrStar_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.PeriodG
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
variable {k r : ℕ}
namespace Formalism.L2.S.Pv.PeriodG
theorem _root_.solution (k r : ℕ) {h : ℝ} (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h) (ε : Fin (2 * r + k + 1) → Bool) :
    ∃ m : ℕ, Formalism.FourierDecayAlt.ThreeDimData.AG k r < m ∧ ReciprocityTheory.ChartRestriction.DS.thrStar ε + m < h := by
  obtain ⟨hk, hh, -, -⟩ := hok
  refine ⟨⌊Formalism.FourierDecayAlt.ThreeDimData.AG k r⌋₊ + 1, ?_, ?_⟩
  · push_cast
    exact Nat.lt_floor_add_one _
  · have h1 := thrStar_le ε
    have hAGv : Formalism.FourierDecayAlt.ThreeDimData.AG k r = 4 * ((k : ℝ) + r) * (r + 1) := rfl
    have hAG : (0 : ℝ) ≤ Formalism.FourierDecayAlt.ThreeDimData.AG k r := by
      rw [hAGv]
      positivity
    have hfl : (⌊Formalism.FourierDecayAlt.ThreeDimData.AG k r⌋₊ : ℝ) ≤ Formalism.FourierDecayAlt.ThreeDimData.AG k r := Nat.floor_le hAG
    push_cast at hh h1 ⊢
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hr : (0 : ℝ) ≤ r := r.cast_nonneg
    set x : ℝ := 2 * (r : ℝ) + k + 1 with hx
    have hx2 : 2 ≤ x := by linarith
    have hkr : ((k : ℝ) + r) * (r + 1) ≤ x * x :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hAGle : Formalism.FourierDecayAlt.ThreeDimData.AG k r ≤ 4 * (x * x) := by
      rw [hAGv]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ x * x),
      mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ x)]
end Formalism.L2.S.Pv.PeriodG
