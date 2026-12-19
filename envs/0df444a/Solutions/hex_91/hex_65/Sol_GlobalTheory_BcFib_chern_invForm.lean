-- Prove2me | solution 1 for GlobalTheory.BcFib.chern_invForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T13:24:27.034987+00:00
-- url     : https://prove2.me/submissions/d744d559-d26a-404d-ad0b-d0fcf5a7474e

import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_a6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportionalStatement
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeVandermondeSumStatement
import Definitions.hex_90.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeChernCurveClassStatement
import Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelVandermondeLimitVolume
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_2a.hex_f2.Thm_GlobalTheory_CovTest_bcFl_eq
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_52.hex_c0.Thm_GlobalTheory_RestTest_degFl_neg_pHigh
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory GlobalTheory.BcFib
namespace GlobalTheory.BcFib
theorem _root_.solution {D : D7} (Y : DV.ShimX D.what₂.Tau) (hP : Propor Y) :
    Y.chern (invForm Y.j (fun _ => -(((Y.j : ℝ) - 1) / Y.j))
          (fun _ => -(((Y.N : ℝ) - Y.j - 1) / ((Y.N : ℝ) - Y.j))) *
        curveCl D.what₂.Tau Y.N Y.j) = Y.vol * bcFl Y := by
  have hH : ∀ τ, Y.chern (pHigh Y.j τ 1 * curveCl D.what₂.Tau Y.N Y.j) =
      -Y.chern (pLow Y.j τ 1 * curveCl D.what₂.Tau Y.N Y.j) := by
    intro τ
    have h1 := hP (-pHigh Y.j τ 1 * curveCl D.what₂.Tau Y.N Y.j)
    rw [GlobalTheory.RestTest.degFl_neg_pHigh, ← hP, neg_mul, map_neg] at h1
    linarith
  have e : ∀ τ, Y.chern ((C (-(((Y.j : ℝ) - 1) / Y.j)) * pLow Y.j τ 1 +
      C (-(((Y.N : ℝ) - Y.j - 1) / ((Y.N : ℝ) - Y.j))) * pHigh Y.j τ 1) * curveCl D.what₂.Tau Y.N Y.j) =
      (-(((Y.j : ℝ) - 1) / Y.j) - -(((Y.N : ℝ) - Y.j - 1) / ((Y.N : ℝ) - Y.j))) *
        (Y.vol * degFl D.what₂.Tau Y.N (pLow Y.j τ 1 * curveCl D.what₂.Tau Y.N Y.j)) := by
    intro τ
    rw [add_mul, map_add, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, LinearMap.map_smul,
      LinearMap.map_smul, hH, hP, smul_eq_mul, smul_eq_mul]
    ring
  rw [bcFl_eq, invForm, Finset.sum_mul, map_sum, Finset.sum_congr rfl (fun τ _ => e τ), ← Finset.mul_sum,
    ← Finset.mul_sum, testI]
  ring
end GlobalTheory.BcFib
