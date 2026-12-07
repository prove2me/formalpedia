-- Prove2me | solution 1 for GlobalTheory.LogResInt.onResolution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:36:50.904961+00:00
-- url     : https://prove2.me/submissions/19c01587-da6d-4101-a48f-153c18abb3aa

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeightsStatement
import Definitions.hex_a2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpereStatement
import Definitions.hex_b9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphicStatement
import Definitions.hex_0f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSectionStatement
import Definitions.hex_a3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimitStatement
import Definitions.hex_91.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogResidueChernBoundProjectiveStatement
import Definitions.hex_fc.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionBound
import Theorems.hex_0e.hex_e8.Thm_GlobalTheory_T_boundary_psh_exhaustion_weights
import Theorems.hex_ad.hex_e9.Thm_GlobalTheory_T_chart_sum_integral_le_monge_ampere
import Theorems.hex_56.hex_40.Thm_GlobalTheory_T_log_residue_chern_bound_projective
import Theorems.hex_77.hex_ac.Thm_GlobalTheory_T_measurable_abs_log_norm_section
import Theorems.hex_b5.hex_b6.Thm_GlobalTheory_T_monge_ampere_exhaustion_limit
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_T_psh_pullback_holomorphic
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResInt
namespace GlobalTheory.LogResInt
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y),
    IsProjective B → ∀ (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y)
    (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    (∀ k, 1 ≤ e 0 k → (∃ i : Fin m, 1 ≤ e i.succ k) → RankDropAlong A μ B (W k)) →
    chartSumInt B ((poincarePot α Λ σ c).pullback μ hμ.1) (μ ⁻¹' boundary σ)ᶜ
      (fun y => absLogNorm L s (μ y)) < ∞ := by
  intro d X _ _ _ A m α Λ σ c hset L s hL hs hs1 n Y _ _ _ B hproj μ hμ r W e hsnc hrank
  obtain ⟨w, K, O, hw, hpsh, hbd, hO, hmono, -, hcov, hloc⟩ := GlobalTheory.T.boundary_psh_exhaustion_weights d X A m α Λ σ c hset
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hC, hJ⟩ := GlobalTheory.T.log_residue_chern_bound_projective d X A m α Λ σ c hset L s hL hs hs1 n Y B hproj μ hμ r W e hsnc hrank
    w K hw hpsh hbd
  have hpotX : ∀ R, IsPotential A (α + LocPot.ofFun (w R)) := fun R =>
    isPotentialAdd A _ _ hset.1 (isPotential_ofFun A _ (hw R))
  refine GlobalTheory.T.monge_ampere_exhaustion_limit d X A n Y B μ hμ (poincarePot α Λ σ c) (fun R => α + LocPot.ofFun (w R)) O
    (fun _ => 0) _ _ ((B.n : ℝ≥0∞) * C) hpotX hO hmono ?_ ?_ ?_ ?_ ?_
  · intro R x y hy
    show α.φ x y + w R y = α.φ x y + pFun Λ σ c y / 2 + 0
    rw [hloc R y hy, add_zero]
  · intro y hy
    exact hcov (μ y) hy
  · intro _ _
    exact GlobalTheory.T.measurable_abs_log_norm_section d X A L s hL hs Y μ hμ.1
  · exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hC
  · intro R
    refine (GlobalTheory.T.chart_sum_integral_le_monge_ampere n Y B _ (isPotentialPullback A B μ hμ _ (hpotX R))
      (GlobalTheory.T.psh_pullback_holomorphic d X A n Y B μ hμ _ (hpotX R) (hpsh R)) _ _ (GlobalTheory.T.measurable_abs_log_norm_section d X A L s hL hs Y μ hμ.1)).trans ?_
    gcongr
    exact hJ R
end GlobalTheory.LogResInt
