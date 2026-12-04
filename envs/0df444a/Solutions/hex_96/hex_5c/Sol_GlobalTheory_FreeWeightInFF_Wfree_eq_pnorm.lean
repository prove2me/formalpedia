-- Prove2me | solution 1 for GlobalTheory.FreeWeightInFF.Wfree_eq_pnorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:18:47.548991+00:00
-- url     : https://prove2.me/submissions/b7217d70-1af9-426e-9e2f-bea9dcb3f490

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_7c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SquareIntegrableSingularMetricOrderOne
import Theorems.hex_66.hex_dc.Thm_GlobalTheory_FreeWeightInFF_Wfree_of_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4d.hex_de.Thm_GlobalTheory_Up_phla_add_nsmul
import Theorems.hex_e7.hex_3c.Thm_GlobalTheory_Up_pnorm_sq_eq_exp
import Theorems.hex_51.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_phla_add_nsmul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FreeWeightInFF
open Filter GlobalTheory.Up GlobalTheory.Up.DivInFFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r)
namespace GlobalTheory.FreeWeightInFF
theorem _root_.solution (n : ℕ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    Wfree Xa Fl G n x = ENNReal.ofReal (Real.exp (-phla X (G + n • Xa.L) x)) *
      ENNReal.ofReal (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ (-(1 / 2 : ℝ)) *
      ENNReal.ofReal (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ (-((n : ℝ) - 1 / 2)) := by
  have hw : ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 = Real.exp (-phla X Xa.L x) * ∑ k, ‖Xa.w k x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => GlobalTheory.Up.pnorm_sq_eq_exp hx Xa.L (Xa.w k)
  have hs : ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 = Real.exp (-phla X Xa.L x) * ∑ k, ‖Fl.s k x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => GlobalTheory.Up.pnorm_sq_eq_exp hx Xa.L (Fl.s k)
  have he : Real.exp (-phla X (G + n • Xa.L) x) =
      Real.exp (-phla X G x) * Real.exp (-phla X Xa.L x) ^ n := by
    rw [GlobalTheory.Up.phla_add_nsmul hx, neg_add, Real.exp_add, ← Real.exp_nat_mul, mul_neg]
  have hc0 : ENNReal.ofReal (Real.exp (-phla X Xa.L x)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have key : ENNReal.ofReal (Real.exp (-phla X Xa.L x)) ^ n *
      (ENNReal.ofReal (Real.exp (-phla X Xa.L x)) ^ (-(1 / 2 : ℝ)) *
        ENNReal.ofReal (Real.exp (-phla X Xa.L x)) ^ (-((n : ℝ) - 1 / 2))) = 1 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ hc0 ENNReal.ofReal_ne_top,
      ← ENNReal.rpow_add _ _ hc0 ENNReal.ofReal_ne_top]
    convert ENNReal.rpow_zero using 2
    ring
  rw [Wfree_of_mem Xa Fl G n hx, hw, hs, he, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (Real.exp_pos _).le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  generalize ENNReal.ofReal (Real.exp (-phla X Xa.L x)) = c at key ⊢
  generalize ENNReal.ofReal (Real.exp (-phla X G x)) = a
  generalize ENNReal.ofReal (∑ k, ‖Xa.w k x‖ ^ 2) = A
  generalize ENNReal.ofReal (∑ k, ‖Fl.s k x‖ ^ 2) = B
  calc a * A ^ (-(1 / 2 : ℝ)) * B ^ (-((n : ℝ) - 1 / 2))
      = a * A ^ (-(1 / 2 : ℝ)) * B ^ (-((n : ℝ) - 1 / 2)) *
        (c ^ n * (c ^ (-(1 / 2 : ℝ)) * c ^ (-((n : ℝ) - 1 / 2)))) := by rw [key, mul_one]
    _ = _ := by ring
end GlobalTheory.FreeWeightInFF
