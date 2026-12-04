-- Prove2me | solution 1 for GlobalTheory.LogResCurv.sum_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:08:11.160697+00:00
-- url     : https://prove2.me/submissions/7dcef5e3-0ba5-4c46-be21-4f96b0c0644d

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphic
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResCurv
noncomputable section
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogResCurv
theorem _root_.solution {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, a i ≤ 0) :
    0 ≤ 1 + ∑ i, Real.log (Real.exp 1 - 2 * a i) ∧
    1 + ∑ i, Real.log (Real.exp 1 - 2 * a i) ≤ (1 + m) * Real.log (Real.exp 1 - 2 * ∑ i, a i) := by
  have hs : ∑ i, a i ≤ 0 := Finset.sum_nonpos fun i _ => ha i
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : 1 ≤ Real.log (Real.exp 1 - 2 * ∑ i, a i) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have h2 : ∀ i, Real.log (Real.exp 1 - 2 * a i) ≤ Real.log (Real.exp 1 - 2 * ∑ i, a i) := fun i => by
    have : -a i ≤ ∑ i, -a i := Finset.single_le_sum (f := fun i => -a i) (fun j _ => by linarith [ha j])
      (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at this
    exact Real.log_le_log (by linarith [ha i]) (by linarith)
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ i, Real.log (Real.exp 1 - 2 * a i) :=
    Finset.sum_nonneg fun i _ => Real.log_nonneg (by linarith [ha i])
  constructor <;> linarith
end GlobalTheory.LogResCurv
