-- Prove2me | solution 1 for GlobalTheory.HolFrameLift.differentiableOn_mix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:05.665453+00:00
-- url     : https://prove2.me/submissions/42a007ee-0b57-41ea-926f-319be624a7c7

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_f4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendsto
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinates
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_HolFrameLift_det_mixRow_ne_zero
import Theorems.hex_61.hex_4f.Thm_GlobalTheory_HolFrameLift_differentiableOn_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolFrameLift
open ReciprocityTheory.ChartRestriction.G.FD
variable {r : ℕ} (p : Fin r → Prop) [DecidablePred p]
variable {A P : Matrix (Fin r) (Fin r) ℂ}
theorem solution {B : Set ℂ} {A : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hA : ∀ w ∈ B, (A w).det ≠ 0) (hQ : ∀ w ∈ B, (mixCol p (A w) P).det ≠ 0)
    (hc : ∀ a, p a → ∀ k, DifferentiableOn ℂ (fun w => A w k a) B)
    (hr : ∀ a, ¬ p a → ∀ k, DifferentiableOn ℂ (fun w => (A w)⁻¹ a k) B) (i j : Fin r) :
    DifferentiableOn ℂ (fun w => (mixCol p (A w) P * (mixRow p (A w) P)⁻¹) i j) B := by
  have hQd : ∀ k l, DifferentiableOn ℂ (fun w => mixCol p (A w) P k l) B := by
    intro k l
    by_cases hl : p l
    · simp only [mixCol, Matrix.of_apply, if_pos hl]
      exact hc l hl k
    · simp only [mixCol, Matrix.of_apply, if_neg hl]
      exact differentiableOn_const _
  have hRd : ∀ k l, DifferentiableOn ℂ (fun w => mixRow p (A w) P k l) B := by
    intro k l
    by_cases hk : p k
    · simp only [mixRow, Matrix.of_apply, if_pos hk]
      exact differentiableOn_const _
    · simp only [mixRow, Matrix.of_apply, if_neg hk, Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun m _ => (hr k hk m).mul (hQd m l)
  have hRi := differentiableOn_inv (M := fun w => mixRow p (A w) P) hRd
    (fun w hw => det_mixRow_ne_zero p (hA w hw) (hQ w hw))
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun m _ => (hQd i m).mul (hRi m j)
