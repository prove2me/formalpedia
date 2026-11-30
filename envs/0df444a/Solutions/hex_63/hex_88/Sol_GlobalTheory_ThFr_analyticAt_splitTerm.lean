-- Prove2me | solution 1 for GlobalTheory.ThFr.analyticAt_splitTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:48:19.428741+00:00
-- url     : https://prove2.me/submissions/f24428fe-7e08-4c4f-afaa-00acbe937e4d

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_17.hex_89.Thm_GlobalTheory_ThFr_differentiable_prod_gauss
import Theorems.hex_d1.hex_96.Thm_GlobalTheory_ThFr_differentiable_mulVec_col
import Theorems.hex_c2.hex_58.Thm_GlobalTheory_CanTh_differentiableOn_prod_fun
import Theorems.hex_03.hex_2a.Thm_GlobalTheory_CanTh_differentiableOn_thTerm
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.ThFr
theorem _root_.solution {n : ℕ} (a b : Fin n → Fin g → ℝ) (y : Frame X.Ψ r)
    (m : Fin n → Fin g → ℤ) : AnalyticAt ℂ (splitTerm X bas idx a b y m) 0 :=
  SCV.analyticAt_of_differentiableOn (s := Set.univ)
    ((differentiable_prod_gauss _).differentiableOn.mul
      (CanTh.differentiableOn_prod_fun _ fun k _ =>
        CanTh.differentiableOn_thTerm (T := fun _ => tauMat X bas idx y)
          (fun _ _ => differentiableOn_const _)
          (differentiable_mulVec_col _ k).differentiableOn _ _ _)) Filter.univ_mem
end GlobalTheory.ThFr
