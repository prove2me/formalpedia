-- Prove2me | solution 1 for GlobalTheory.ThFr.col_flow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:44:33.357267+00:00
-- url     : https://prove2.me/submissions/6631eb38-5831-4ef3-876a-3155d8f1d09d

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_52.hex_c8.Thm_GlobalTheory_ThFr_flowMat_mulVec_eq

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
variable (ξ : Fin r → E)
namespace GlobalTheory.ThFr
theorem _root_.solution (s : X.Ψ → ℂ) (x : Frame X.Ψ r) (τ : X.Ψ) (a : Fin r) :
    FD.col (mat (X.flow ξ s x) τ) a = FD.col (mat x τ) a +
      (-(I * X.c τ * s τ) * hermC τ.1 X.Gm (FD.col (mat x τ) a) (Data.emb τ.1 ξ)) •
        Data.emb τ.1 ξ := flowMat_mulVec_eq X ξ τ (s τ) _
end GlobalTheory.ThFr
