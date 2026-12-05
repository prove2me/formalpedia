-- Prove2me | solution 1 for P2M_GlobalTheory_Shares_Low_eval__expand__1bfc61ec9e8e
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:41:57.169925+00:00
-- url     : https://prove2.me/submissions/73c683de-f79c-4756-b269-411cfb6e7aad

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_cb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DomSubsetClosureIsGenFrame
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperpla
import Definitions.hex_fa.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaFormsNotSmallWhereCombinationsVanish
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
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Low
open MvPolynomial Filter
variable {K : Type} [Field K] (σ : K →+* ℂ)
theorem solution {ι : Type} (F : MvPolynomial ι K) (k : ℕ) (y : ι → ℂ) :
    eval₂ σ y (expand k F) = eval₂ σ (fun i => y i ^ k) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
