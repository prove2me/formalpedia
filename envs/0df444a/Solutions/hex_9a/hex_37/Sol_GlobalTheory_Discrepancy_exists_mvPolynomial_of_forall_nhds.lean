-- Prove2me | solution 1 for GlobalTheory.Discrepancy.exists_mvPolynomial_of_forall_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:21:08.17263+00:00
-- url     : https://prove2.me/submissions/acf8c93f-1bf0-47f4-8a7d-ad898e098400

import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniCoordinateStrataEtaleChartCotangentStatement
import Definitions.hex_52.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartSingleEquationStatement
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyEqFormOrderSubWeightedCoordOrdersStatement
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyLtAdaptedCoordsIndependentFunctionStatement
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBertiniPolyDiscrepancySncBoundary
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Discrepancy
namespace GlobalTheory.Discrepancy
theorem _root_.solution {X : Type} [TopologicalSpace X] [CompactSpace X]
    {ι : Type} (P : (ι → ℂ) → X → Prop)
    (h : ∀ x₀ : X, ∃ W : Set X, IsOpen W ∧ x₀ ∈ W ∧ ∃ Q : MvPolynomial ι ℂ, Q ≠ 0 ∧
      ∀ c, MvPolynomial.eval c Q ≠ 0 → ∀ x ∈ W, P c x) :
    ∃ Q : MvPolynomial ι ℂ, Q ≠ 0 ∧ ∀ c, MvPolynomial.eval c Q ≠ 0 → ∀ x, P c x := by
  classical
  choose W hW hxW Q hQ hP using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxW x⟩)
  refine ⟨∏ x ∈ t, Q x, Finset.prod_ne_zero_iff.2 fun x _ => hQ x, fun c hc y => ?_⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  rw [map_prod] at hc
  exact hP x c (Finset.prod_ne_zero_iff.1 hc x hx) y hy
end GlobalTheory.Discrepancy
