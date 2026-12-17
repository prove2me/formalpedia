-- Prove2me | solution 1 for P2M_GlobalTheory_GoodMetric_LinSubst_prod_X_eq_monomial__2b1a167fe166
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:33:16.664186+00:00
-- url     : https://prove2.me/submissions/9949c76e-ffaa-419e-9d78-dea8696ce778

import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric
variable {n : ℕ}
open GlobalTheory.GoodMetric.LinSubst
namespace GlobalTheory.GoodMetric.LinSubst
theorem _root_.solution {ι : Type} [Fintype ι] (f : ι → Fin n × Fin n) :
    (∏ i, X (f i) : MvPolynomial (Fin n × Fin n) ℂ) = monomial (∑ i, Finsupp.single (f i) 1) 1 := by
  rw [monomial_sum_one]
  rfl
end GlobalTheory.GoodMetric.LinSubst
