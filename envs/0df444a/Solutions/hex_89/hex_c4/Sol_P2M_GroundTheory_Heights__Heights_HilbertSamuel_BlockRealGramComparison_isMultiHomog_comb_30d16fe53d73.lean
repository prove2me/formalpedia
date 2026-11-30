-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_isMultiHomog_comb_30d16fe53d73
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:24.019841+00:00
-- url     : https://prove2.me/submissions/e1ae31b1-4ffe-4902-8d1e-009572c7034a

import Mathlib
import Definitions.hex_06.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockRealGramComparison
import Definitions.hex_d9.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionSup
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_85.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockRealGramComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockRealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockRealGramComparison
theorem _root_.solution {r : ℕ} (f : Fin r → MRing ι) (a : Fin r → ℂ) {e : K → ℕ}
    (hf : ∀ k, IsMultiHomog (f k) e) :
    IsMultiHomog (∑ k, a k • map (Int.castRingHom ℂ) (f k) : MRingOver ℂ ι) e := by
  classical
  intro m hm
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  exact hf k m (MvPolynomial.support_map_subset _ _ (MvPolynomial.support_smul hk))
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockRealGramComparison
