-- Prove2me | solution 1 for SquareMaximality.labeledMultigraphCofactorInput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:30:25.045338+00:00
-- url     : https://prove2.me/submissions/b33e334a-0e66-4676-859b-4fbb13f2ca28

import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Theorems.hex_0c.hex_99.Thm_SquareMaximality_Multigraph_LabeledMultigraph_maximalMinor_kirchhoffReducedIncidence_sq
import Theorems.hex_f7.hex_39.Thm_SquareMaximality_Multigraph_LabeledMultigraph_sum_spanningTreeIndicators_eq_count
import Theorems.hex_14.hex_c3.Thm_SquareMaximality_GramCauchyBinet_det_gram_eq_sum_sq_maximalMinors
import Theorems.hex_26.hex_1c.Thm_SquareMaximality_Multigraph_LabeledMultigraph_kirchhoffReducedIncidence_mul_transpose


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open scoped BigOperators Matrix
universe uV uE
namespace SquareMaximality
theorem _root_.solution :
    LabeledMultigraphCofactorInput.{uV, uE} := by
  intro V E _hV hdecV hfiniteE G root
  letI : Fintype E := Fintype.ofFinite E
  letI : DecidableEq E := Classical.decEq E
  letI (F : Finset E) : Decidable (G.IsSpanningTree F) :=
    Classical.propDecidable _
  let B := G.kirchhoffReducedIncidence root
  calc
    (G.spanningTreeCount : ℤ) =
        ∑ F ∈ Finset.univ.powersetCard
            (Fintype.card (Multigraph.LabeledMultigraph.AwayFrom root)),
          if G.IsSpanningTree F then (1 : ℤ) else 0 :=
      (G.sum_spanningTreeIndicators_eq_count root).symm
    _ = ∑ F ∈ Finset.univ.powersetCard
            (Fintype.card (Multigraph.LabeledMultigraph.AwayFrom root)),
          GramCauchyBinet.maximalMinor B F ^ 2 := by
      apply Finset.sum_congr rfl
      intro F hF
      symm
      apply G.maximalMinor_kirchhoffReducedIncidence_sq root F
      exact (Finset.mem_powersetCard.mp hF).2
    _ = Matrix.det (B * Bᵀ) :=
      (GramCauchyBinet.det_gram_eq_sum_sq_maximalMinors B).symm
    _ = Matrix.det (G.reducedLaplacian ℤ root) := by
      rw [G.kirchhoffReducedIncidence_mul_transpose]
end SquareMaximality
