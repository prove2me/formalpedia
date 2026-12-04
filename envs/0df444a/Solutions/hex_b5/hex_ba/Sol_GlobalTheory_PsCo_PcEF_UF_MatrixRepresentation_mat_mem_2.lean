-- Prove2me | solution 2 for GlobalTheory.PsCo.PcEF.UF.MatrixRepresentation.mat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:38.667481+00:00
-- url     : https://prove2.me/submissions/e159c579-3cf2-4990-a174-877d143aa550

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleSubTop
import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Definitions.hex_f2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFinitenessOfReproducingPolynomialAveragin
import Theorems.hex_76.hex_61.Thm_GlobalTheory_PsCo_PcEF_UF_MatrixRepresentation_range_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.UF GlobalTheory.PsCo.PcEF.UF.MatrixRepresentation
variable {n : ℕ} (ε : Fin n → Bool) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
namespace GlobalTheory.PsCo.PcEF.UF.MatrixRepresentation
theorem _root_.solution (g : Formalism.REAL.UJ ε) : mat ε g ∈ Formalism.MainNotions.S.UJset ε := range_mat ε ▸ ⟨g, rfl⟩
end GlobalTheory.PsCo.PcEF.UF.MatrixRepresentation
