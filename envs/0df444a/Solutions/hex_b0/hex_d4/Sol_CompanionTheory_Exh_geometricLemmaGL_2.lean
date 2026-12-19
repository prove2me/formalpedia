-- Prove2me | solution 2 for CompanionTheory.Exh.geometricLemmaGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:43:02.329199+00:00
-- url     : https://prove2.me/submissions/34008899-d6f2-46e3-ab4a-10e887c35867

import Definitions.hex_b8.hex_62.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_CuspEmbP
import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetSubLeftOfAdmissibleStatement
import Definitions.hex_f4.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExhUnipRadOne_e9c494e0d52b1fb0
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_32.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetOfInducedFiltrationStatement
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplificationStatement
import Definitions.hex_b7.hex_28.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_IrreducibleAdmissibleGL
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_T_induced_cell_semisimplification
import Theorems.hex_cb.hex_ae.Thm_GlobalTheory_T_jacquet_of_induced_filtration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open CompanionTheory CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.Exh
theorem _root_.solution : GlobalTheory.Published.GeometricLemma :=
  fun k _ _ _ _ => ⟨GlobalTheory.T.jacquet_of_induced_filtration k, GlobalTheory.T.induced_cell_semisimplification k⟩
end CompanionTheory.Exh
