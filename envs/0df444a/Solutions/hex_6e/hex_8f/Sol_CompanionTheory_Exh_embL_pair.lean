-- Prove2me | solution 1 for CompanionTheory.Exh.embL_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:44.511301+00:00
-- url     : https://prove2.me/submissions/48624f0d-12ba-4fa4-9232-66e1f3510bf9

import Definitions.hex_b8.hex_62.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_CuspEmbP
import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetSubLeftOfAdmissibleStatement
import Definitions.hex_f4.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExhUnipRadOne_e9c494e0d52b1fb0
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_32.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetOfInducedFiltrationStatement
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InducedCellSemisimplificationStatement
import Definitions.hex_b7.hex_28.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_IrreducibleAdmissibleGL
import Theorems.hex_82.hex_9d.Thm_CompanionTheory_Exh_embL_of_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
theorem _root_.solution {x : IrrGL k} {y : Fin 2 → IrrGL k} {hd : ∑ a, (y a).1 = x.1}
    {f : x.rep.IntertwiningMap (prodIrr y hd)} (hf : Function.Injective f) : EmbL x [y 0, y 1] :=
  embL_of_eq (l := [y 0, y 1]) (y := y) (funext fun i => by fin_cases i <;> rfl) hd f hf
end CompanionTheory.Exh
