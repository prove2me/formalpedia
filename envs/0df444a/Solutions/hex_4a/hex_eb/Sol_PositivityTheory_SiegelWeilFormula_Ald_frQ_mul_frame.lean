-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.frQ_mul_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:58:02.147659+00:00
-- url     : https://prove2.me/submissions/3f3fba91-5776-42aa-ac94-5c551e77f61e

import Definitions.hex_63.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartFacts
import Definitions.hex_7d.hex_98.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_UnitaryConjIff
import Definitions.hex_ad.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartA
import Theorems.hex_7f.hex_55.Thm_PositivityTheory_SiegelWeilFormula_Ald_incM_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution {m k : ℕ} (c : GL (Fin k ⊕ Fin k) E) (w : Matrix (Fin m) (Fin k ⊕ Fin k) (AE F E)) :
    frQ c w * (incM F c.1)ᵀ = w := by
  rw [frQ, Matrix.mul_assoc, ← Matrix.transpose_mul, incM_mul_inv, Matrix.transpose_one, Matrix.mul_one]
end PositivityTheory.SiegelWeilFormula.Ald
