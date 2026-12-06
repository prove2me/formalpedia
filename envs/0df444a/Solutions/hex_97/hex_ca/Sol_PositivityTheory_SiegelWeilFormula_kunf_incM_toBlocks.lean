-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kunf.incM_toBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:23.136739+00:00
-- url     : https://prove2.me/submissions/f1667d18-c64d-4c86-ab41-22c7b4b02b80

import Definitions.hex_72.hex_6d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MatrixOfUnipotentFrame
import Definitions.hex_54.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_CellsSub
import Definitions.hex_08.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MemStabiliserIffFrameLowerBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E} {nb : nA σ Y b → G2 σ Y}
namespace PositivityTheory.SiegelWeilFormula.kunf
theorem _root_.solution {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} :
    incM F M = Matrix.fromBlocks (incM F M.toBlocks₁₁) (incM F M.toBlocks₁₂) (incM F M.toBlocks₂₁)
      (incM F M.toBlocks₂₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  ext (i | i) (j | j) <;> rfl
end PositivityTheory.SiegelWeilFormula.kunf
