-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C6.I.blk_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:19:11.720725+00:00
-- url     : https://prove2.me/submissions/f742cb2d-2192-428f-872d-f5663337616f

import Definitions.hex_02.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PartialDerivativeAlgebra
import Definitions.hex_42.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_InFrameW1EmSEqOne
import Theorems.hex_c8.hex_91.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_inFrame_j
import Theorems.hex_7a.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_padM_emS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory.SiegelWeilFormula.Act.C4 PositivityTheory.SiegelWeilFormula.Act.C5
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
open PositivityTheory.SiegelWeilFormula.Act.C6.I
namespace PositivityTheory.SiegelWeilFormula.Act.C6.I
theorem _root_.solution (g : G2 σ L.Y) : (inFrame d.b (L.j g)).submatrix (emS L) (emS L) = inFrame L.b g := by
  ext a a'
  rw [Matrix.submatrix_apply, inFrame_j, padM_emS]
end PositivityTheory.SiegelWeilFormula.Act.C6.I
