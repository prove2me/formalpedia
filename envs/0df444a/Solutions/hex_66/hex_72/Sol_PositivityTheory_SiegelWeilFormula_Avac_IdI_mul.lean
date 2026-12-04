-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.IdI.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:17:53.690026+00:00
-- url     : https://prove2.me/submissions/a4bcefcb-9569-422e-8b5e-092e48ef8418

import Definitions.hex_e7.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IsParOfFrame
import Definitions.hex_6b.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_EmEqInr
import Theorems.hex_8d.hex_87.Thm_PositivityTheory_SiegelWeilFormula_Avac_mul_col_one
import Theorems.hex_69.hex_78.Thm_PositivityTheory_SiegelWeilFormula_Avac_mul_row_one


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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.Doubling (absE)
variable {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Semiring R]
namespace PositivityTheory.SiegelWeilFormula.Avac
namespace IdI
theorem _root_.solution {S : Set ι} {H H' : Matrix ι ι R} (h : IdI S H) (h' : IdI S H') : IdI S (H * H') := by
  intro u hu v
  refine ⟨?_, ?_⟩
  · rw [mul_row_one (fun v => (h u hu v).1)]; exact (h' u hu v).1
  · rw [mul_col_one (fun v => (h' u hu v).2)]; exact (h u hu v).2
end IdI
end PositivityTheory.SiegelWeilFormula.Avac
