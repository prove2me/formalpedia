-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.exp_ne_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:30.925148+00:00
-- url     : https://prove2.me/submissions/d6d5a927-e519-4554-9623-3c1c11e00873

import Definitions.hex_c5.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_DegCut
import Definitions.hex_e9.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_ExpNeOfLt
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.AStep
theorem _root_.solution {m n : ℕ} (h : m < n) : Complex.exp ((2 * n - m : ℕ) : ℂ) ≠ Complex.exp (m : ℂ) := by
  intro e
  have e' : Real.exp ((2 * n - m : ℕ) : ℝ) = Real.exp (m : ℝ) := by
    have := congrArg Complex.re e
    rwa [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (m : ℕ), Complex.exp_ofReal_re, Complex.exp_ofReal_re] at this
  have := Real.exp_injective e'
  have h2 : (2 * n - m : ℕ) = m := by exact_mod_cast this
  omega
end PositivityTheory.SiegelWeilFormula.AStep
