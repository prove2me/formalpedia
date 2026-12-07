-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KFP.rot_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:22.687223+00:00
-- url     : https://prove2.me/submissions/79d7a5fc-3dab-405e-b0e7-a74c50b29f4b

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_56.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LocAddOf
import Definitions.hex_83.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LiftExOf
import Definitions.hex_35.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ProdGenMem
import Definitions.hex_61.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_RotVac
import Theorems.hex_ff.hex_6c.Thm_PositivityTheory_SiegelWeilFormula_KFP_cs1
import Theorems.hex_60.hex_5a.Thm_PositivityTheory_SiegelWeilFormula_KFP_sgn_sq
import Theorems.hex_3d.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_sgn_sq
import Theorems.hex_6a.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_sgn_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KFP
theorem _root_.solution (s : ℤˣ) (t : ℝ) (a : ℂ) (ha : a = 1 ∨ a = -1) :
    ((Real.cos t : ℂ) + a * Complex.I * (((s : ℤ) : ℂ) * Real.sin t)) ≠ 0 := by
  intro h0
  have h1 := cs1 t
  have hs := sgn_sq s
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> ring
  have hp : ((Real.cos t : ℂ) + a * Complex.I * (((s : ℤ) : ℂ) * Real.sin t)) *
      ((Real.cos t : ℂ) - a * Complex.I * (((s : ℤ) : ℂ) * Real.sin t)) = 1 := by
    linear_combination h1 + (Real.sin t : ℂ) * Real.sin t * hs -
      ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) * (Real.sin t : ℂ) * Real.sin t * Complex.I_mul_I +
      ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) * (Real.sin t : ℂ) * Real.sin t * Complex.I * Complex.I * ha2 * (-1)
  rw [h0, zero_mul] at hp
  exact zero_ne_one hp
end PositivityTheory.SiegelWeilFormula.KFP
