-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.fixX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:30:45.138023+00:00
-- url     : https://prove2.me/submissions/f94848b6-2395-4b1e-807c-ba9b23a58df2

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_8d.hex_c3.Thm_UpperTheory_Esk_ImaginaryPartBound_fixed_pt
import Theorems.hex_d9.hex_67.Thm_UpperTheory_Esk_ImaginaryPartBound_smul_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (γ : PG F) (hell : D.TotEll γ.out) : ∃ z : D.Xs, γ • z = z := by
  have hfx : ∀ v, ∃ w : P, D.r v γ.out • w = w := by
    intro v
    apply fixed_pt
    have ht : (D.r v γ.out).val.trace = D.σ v γ.out.val.trace := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl
    have hd : (D.r v γ.out).val.det = D.σ v γ.out.val.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]; rfl
    rw [ht, hd]
    exact hell v
  choose w hw using hfx
  refine ⟨w, ?_⟩
  funext v
  exact (smul_X D γ w v).trans (hw v)
end UpperTheory.Esk.ImaginaryPartBound
