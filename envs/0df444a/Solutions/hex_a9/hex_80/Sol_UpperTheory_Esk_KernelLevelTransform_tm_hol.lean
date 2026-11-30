-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.tm_hol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:26:57.962237+00:00
-- url     : https://prove2.me/submissions/09de805f-ae15-44d3-919d-a5211800bb05

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_82.hex_77.Thm_UpperTheory_Esk_KernelLevelTransform_qq_update

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hB : B1b) (k : I → ℕ) (ω : D.Om) (w : X I) (x : Gf) (g : GL (Fin 2) F) (z : X I) (v : I) :
    Hol1 fun t => tm D k ω w (Function.update z v t, x) g := by
  have e1 : ∀ s : P, tm D k ω w (Function.update z v s, x) g =
      (D.ee ((D.rep ω)⁻¹ * (D.j g)⁻¹ * x) * (∏ u ∈ Finset.univ.erase v, q1 (k u) (z u) (D.act g w u)) * D.J k g w) *
        q1 (k v) s (D.act g w v) := by
    intro s
    unfold tm
    dsimp only
    rw [qq_update]
    ring
  have e : ext1 (fun t => tm D k ω w (Function.update z v t, x) g) = fun t =>
      (D.ee ((D.rep ω)⁻¹ * (D.j g)⁻¹ * x) * (∏ u ∈ Finset.univ.erase v, q1 (k u) (z u) (D.act g w u)) * D.J k g w) *
        ext1 (fun s => q1 (k v) s (D.act g w v)) t := by
    funext t
    unfold ext1
    split_ifs with ht
    · exact e1 _
    · rw [mul_zero]
  unfold Hol1
  rw [e]
  exact (hB.2.2.2.2.2.2.2.2 (k v) (D.act g w v)).const_mul _
end UpperTheory.Esk.KernelLevelTransform
