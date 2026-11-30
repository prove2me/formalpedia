-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.norm_qJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:14:06.706894+00:00
-- url     : https://prove2.me/submissions/3c08b28b-a449-484a-9acc-9ef07ec45ef7

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix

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
theorem _root_.solution (hB : B1b) (k : I → ℕ) (hk : ∀ v, 1 ≤ k v) (g : GL (Fin 2) F) (z w : X I) :
    ‖qq k z (D.act g w) * D.J k g w‖ * nrm k z = cst k * Kap k z (D.act g w) * nrm k w := by
  unfold qq Dat.J nrm Kap cst
  rw [norm_mul, norm_prod, norm_prod]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h6 := hB.2.2.2.2.2.1 (k v) (z v) (D.act g w v) (hk v)
  have h5 := hB.2.2.2.2.1 (k v) (D.r v g) (w v)
  calc ‖q1 (k v) (z v) (D.act g w v)‖ * ‖j1 (k v) (D.r v g) (w v)‖ * |(z v).1.im| ^ ((k v : ℝ) / 2)
        = (‖q1 (k v) (z v) (D.act g w v)‖ * |(z v).1.im| ^ ((k v : ℝ) / 2)) * ‖j1 (k v) (D.r v g) (w v)‖ := by ring
    _ = ((k v : ℝ) - 1) / (4 * Real.pi) * kap (z v) (D.act g w v) ^ ((k v : ℝ) / 2) *
          (‖j1 (k v) (D.r v g) (w v)‖ * |(D.act g w v).1.im| ^ ((k v : ℝ) / 2)) := by rw [h6]; ring
    _ = _ := by congr 1
end UpperTheory.Esk.KernelLevelTransform
