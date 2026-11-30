-- Prove2me | solution 1 for UpperTheory.Esk.KernelInverseSymmetry.Kap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:28.770473+00:00
-- url     : https://prove2.me/submissions/00813645-5af5-40bf-9fbb-72cc7352f86b

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
import Theorems.hex_9f.hex_08.Thm_UpperTheory_Esk_KernelInverseSymmetry_act_out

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelInverseSymmetry
theorem _root_.solution (hB : B1b) (k : I → ℕ) (δ : PG F) (z w : D.Xs) :
    Kap k (δ • z : D.Xs) (δ • w : D.Xs) = Kap k z w := by
  obtain ⟨-, -, -, hkap, -⟩ := hB
  rw [← act_out, ← act_out]
  unfold Kap
  refine Finset.prod_congr rfl fun v _ => ?_
  show kap (D.r v δ.out • z v) (D.r v δ.out • w v) ^ _ = _
  rw [hkap]
end UpperTheory.Esk.KernelInverseSymmetry
