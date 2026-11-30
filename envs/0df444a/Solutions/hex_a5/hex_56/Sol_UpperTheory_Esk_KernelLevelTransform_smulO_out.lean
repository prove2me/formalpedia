-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.smulO_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:14:30.815821+00:00
-- url     : https://prove2.me/submissions/91d0b0f8-9e63-4672-a661-485ade223f40

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_0c.hex_6d.Thm_UpperTheory_Esk_Dat_mk_smulO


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
theorem _root_.solution (γ : PG F) (ω : D.Om) : γ • ω = ((D.j γ.out * D.rep ω : Gf) : Gf ⧸ D.H) := by
  have h1 := D.mk_smulO γ.out (D.rep ω)
  rw [QuotientGroup.out_eq'] at h1
  rw [← h1]
  congr 1
  exact (QuotientGroup.out_eq' ω).symm
end UpperTheory.Esk.KernelLevelTransform
