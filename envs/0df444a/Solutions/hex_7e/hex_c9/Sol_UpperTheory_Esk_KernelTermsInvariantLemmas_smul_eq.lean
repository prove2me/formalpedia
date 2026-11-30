-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:18:18.996268+00:00
-- url     : https://prove2.me/submissions/675f0d73-050d-4239-a241-668dcf1e5b1f

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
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
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (γ : PG F) (y : D.Om) : γ • y = ((D.j γ.out * D.rep y : Gf) : Gf ⧸ D.H) := by
  have h1 : ((γ.out : GL (Fin 2) F) : PG F) = γ := QuotientGroup.out_eq' γ
  have h2 := D.mk_smulO γ.out (D.rep y)
  rw [h1] at h2
  refine Eq.trans ?_ h2
  exact congrArg (fun w : D.Om => γ • w) (QuotientGroup.out_eq' y).symm
end UpperTheory.Esk.KernelTermsInvariantLemmas
