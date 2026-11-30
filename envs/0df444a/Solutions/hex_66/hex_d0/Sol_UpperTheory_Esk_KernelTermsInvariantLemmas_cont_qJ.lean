-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.cont_qJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:24:01.299816+00:00
-- url     : https://prove2.me/submissions/c32ec9c1-8e1f-49c1-a90a-674884ed530e

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_c5.hex_bd.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_act_apply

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
theorem _root_.solution (hA : B1a) (hB : B1b) (k : I → ℕ) (g : GL (Fin 2) F) :
    Continuous fun z : X I => qq k z (D.act g z) * D.J k g z := by
  obtain ⟨-, -, -, -, -, -, hj, hq, -⟩ := hB
  obtain ⟨-, -, hs⟩ := hA
  unfold qq Dat.J
  apply Continuous.mul
  · apply continuous_finsetProd
    intro v _
    simp only [act_apply]
    have h1 : Continuous fun z : X I => z v := continuous_apply v
    have h2 : Continuous fun z : X I => D.r v g • z v := (hs (D.r v g)).1.comp h1
    exact (hq (k v)).comp (h1.prodMk h2)
  · apply continuous_finsetProd
    intro v _
    exact (hj (k v) (D.r v g)).comp (continuous_apply v)
end UpperTheory.Esk.KernelTermsInvariantLemmas
