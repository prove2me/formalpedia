-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.kap_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:15:21.003076+00:00
-- url     : https://prove2.me/submissions/4ddb33fe-39a2-4fd7-ae4e-f87891cc83bb

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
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
theorem _root_.solution (hB : B1b) (γ : PG F) (z w : D.Xs) (v : I) :
    kap ((γ • z : X I) v) ((γ • w : X I) v) = kap ((z : X I) v) ((w : X I) v) := by
  rw [smul_X D, smul_X D]
  exact hB.2.2.2.1 _ _ _
end UpperTheory.Esk.ImaginaryPartBound
