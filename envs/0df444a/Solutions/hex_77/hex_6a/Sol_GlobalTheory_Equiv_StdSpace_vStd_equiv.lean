-- Prove2me | solution 1 for GlobalTheory.Equiv.StdSpace.vStd_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:21:28.417384+00:00
-- url     : https://prove2.me/submissions/cf7b2e36-411f-40d9-8430-4a821ee8c7ec

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_StandardHermitianSpace
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Theorems.hex_0d.hex_bf.Thm_GlobalTheory_Equiv_StdSpace_vStd_iff_isStdSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Equiv GlobalTheory.Equiv.StdSpace
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Equiv.StdSpace
theorem _root_.solution (D : D7) :
    (∀ i : Fin D.R.m, Formalism.IndefR.FWT.VStd D i ↔ GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace.IsStdSpace (Vc D i)) ∧
      ((∀ i : Fin D.R.m, Formalism.IndefR.FWT.VStd D i) ↔ GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace.VStd D) :=
  ⟨vStd_iff_isStdSpace D, forall_congr' (vStd_iff_isStdSpace D)⟩
end GlobalTheory.Equiv.StdSpace
