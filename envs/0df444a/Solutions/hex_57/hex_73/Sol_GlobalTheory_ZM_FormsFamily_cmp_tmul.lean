-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.cmp_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:23:02.976071+00:00
-- url     : https://prove2.me/submissions/91c0936e-3cb1-48d6-a449-e05e961ab025

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution (B : Type) [CommRing B] [Algebra R B] (e : ℕ) (b : B) (F : homogeneousSubmodule σ R e) :
    cmp B e (b ⊗ₜ F) = b • map (algebraMap R B) (F : MvPolynomial σ R) := by
  simp [cmp, algebraTensorAlgEquiv_tmul]
end GlobalTheory.ZM.FormsFamily
