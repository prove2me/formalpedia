-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.ev_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:23:07.370513+00:00
-- url     : https://prove2.me/submissions/eef5bcaf-fee7-4585-ace9-47b69c92f195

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
theorem _root_.solution (d : ℕ) (p : Hh → σ → R) (F : homogeneousSubmodule σ R d) (h : Hh) :
    ev d p F h = eval (p h) (F : MvPolynomial σ R) := by
  simp [ev, coe_aeval_eq_eval]
end GlobalTheory.ZM.FormsFamily
