-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.ker_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:50:29.812696+00:00
-- url     : https://prove2.me/submissions/b97a787f-5a33-4bac-b2d3-08ffb834327e

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_b8.hex_5f.Thm_GlobalTheory_ZM_FormsFamily_ev_apply
import Theorems.hex_be.hex_a0.Thm_GlobalTheory_ZM_FormsFamily_eval_eq_zero_of_mem_vanIdeal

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
theorem _root_.solution (d : ℕ) (p : Hh → σ → R) : LinearMap.ker (ev d p) = formsIn (vanIdeal d p) d := by
  ext F
  rw [LinearMap.mem_ker, funext_iff]
  simp only [ev_apply]
  exact ⟨fun h => Ideal.subset_span ⟨F.2, h⟩, fun h => eval_eq_zero_of_mem_vanIdeal h⟩
end GlobalTheory.ZM.FormsFamily
