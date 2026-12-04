-- Prove2me | solution 1 for GlobalTheory.PositionRel.filt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:39:32.550533+00:00
-- url     : https://prove2.me/submissions/d0c0e10c-e98b-48e4-910b-b0eed5bc6c44

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)
namespace GlobalTheory.PositionRel
theorem _root_.solution {m m' : ℕ} (hm : m ≤ m') : filt act N m ≤ filt act N m' := by
  refine iSup_le fun j => ?_
  exact le_iSup (fun j' : Fin (m' + 1) => LinearMap.range (phiN act N j')) ⟨j, by omega⟩
end GlobalTheory.PositionRel
