-- Prove2me | solution 1 for GlobalTheory.CasimirBound.finrank_map_add_inf_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:42:51.83516+00:00
-- url     : https://prove2.me/submissions/04ccdf64-2c30-4fc5-a44a-f2b50b6414d5

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_af.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLowerBoundOnStableSubspace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
noncomputable section
open GlobalTheory GlobalTheory.CasimirBound
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
namespace GlobalTheory.CasimirBound
theorem _root_.solution [FiniteDimensional ℂ W] (U : Submodule ℂ W) (f : Module.End ℂ W) :
    Module.finrank ℂ (U.map f) + Module.finrank ℂ (U ⊓ LinearMap.ker f : Submodule ℂ W) =
      Module.finrank ℂ U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype] at h
  exact h
end GlobalTheory.CasimirBound
