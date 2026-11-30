-- Prove2me | solution 1 for PI.LocHerm.Glue.existsIntegralMultiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:25.917615+00:00
-- url     : https://prove2.me/submissions/fb5fc72f-0217-4a1c-8c2c-862046602efc

import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
import Definitions.hex_f7.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_ExistsIntegralMultiple
import Theorems.hex_ba.hex_c9.Thm_PI_LocHerm_Glue_scale_E
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_e6.Thm_PI_LocHerm_SlopeTestRemainingChoices_algebraMap_mem_O
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.Glue
namespace PI.LocHerm.Glue
theorem _root_.solution : Scale := by
  intro F _ _ _ E _ _ _ _ M _ V _ _ S w hw
  have key : ∀ (r : 𝒪[F]) (v : V), v ∈ S → algebraMap F E r • v ∈ S := by
    intro r v hv
    have : (⟨algebraMap F E r, SlopeTestRemainingChoices.algebraMap_mem_O M.L r⟩ : M.L.O) • v ∈ S := S.smul_mem _ hv
    exact this
  induction hw using Submodule.span_induction with
  | mem x hx => exact ⟨1, by simp, by simpa using hx⟩
  | zero => exact ⟨1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr0, hr⟩ := hx
    obtain ⟨s, hs0, hs⟩ := hy
    obtain ⟨t, ht⟩ : ∃ t : 𝒪[F], (t : F) = (r : F) * (s : F) := ⟨r * s, rfl⟩
    refine ⟨t, by rw [ht]; exact mul_ne_zero hr0 hs0, ?_⟩
    have e : algebraMap F E t • (x + y) =
        algebraMap F E s • (algebraMap F E r • x) + algebraMap F E r • (algebraMap F E s • y) := by
      rw [ht, smul_add, smul_smul, smul_smul, map_mul, mul_comm (algebraMap F E s)]
    rw [e]
    exact S.add_mem (key s _ hr) (key r _ hs)
  | smul a x _ hx =>
    obtain ⟨r, hr0, hr⟩ := hx
    obtain ⟨s, hs0, hs⟩ := scale_E M.L a
    obtain ⟨t, ht⟩ : ∃ t : 𝒪[F], (t : F) = (s : F) * (r : F) := ⟨s * r, rfl⟩
    refine ⟨t, by rw [ht]; exact mul_ne_zero hs0 hr0, ?_⟩
    have e : algebraMap F E t • (a • x) =
        (⟨algebraMap F E s * a, hs⟩ : M.L.O) • (algebraMap F E r • x) := by
      change _ = (algebraMap F E s * a) • (algebraMap F E r • x)
      rw [ht, smul_smul, smul_smul, map_mul]
      ring_nf
    rw [e]
    exact S.smul_mem _ hr
end PI.LocHerm.Glue
