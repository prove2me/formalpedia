-- Prove2me | solution 1 for GroundTheory.Global.isMulCommutative_gal_fixedField_zpowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:09.240135+00:00
-- url     : https://prove2.me/submissions/9ac1e71a-ef48-4c48-912e-696e28129350

import Mathlib
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Theorems.hex_30.hex_18.Thm_GroundTheory_Global_restrictScalars_mem_zpowers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
omit [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) :
    IsMulCommutative Gal(L/fixedField (Subgroup.zpowers σ)) := ⟨⟨fun a b ↦ by
  apply AlgEquiv.restrictScalars_injective K
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (restrictScalars_mem_zpowers σ a)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (restrictScalars_mem_zpowers σ b)
  have h : ∀ c d : Gal(L/fixedField (Subgroup.zpowers σ)),
      (c * d).restrictScalars K = c.restrictScalars K * d.restrictScalars K :=
    fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl
  rw [h, h, ← hi, ← hj, zpow_mul_comm]⟩⟩
end GroundTheory.Global
