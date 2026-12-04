-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_labelComplementCharacter_idempotent_zero_a72ff2442780
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:49.512528+00:00
-- url     : https://prove2.me/submissions/80a5aced-3988-496b-9fa7-fc6a80c42c1c

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
import Definitions.hex_73.hex_04.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeO
import Theorems.hex_60.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_char_2fc1fe4faba6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R) (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ht : THyp H) : labelComplementCharacter H Lb what₂ h ht ⟨e0L H Lb what₂ h ℂ, labelIdempotent_mem_center H Lb what₂ h⟩ = 0 := by
  have h1 : labelComplementCharacter H Lb what₂ h ht ⟨1 - e0L H Lb what₂ h ℂ, one_sub_e0L_mem_center H Lb what₂ h⟩ = 1 :=
    (exists_char _ (one_sub_e0L_mem_center H Lb what₂ h)
      (by rw [sub_mul, mul_sub, mul_sub, labelIdempotent_idem, one_mul, one_mul, mul_one, sub_self, sub_zero])
      (sub_ne_zero.mpr (labelIdempotent_ne_one H Lb what₂ h ht).symm)).choose_spec
  have e : (⟨1 - e0L H Lb what₂ h ℂ, one_sub_e0L_mem_center H Lb what₂ h⟩ :
      Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (ndG H Lb what₂ h)))) = 1 - ⟨_, labelIdempotent_mem_center H Lb what₂ h⟩ := rfl
  rw [e, map_sub, map_one] at h1
  linear_combination -h1
end Formalism.BasicNotions.Examples₂.NZ
