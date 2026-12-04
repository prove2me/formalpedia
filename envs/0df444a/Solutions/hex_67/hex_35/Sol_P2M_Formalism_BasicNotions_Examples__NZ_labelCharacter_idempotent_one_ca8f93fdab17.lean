-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_labelCharacter_idempotent_one_ca8f93fdab17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:49:15.700651+00:00
-- url     : https://prove2.me/submissions/599c9046-b05e-43a6-8d61-4334ff2a8c9a

import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable {H} (Lb : Lbl H)
variable (H) (what₂ : Rows.Data R) (h : NHyp H what₂)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ht : THyp H) : omL H Lb what₂ h ht ⟨_, labelIdempotent_mem_center H Lb what₂ h⟩ = 1 :=
  (exists_char _ (labelIdempotent_mem_center H Lb what₂ h) (labelIdempotent_idem H Lb what₂ h ℂ) (labelIdempotent_ne_zero H Lb what₂ h ℂ ht)).choose_spec
end Formalism.BasicNotions.Examples₂.NZ
