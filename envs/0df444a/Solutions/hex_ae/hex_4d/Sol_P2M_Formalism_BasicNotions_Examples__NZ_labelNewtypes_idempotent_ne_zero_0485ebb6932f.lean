-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_labelNewtypes_idempotent_ne_zero_0485ebb6932f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:52.955486+00:00
-- url     : https://prove2.me/submissions/1d47f412-9cd7-4419-a666-90cb74ec5c89

import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Theorems.hex_6d.hex_cb.Thm_P2M_Formalism_BasicNotions_Examples__NZ_labelNewtypes_idempotent_eq_05044a764aa9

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
theorem _root_.solution (ht htm) : (ntypesL H Lb what₂ h ht htm).e0 ≠ 0 := by
  rw [labelNewtypes_idempotent_eq]; exact labelIdempotent_ne_zero H Lb what₂ h ℂ ht
end Formalism.BasicNotions.Examples₂.NZ
