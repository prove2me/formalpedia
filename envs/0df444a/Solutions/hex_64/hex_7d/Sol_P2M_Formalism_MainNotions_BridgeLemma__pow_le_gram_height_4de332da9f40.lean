-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__pow_le_gram_height_4de332da9f40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:17.91431+00:00
-- url     : https://prove2.me/submissions/c0b6661f-6d53-4119-b12b-530e378ac167

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Theorems.hex_a1.hex_75.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_scale_c45d001b3546
import Theorems.hex_4d.hex_6e.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_size_generic_d3f0b61e15bf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (C : ℝ) (Z : GramM D) :
    large₂.sc.b ^ (C ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) ≤ HHZ D large₂.sc.b C Z := by
  have hb := one_le_scale D large₂
  have hs := one_le_gram_size_generic D large₂ C Z
  unfold HHZ
  rw [← Real.rpow_mul (by linarith)]
  have h1 : C * (D.R.m : ℝ) ^ 2 * D.R.f * (C * (D.R.m : ℝ)) = C ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f := by ring
  rw [h1]
  have h2 : (0 : ℝ) < large₂.sc.b ^ (C ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : (1 : ℝ) ≤ sizeZ D large₂.sc.b C Z ^ 4 := one_le_pow₀ hs
  nlinarith
end Formalism.MainNotions.BridgeLemma₂
