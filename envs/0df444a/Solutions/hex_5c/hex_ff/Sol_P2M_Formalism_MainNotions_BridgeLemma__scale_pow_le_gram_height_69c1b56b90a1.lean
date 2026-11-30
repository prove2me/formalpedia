-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__scale_pow_le_gram_height_69c1b56b90a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:27:14.25054+00:00
-- url     : https://prove2.me/submissions/b94218f8-06fa-43f7-bba2-a5bf9c02dfa2

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Theorems.hex_a1.hex_75.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_scale_c45d001b3546
import Theorems.hex_64.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__pow_le_gram_height_4de332da9f40
import Theorems.hex_bb.hex_bc.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_m_alt_5eb48a47d648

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
theorem _root_.solution {C K : ℝ} (hK : K ≤ C ^ 2) (Z : GramM D) :
    large₂.sc.b ^ (K * (D.R.m : ℝ) * D.R.f) ≤ HHZ D large₂.sc.b C Z := by
  refine le_trans ?_ (pow_le_gram_height D large₂ C Z)
  refine Real.rpow_le_rpow_of_exponent_le (one_le_scale D large₂) ?_
  have hm := one_le_m_alt D
  have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have h1 : (D.R.m : ℝ) ≤ (D.R.m : ℝ) ^ 3 := by nlinarith [mul_self_nonneg ((D.R.m : ℝ) - 1), mul_nonneg (by linarith : (0:ℝ) ≤ (D.R.m:ℝ)) (by nlinarith : (0:ℝ) ≤ (D.R.m:ℝ)^2 - 1)]
  calc K * (D.R.m : ℝ) * D.R.f ≤ C ^ 2 * (D.R.m : ℝ) * D.R.f := by gcongr
    _ ≤ C ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f := by gcongr
end Formalism.MainNotions.BridgeLemma₂
