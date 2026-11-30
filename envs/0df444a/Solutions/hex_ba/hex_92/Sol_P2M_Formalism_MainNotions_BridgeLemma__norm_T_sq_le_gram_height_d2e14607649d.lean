-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__norm_T_sq_le_gram_height_d2e14607649d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:06.593107+00:00
-- url     : https://prove2.me/submissions/c594529c-326d-4d84-818d-972a0d41436b

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Theorems.hex_a1.hex_75.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_scale_c45d001b3546
import Theorems.hex_fb.hex_ea.Thm_P2M_Formalism_MainNotions_BridgeLemma__norm_T_pos_5991ddfe38a1
import Theorems.hex_5c.hex_ff.Thm_P2M_Formalism_MainNotions_BridgeLemma__scale_pow_le_gram_height_69c1b56b90a1
import Theorems.hex_16.hex_85.Thm_P2M_Formalism_MainNotions_BridgeLemma__norm_T_le_pow_ba8b55eadaf2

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
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 C : ℝ} (h : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (u : D.what₂.Word)
    (hCT : 2 * CT ≤ C ^ 2) (Z : GramM D) : NT D u ^ 2 ≤ HHZ D large₂.sc.b C Z := by
  have hb := one_le_scale D large₂
  have h1 := norm_T_le_pow D large₂ h u
  have h0 := norm_T_pos D u
  calc NT D u ^ 2 ≤ (large₂.sc.b ^ (CT * (D.R.m : ℝ) * D.R.f)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 _
    _ = large₂.sc.b ^ (2 * CT * (D.R.m : ℝ) * D.R.f) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    _ ≤ _ := scale_pow_le_gram_height D large₂ hCT Z
end Formalism.MainNotions.BridgeLemma₂
