-- Prove2me | solution 1 for GlobalTheory.HeckeFin.continuous_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:38:09.96263+00:00
-- url     : https://prove2.me/submissions/78622c9e-1677-49d4-971a-f448bd821712

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_d2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharFiniteOrderUnitIdele
import Theorems.hex_6a.hex_a5.Thm_GlobalTheory_HeckeFin_continuous_norm_val
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFin
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.HeckeFin
theorem _root_.solution (χ : HChar L) (c : ℝ) : Continuous (twist χ c) :=
  Circle.exp.continuous.comp (continuous_const.mul ((continuous_norm_val χ).log (norm_ne χ)))
end GlobalTheory.HeckeFin
