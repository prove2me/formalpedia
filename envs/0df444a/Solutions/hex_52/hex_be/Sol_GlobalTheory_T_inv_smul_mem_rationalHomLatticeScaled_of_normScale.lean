-- Prove2me | solution 1 for GlobalTheory.T.inv_smul_mem_rationalHomLatticeScaled_of_normScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:31:20.458613+00:00
-- url     : https://prove2.me/submissions/4e5f062b-176a-45ec-a9fd-d6a361f24e9b

import Mathlib
import Definitions.hex_c1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvSmulMemRationalHomLatticeScaledOfNormScale
import Mathlib
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_7c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvSmulMemRationalHomLatticeScaledOfNormScaleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d5.hex_84.Thm_GlobalTheory_VacRead_rl_div_scale
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (cc : Ideal (𝓞 D.host.K)) (r : D.host.E) (a d : ℕ), cc ≠ ⊥ → GlobalTheory.NormExact.IsScale D cc r → ∀ z ∈ GlobalTheory.InertSign.RL D cc (Formalism.MainNotions.StandardLatticesGL3.stdL D a) (Formalism.MainNotions.StandardLatticesGL3.stdL D d), r⁻¹ • z ∈ GlobalTheory.InertSign.RL D D.host.ccK (GlobalTheory.VacRead.lsB D cc r a) (Formalism.MainNotions.StandardLatticesGL3.stdL D d) := by
  first | exact @GlobalTheory.VacRead.rl_div_scale | exact GlobalTheory.VacRead.rl_div_scale | (intros; apply GlobalTheory.VacRead.rl_div_scale <;> assumption)
end _root_.GlobalTheory.T
