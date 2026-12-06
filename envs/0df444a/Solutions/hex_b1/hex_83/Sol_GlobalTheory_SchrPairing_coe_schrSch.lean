-- Prove2me | solution 1 for GlobalTheory.SchrPairing.coe_schrSch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:09:32.605956+00:00
-- url     : https://prove2.me/submissions/9fb2529f-663a-45e9-b9ed-da4608bbdff4

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBound
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Theorems.hex_0b.hex_b0.Thm_GlobalTheory_SchrPairing_pairR_apply
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_2b.hex_d6.Thm_GlobalTheory_LinPhaseSeminorm_hasTemperateGrowth_phase
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_PhaseLipschitz_hasTemperateGrowth_phase
import Theorems.hex_33.hex_8d.Thm_GlobalTheory_Published_Metaplectic_eChar_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.SchrPairing
theorem _root_.solution {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (w : V × V) (f : 𝓢(V, ℂ)) :
    ⇑(schrSch hP w f) = GlobalTheory.ArchUniq.schrF P w ⇑f := by
  funext y
  rw [schrSch, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (GlobalTheory.PhaseLipschitz.hasTemperateGrowth_phase _ _),
    SchwartzMap.compSubConstCLM_apply, smul_eq_mul, GlobalTheory.ArchUniq.schrF, GlobalTheory.Published.Metaplectic.eChar_apply,
    sub_neg_eq_add, ContinuousLinearMap.neg_apply, pairR_apply]
  congr 1
  congr 1
  push_cast
  ring
end GlobalTheory.SchrPairing
