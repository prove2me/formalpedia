-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Inhab.hasLevelSetting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:30.09848+00:00
-- url     : https://prove2.me/submissions/954e719c-e521-4627-b6e5-5dca2eaa142e

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKInvOfTriv
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOkEig
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Theorems.hex_c6.hex_37.Thm_GlobalTheory_ExpFrame_Inhab_exists_over
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_ExpFrame_GLInhab_grp_oneVec
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_ExpFrame_GLInhab_oneVec_ne_zero
import Theorems.hex_e9.hex_28.Thm_GlobalTheory_ExpFrame_HeckeMod_hecke_module
import Theorems.hex_c0.hex_7f.Thm_GlobalTheory_ExpFrame_levelMap_exists
import Theorems.hex_ac.hex_03.Thm_GlobalTheory_HilbertRecip_exists_over
import Theorems.hex_01.hex_03.Thm_GlobalTheory_InfAdeleCM_exists_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.L2.DIV Formalism.ConjugateSelfDual Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory.ExpFrame.GLInhab (oneVec oneVec_ne_zero grp_oneVec one_mem_dualWeyl)
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Inhab
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.ExpFrame.Inhab
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (F : Frame l ι N) (hF : F.Ok) (lam : ι → ℕ → ℕ)
    (θ : F.I → PadicAlgCl l) (hθ : ∀ i, ‖θ i‖ ≤ 1) : HasLevelSetting l F lam θ := by
  obtain ⟨jK, hJ⟩ := levelMap_exists l ι N F lam
  obtain ⟨i1, i2, hH⟩ := HeckeMod.hecke_module l ι N F lam jK hF hJ (NablaT F.O N lam)
  obtain ⟨m, hm, hO⟩ := exists_over l F hF θ hθ
  exact ⟨jK, i1, i2, m, hm, hJ, hH, hO⟩
end GlobalTheory.ExpFrame.Inhab
