-- Prove2me | solution 1 for GlobalTheory.BlockIdem.intM_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:41:01.234283+00:00
-- url     : https://prove2.me/submissions/b2eb123e-29cd-4d33-a87a-4a1a6681309a

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_c8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixedParahoricBlockVectorOfIdempotent
import Theorems.hex_29.hex_ce.Thm_GlobalTheory_BlockIdem_bl_apply
import Theorems.hex_04.hex_dc.Thm_GlobalTheory_BlockIdem_dg_bl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_0b.hex_15.Thm_GlobalTheory_StepData_intM_fromBlocks
import Theorems.hex_df.hex_d2.Thm_GlobalTheory_StepData_intM_one
import Theorems.hex_99.hex_d1.Thm_GlobalTheory_StepData_intM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BlockIdem
open ValuativeRel Matrix GlobalTheory.StepData
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r t : ℕ}
namespace GlobalTheory.BlockIdem
theorem _root_.solution {A : GL (Fin r) F} (hA : IntM A.val) : IntM (dg F r t A).val := by
  intro a b
  obtain ⟨a, rfl⟩ := (ee r t).surjective a
  obtain ⟨b, rfl⟩ := (ee r t).surjective b
  have := congrFun (congrFun (dg_bl (t := t) A) a) b
  rw [bl_apply] at this
  rw [this]
  exact intM_fromBlocks.2 ⟨hA, intM_zero, intM_zero, intM_one⟩ a b
end GlobalTheory.BlockIdem
