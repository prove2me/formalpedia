-- Prove2me | solution 1 for GlobalTheory.BcUnique.DensPull.rho_dz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:40:23.157767+00:00
-- url     : https://prove2.me/submissions/0ef51074-ffcb-4405-a906-9a1778dc7381

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Definitions.hex_ff.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStandardVolumeFormProduct
import Theorems.hex_a3.hex_93.Thm_GlobalTheory_BcUnique_DensPull_pull_headIn_dz
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_LocFub_TopDens_pull_headL_dz
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.DensPull
open GlobalTheory.LocFub GlobalTheory.LocFub.TopDens
namespace GlobalTheory.BcUnique.DensPull
theorem _root_.solution : rho (dz 0) = dz 0 ∧ rho (dzb 0) = dzb 0 ∧ rho (dz (Fin.last 1)) = 0 ∧ rho (dzb (Fin.last 1)) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := pull_headIn_dz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rho, AlgHom.comp_apply, h1, (pull_headL_dz _).1]; rfl
  · rw [rho, AlgHom.comp_apply, h2, (pull_headL_dz _).2]; rfl
  · rw [rho, AlgHom.comp_apply, h3, map_zero]
  · rw [rho, AlgHom.comp_apply, h4, map_zero]
end GlobalTheory.BcUnique.DensPull
