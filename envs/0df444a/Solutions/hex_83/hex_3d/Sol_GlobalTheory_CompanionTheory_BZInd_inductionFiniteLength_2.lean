-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BZInd.inductionFiniteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:26:17.550224+00:00
-- url     : https://prove2.me/submissions/3118bbea-7cf6-45dc-b20c-e221cd7e59a4

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_1c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlocksParabolicInductionFiniteLength
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Theorems.hex_23.hex_92.Thm_GlobalTheory_CompanionTheory_BZInd_hasFiniteLength_parInd_std
import Theorems.hex_93.hex_bb.Thm_GlobalTheory_BlockReorder_continuous_leviMap
import Theorems.hex_46.hex_f6.Thm_GlobalTheory_BlockReorder_hasFiniteLength_parInd
import Theorems.hex_c8.hex_3a.Thm_GlobalTheory_BlockReorder_leviMap_surjective
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4d.hex_01.Thm_GlobalTheory_Parabolic_mem_levi
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_SmGL_hasFiniteLength_comp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZInd
open GroundTheory.Automorphic.Parabolic (levi levi_le_blockUpper mem_levi sqrtModular invSqrtModular leviIncl
  parabolicInd parabolicIndSpace)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r : ℕ} {d : Fin r → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
open GlobalTheory.BlockReorder
namespace GlobalTheory.CompanionTheory.BZInd
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.InductionFiniteLength k := by
  intro k _ _ _ _ α n m _ _ _ _ _ _ e W _ _ ρ hρ hl
  apply GlobalTheory.BlockReorder.hasFiniteLength_parInd e ρ
  refine hasFiniteLength_parInd_std (d := GlobalTheory.BlockReorder.blockSize m)
    (ρ.comp (GlobalTheory.BlockReorder.leviMap k e)) ?_ ?_
  · intro v
    exact (hρ v).preimage (GlobalTheory.BlockReorder.continuous_leviMap e)
  · exact (GlobalTheory.SmGL.hasFiniteLength_comp_iff ρ _ (GlobalTheory.BlockReorder.leviMap_surjective e)).2 hl
end GlobalTheory.CompanionTheory.BZInd
