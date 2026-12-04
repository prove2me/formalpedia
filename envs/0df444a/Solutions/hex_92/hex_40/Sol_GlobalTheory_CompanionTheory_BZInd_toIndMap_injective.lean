-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZInd.toIndMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:17:28.333316+00:00
-- url     : https://prove2.me/submissions/a30e4957-0f56-4c4c-a04d-1e9e2df81585

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_1c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlocksParabolicInductionFiniteLength
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Theorems.hex_4d.hex_01.Thm_GlobalTheory_Parabolic_mem_levi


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
namespace GlobalTheory.CompanionTheory.BZInd
theorem _root_.solution (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W) :
    Function.Injective (toIndMap ρ) := by
  intro f g h
  have h1 : ((toIndMap ρ f : parabolicIndSpace k (∑ a, d a) (pos d) (carry ρ)) :
      GL (Fin (∑ a, d a)) k → W) = (toIndMap ρ g : parabolicIndSpace k (∑ a, d a) (pos d) (carry ρ)) :=
    congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h1)
end GlobalTheory.CompanionTheory.BZInd
