-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.blockWith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:59:32.754217+00:00
-- url     : https://prove2.me/submissions/52e48678-b2d2-47e0-b8a9-e045940024d1

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Theorems.hex_31.hex_d7.Thm_GlobalTheory_JumpDictionaryFoundation_firstJump_int
import Theorems.hex_4e.hex_6b.Thm_GlobalTheory_JumpDictionaryFoundation_chi_jumps
import Theorems.hex_f4.hex_e7.Thm_GlobalTheory_JumpDictionaryFoundation_block_interval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)
namespace GlobalTheory.JumpDictionaryFoundation
theorem _root_.solution (hG : AlgebraicCharacter_at D) (hC : GlobalTheory.TwSys.Cheb) (hB : BlockCharParam D) :
    BlockWith D true fun _ _ => shift D := by
  intro i w hw
  refine ⟨fun k h1 h2 => (chi_jumps D hG hC hB i w hw k h1 h2).1, fun τ ρ b hτ => ?_⟩
  obtain ⟨a, ha⟩ := firstJump_int D i ρ b
  refine ⟨a, fun k h1 h2 => ?_, ?_⟩
  · rw [← ha]
    exact (chi_jumps D hG hC hB i w hw k h1 h2).2 τ ρ b hτ
  · rw [← ha]
    exact block_interval D i ρ b
end GlobalTheory.JumpDictionaryFoundation
