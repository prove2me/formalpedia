-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.jumpDictTied_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:25:31.200588+00:00
-- url     : https://prove2.me/submissions/545fcb86-1c62-4ec8-8bbb-60f64f60ff9a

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
import Theorems.hex_00.hex_25.Thm_GlobalTheory_JumpDictionaryFoundation_paramTie_of_weightParam
import Theorems.hex_d4.hex_2d.Thm_GlobalTheory_JumpDictionaryFoundation_summand_of_complement
import Theorems.hex_34.hex_a3.Thm_GlobalTheory_JumpDictionaryFoundation_jumpsWith
import Theorems.hex_4a.hex_10.Thm_GlobalTheory_JumpDictionaryFoundation_blockWith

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
theorem _root_.solution (hJ : GlobalTheory.IndefiniteRowSideFullHecke.PrimeTypeWeightPartitions.Explicit_at D) (hG : AlgebraicCharacter_at D)
    (hC : GlobalTheory.TwSys.Cheb) (hZ : GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple.Complement_at D) : JumpDictionaryAt D := fun hW hB =>
  ⟨fun i x r hr w hw => (hJ (paramTie_of_weightParam D hW) i x r hr w hw).1,
    ⟨true, fun _ _ => shift D, jumpsWith D hJ hW, blockWith D hG hC hB⟩, summand_of_complement D hZ⟩
end GlobalTheory.JumpDictionaryFoundation
