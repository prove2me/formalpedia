-- Prove2me | solution 1 for GlobalTheory.Shin.PairPM.natCard_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:30.298189+00:00
-- url     : https://prove2.me/submissions/133ab13c-8a48-4f5a-859a-fbd71062f0fd

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_bf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumCuspMulStarChG
import Definitions.hex_86.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotModEqOfLt
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesCuspidalCharacterGLFinStatement
import Definitions.hex_1b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesHarishChandraInductionStatement
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegulStatement
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLIsCharacterNormOneOfRegularStatement
import Definitions.hex_d0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiGPairingEqChGPairingStatement
import Definitions.hex_ed.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingCuspidalCharacterGLRootPowerSumCharacterStatement
import Definitions.hex_98.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdRootPowerSumMapGaloisEqStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegRegStatement
import Definitions.hex_d1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGaloisPairingEqPmOnePrimeDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PairPM
namespace GlobalTheory.Shin.PairPM
theorem _root_.solution (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] :
    Nat.card F' = Nat.card F ^ Module.finrank F F' := by
  haveI : Finite F := Finite.of_injective _ (algebraMap F F').injective
  haveI := Fintype.ofFinite F; haveI := Fintype.ofFinite F'
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := F')]
end GlobalTheory.Shin.PairPM
