-- Prove2me | solution 1 for GlobalTheory.T.pow_countPlacesNotLocalPower_le_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:29:21.835678+00:00
-- url     : https://prove2.me/submissions/257aa733-8405-45f2-b18b-af11c1ddcdfb

import Mathlib
import Definitions.hex_e6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCountPlacesNotLocalPowerLeIndex
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_bc.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCountPlacesNotLocalPowerLeIndexStatement
import Theorems.hex_4d.hex_b4.Thm_GlobalTheory_CNorm_pow_tNon_le_index_finNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ δ : F) (S : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → (finNorm p F δ S).index ≠ 0 ∧ p ^ tNon p F δ S ≤ (finNorm p F δ S).index := by
  first | exact @GlobalTheory.CNorm.pow_tNon_le_index_finNorm | exact GlobalTheory.CNorm.pow_tNon_le_index_finNorm | (intros; apply GlobalTheory.CNorm.pow_tNon_le_index_finNorm <;> assumption)
end _root_.GlobalTheory.T
