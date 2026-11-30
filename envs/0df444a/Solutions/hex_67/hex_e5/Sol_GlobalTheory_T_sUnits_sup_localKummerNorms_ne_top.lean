-- Prove2me | solution 1 for GlobalTheory.T.sUnits_sup_localKummerNorms_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:40:48.916651+00:00
-- url     : https://prove2.me/submissions/82e4dbb7-0472-49ed-b7e3-a91e48483457

import Mathlib
import Definitions.hex_96.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupLocalKummerNormsNeTop
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_c8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupLocalKummerNormsNeTopStatement
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_CNorm_sUnits_sup_finNorm_ne_top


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
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ : F) (δ : Fˣ) (S : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → AdmP p F S → δ ∈ sUnits F S → (∀ r : F, r ^ p ≠ (δ : F)) → sUnits F S ⊔ finNorm p F δ S ≠ ⊤ := by
  first | exact @GlobalTheory.CNorm.sUnits_sup_finNorm_ne_top | exact GlobalTheory.CNorm.sUnits_sup_finNorm_ne_top | (intros; apply GlobalTheory.CNorm.sUnits_sup_finNorm_ne_top <;> assumption)
end _root_.GlobalTheory.T
