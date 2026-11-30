-- Prove2me | solution 1 for GlobalTheory.T.norm_galois_conj_heckeCharacter_finitePart_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:03:56.153346+00:00
-- url     : https://prove2.me/submissions/d50843b3-3f29-4caf-a891-4563a9407e78

import Mathlib
import Definitions.hex_81.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisConjHeckeCharacterFinitePartEqOne
import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_f6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisConjHeckeCharacterFinitePartEqOneStatement
import Theorems.hex_a7.hex_e8.Thm_GlobalTheory_CMVal_norm_conj_finPart
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type} [Fintype I] (φ : I → E →+* ℂ) (hφ : IsCMType φ) (s : ℕ) (κ : I → ℕ) (c : Ideal (OF E)) (hc : c ≠ ⊥) (χ : HChar E) (hχ : HasInf χ φ (fun i => (κ i : ℤ) + s)) (hu : ∀ u ∈ hatOUnits c, finPart χ u = 1) (σ : ℂ ≃+* ℂ) (y : (Af E)ˣ), ‖σ (finPart χ y : ℂ)‖ = 1 := by
  first | exact @GlobalTheory.CMVal.norm_conj_finPart | exact GlobalTheory.CMVal.norm_conj_finPart | (intros; apply GlobalTheory.CMVal.norm_conj_finPart <;> assumption)
end _root_.GlobalTheory.T
