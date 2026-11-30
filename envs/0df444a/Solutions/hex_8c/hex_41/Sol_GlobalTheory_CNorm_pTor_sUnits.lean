-- Prove2me | solution 1 for GlobalTheory.CNorm.pTor_sUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:54:48.862597+00:00
-- url     : https://prove2.me/submissions/7977549f-e419-4b22-8582-76609533803c

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SubgroupPowRelIndexTopOfGroupFg
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_06.hex_04.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSUnitsNumberFieldAddOne
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowsSubgroupOfSelfSPow
import Theorems.hex_3a.hex_5a.Thm_GlobalTheory_QNorm_mem_sUnits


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
open GlobalTheory GlobalTheory.CNorm
namespace GlobalTheory.CNorm
theorem _root_.solution (p : ℕ) (F : Type) [Field F] [NumberField F] (ζ : F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p) :
    pTor p (sUnits F S) = p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hmem : ∀ x : Fˣ, x ^ p = 1 → x ∈ sUnits F S := by
    intro x hx
    rw [mem_sUnits]
    intro v _
    have h1 : (v.valuation F (x : F)) ^ p = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hx]; simp
    first
      | exact (pow_eq_one_iff hp.ne_zero).mp h1
      | exact (pow_eq_one_iff_left hp.ne_zero).mp h1
      | exact (pow_eq_one_iff_of_nonneg zero_le' hp.ne_zero).mp h1
  have e : {x : Fˣ // x ∈ sUnits F S ∧ x ^ p = 1} ≃ rootsOfUnity p F :=
    Equiv.subtypeEquivRight (fun x => by
      rw [mem_rootsOfUnity]; exact ⟨fun h => h.2, fun h => ⟨hmem x h, h⟩⟩)
  rw [pTor, Nat.card_congr e]
  first
    | exact hζ.card_rootsOfUnity
    | (rw [Nat.card_eq_fintype_card]; exact hζ.card_rootsOfUnity)
end GlobalTheory.CNorm
