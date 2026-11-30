-- Prove2me | solution 1 for GlobalTheory.K4.TopUnits.isTopUnit_topU_topV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:53.987865+00:00
-- url     : https://prove2.me/submissions/f6e3fd4c-3404-476a-b2c4-f5257f589169

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_3d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZeroStatement
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvariantPrincipalCongruenceStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTowerStatement
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_K4_TopUnits_isTopUnit_siegel
import Theorems.hex_4e.hex_d0.Thm_GlobalTheory_K4_TopUnits_not_int
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Polynomial
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TopUnits
open GlobalTheory.KZ GlobalTheory.Sieg
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.K4.TopUnits
theorem _root_.solution [IsAlgClosure ℚ Ω] (X : Tower Ω ε) {l s N c d : ℕ} (x : ZMod N) (hl : l.Prime) (hN : 0 < N)
    (hs : 1 ≤ s) (hlN : Nat.Coprime l N) (hc1 : 1 < c) (hd1 : 1 < d) (hc : Nat.Coprime c (6 * l * N))
    (hd : Nat.Coprime d (6 * l * N)) :
    IsTopUnit X (l ^ s * N) (topU X l s N x c) ∧ IsTopUnit X (l ^ s * N) (topV X l s N d) := by
  have hM : l ^ s * N ≠ 0 := mul_ne_zero (pow_ne_zero s hl.ne_zero) hN.ne'
  have hls : l ∣ l ^ s := dvd_pow_self l (by omega)
  have hlM : l ∣ l ^ s * N := hls.mul_right N
  have hnd : ∀ {e : ℕ}, Nat.Coprime e (6 * l * N) → ¬ l ∣ e := fun {e} h =>
    (hl.coprime_iff_not_dvd).1 (h.coprime_dvd_right ((dvd_mul_left l 6).mul_right N)).symm
  have h6 : ∀ {e : ℕ}, Nat.Coprime e (6 * l * N) → Nat.Coprime e 6 := fun {e} h =>
    h.coprime_dvd_right ((dvd_mul_right 6 l).mul_right N)
  have hlN' : ¬ l ∣ N := (hl.coprime_iff_not_dvd).1 hlN
  have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  constructor
  · have e : (![1 / (l : ℚ) ^ s, (x.val : ℚ) * (topT l s N : ℚ) / N] : Fin 2 → ℚ) =
        ![(N : ℚ) / (l ^ s * N : ℕ), ((x.val * topT l s N * l ^ s : ℕ) : ℚ) / (l ^ s * N : ℕ)] := by
      congr 1
      · push_cast; field_simp
      · congr 1; push_cast; field_simp
    unfold topU
    rw [e]
    refine isTopUnit_siegel X ?_ ⟨hc1, h6 hc, fun h => not_int hl hM hlM (hnd hc) hlN' h.1⟩
    have : 1 < l ^ s := Nat.one_lt_pow (by omega) hl.one_lt
    nlinarith
  · have e : (![0, 1 / (l : ℚ) ^ s + (topT l s N : ℚ) / N] : Fin 2 → ℚ) =
        ![((0 : ℕ) : ℚ) / (l ^ s * N : ℕ), ((N + topT l s N * l ^ s : ℕ) : ℚ) / (l ^ s * N : ℕ)] := by
      congr 1
      · simp
      · congr 1; push_cast; field_simp
    unfold topV
    rw [e]
    refine isTopUnit_siegel X (Nat.pos_of_ne_zero hM) ⟨hd1, h6 hd, fun h => not_int hl hM hlM (hnd hd) (fun h' => hlN' ?_) h.2⟩
    exact (Nat.dvd_add_left (hls.mul_left _)).1 h'
end GlobalTheory.K4.TopUnits
