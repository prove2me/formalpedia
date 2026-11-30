-- Prove2me | solution 1 for UpperTheory.KR.sum_log_bad_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:31:43.646821+00:00
-- url     : https://prove2.me/submissions/03090238-7a40-4b6e-a590-2fd25bf81142

import Mathlib
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_03.hex_ee.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RadBounds2
import Definitions.hex_d0.hex_51.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RamEq
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogRdSum
import Definitions.hex_8f.hex_28.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_BadLog
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0f.hex_53.Thm_UpperTheory_HF_rad_bounds2
import Theorems.hex_1c.hex_f7.Thm_UpperTheory_HF_ram_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperTheory.HF
open NumberField Formalism.HC
namespace UpperTheory.KR
theorem _root_.solution :
    ∀ {φ : Frame} (H : HostAx φ) (M : ℕ) (S : Finset ℕ), M ≠ 0 →
      (∀ p ∈ S, p.Prime ∧ (p = 2 ∨ p = H.d ∨ p ∣ (discr H.E).natAbs ∨ p ∣ M)) →
        ∑ p ∈ S, Real.log p ≤ 2 * Real.log H.rd + Real.log M := by
  intro φ H M S hM hS
  have hD : (discr H.E).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero H.E)
  obtain ⟨hA, hB, -⟩ := UpperTheory.HF.ram_eq H
  have hsub : S ⊆ H.ram ∪ M.primeFactors := by
    intro p hp
    obtain ⟨hpp, h⟩ := hS p hp
    rw [Finset.mem_union]
    rcases h with h | h | h | h
    · exact Or.inl ((hA p).2 (Or.inl (h ▸ hB)))
    · exact Or.inl ((hA p).2 (Or.inr (Or.inr h)))
    · exact Or.inl (Nat.mem_primeFactors.2 ⟨hpp, h, hD⟩)
    · exact Or.inr (Nat.mem_primeFactors.2 ⟨hpp, h, hM⟩)
  have h1 : ∑ l ∈ H.ram, Real.log l ≤ 2 * Real.log H.rd := by
    simpa using (UpperTheory.HF.rad_bounds2 H).1 0 1 le_rfl zero_le_one
  have h2 : ∑ l ∈ M.primeFactors, Real.log l ≤ Real.log M := by
    have hne : ∀ l ∈ M.primeFactors, (l : ℝ) ≠ 0 := fun l hl =>
      Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hl).ne_zero
    rw [← Real.log_prod hne, ← Nat.cast_prod]
    refine Real.log_le_log ?_ ?_
    · exact Nat.cast_pos.2 (Finset.prod_pos fun l hl => (Nat.prime_of_mem_primeFactors hl).pos)
    · exact Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.prod_primeFactors_dvd M))
  have h3 : ∑ p ∈ S, Real.log p ≤ ∑ p ∈ H.ram ∪ M.primeFactors, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h4 := Finset.sum_union_inter (s₁ := H.ram) (s₂ := M.primeFactors) (f := fun p : ℕ => Real.log p)
  have h5 : 0 ≤ ∑ p ∈ H.ram ∩ M.primeFactors, Real.log p :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  linarith
end UpperTheory.KR
