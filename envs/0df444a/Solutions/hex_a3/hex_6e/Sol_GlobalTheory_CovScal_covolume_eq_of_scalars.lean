-- Prove2me | solution 1 for GlobalTheory.CovScal.covolume_eq_of_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:22:09.07407+00:00
-- url     : https://prove2.me/submissions/2677ce5b-073f-4f25-bfad-7fec4025694b

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_31.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZlatticeCovolumeEqOfCoprimeScalars
import Theorems.hex_19.hex_ae.Thm_GlobalTheory_CovScal_abs_det_mul_covolume_eq_nat_mul
import Theorems.hex_e1.hex_a0.Thm_GlobalTheory_CovScal_blockScal_apply
import Theorems.hex_11.hex_c7.Thm_GlobalTheory_CovScal_det_blockScal
import Theorems.hex_e7.hex_a3.Thm_GlobalTheory_CovScal_eq_one_of_forall_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.CovScal
namespace GlobalTheory.CovScal
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A B : Submodule ℤ (ι → κ → ℝ)) [DiscreteTopology A] [IsZLattice ℝ A] [DiscreteTopology B] [IsZLattice ℝ B], (∀ p : ℕ, p.Prime → ∃ (d : ι → ℝ) (N : ℕ), ¬ p ∣ N ∧ ∏ v, d v ^ 2 = N ∧ (∀ y ∈ A, (fun v i => d v * y v i) ∈ B) ∧ ∀ y ∈ B, (fun v i => d v * y v i) ∈ A) → ZLattice.covolume A volume = ZLattice.covolume B volume := by
  intro ι κ _ _ A B _ _ _ _ h
  have hA : 0 < ZLattice.covolume A volume := ZLattice.covolume_pos A volume
  have hB : 0 < ZLattice.covolume B volume := ZLattice.covolume_pos B volume
  set cA := ZLattice.covolume A volume
  set cB := ZLattice.covolume B volume
  suffices key : cA / cB = 1 from (div_eq_one_iff_eq hB.ne').mp key
  refine eq_one_of_forall_prime (div_pos hA hB) fun p hp => ?_
  obtain ⟨d, N, hpN, hN, hAB, hBA⟩ := h p hp
  have hT : ∀ y ∈ A, blockScal κ d y ∈ B := fun y hy => by rw [blockScal_apply]; exact hAB y hy
  have hT' : ∀ y ∈ B, blockScal κ d y ∈ A := fun y hy => by rw [blockScal_apply]; exact hBA y hy
  obtain ⟨n, hn⟩ := abs_det_mul_covolume_eq_nat_mul volume A B (blockScal κ d) hT
  obtain ⟨m, hm⟩ := abs_det_mul_covolume_eq_nat_mul volume B A (blockScal κ d) hT'
  set D := |LinearMap.det (blockScal κ d)|

  have hD2 : D ^ 2 = (N : ℝ) ^ Fintype.card κ := by
    rw [sq_abs, det_blockScal, ← hN, Finset.prod_pow, Finset.prod_pow]
    ring
  have hnm : ((n * m : ℕ) : ℝ) = ((N ^ Fintype.card κ : ℕ) : ℝ) := by
    push_cast
    have h0 : ((n : ℝ) * m - D ^ 2) * (cA * cB) = 0 := by
      linear_combination (-(D * cB)) * hn - (n * cB) * hm
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rw [← hD2]; linarith
    · exact absurd h0 (mul_pos hA hB).ne'
  have hnat : n * m = N ^ Fintype.card κ := by exact_mod_cast hnm
  refine ⟨n, m, ?_, ?_⟩
  · rw [hnat]
    exact fun hd => hpN (hp.dvd_of_dvd_pow hd)
  · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hB.ne')]
    linear_combination (-cA) * hm + cB * hn
end GlobalTheory.CovScal
