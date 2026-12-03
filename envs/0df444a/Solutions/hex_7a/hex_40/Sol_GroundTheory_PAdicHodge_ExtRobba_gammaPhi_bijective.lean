-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaPhi_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:02:53.449417+00:00
-- url     : https://prove2.me/submissions/9a6dab6d-aa65-4198-8dc8-e30a8f522481

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_12.hex_12.Thm_GroundTheory_PAdicHodge_ExtRobba_eq_sum_tmul
import Theorems.hex_ae.hex_11.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_sum_tmul
import Theorems.hex_5f.hex_90.Thm_GroundTheory_PAdicHodge_ExtRobba_wittOverFrob_bijective
import Theorems.hex_71.hex_14.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPhi_tmul
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_35.hex_37.Thm_GroundTheory_PAdicHodge_exists_norm_eq_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable (a : ℕ) (σ : normInteger K →+* normInteger K)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) (hbij : Function.Bijective σ) {ϖ : normInteger K} (hϖ : Irreducible ϖ) :
    Function.Bijective (gammaPhi p ι a σ hσ) := by
  set e := RingEquiv.ofBijective σ hbij
  have hϖ' : Irreducible (σ ϖ) := by
    have : Irreducible (e ϖ) := (MulEquiv.irreducible_iff (f := e.toMulEquiv)).2 hϖ
    simpa [e] using this
  have hram : ramIdx p hϖ' = ramIdx p hϖ := by
    have h1 := norm_natCast_prime_eq (K := K) p hϖ
    have h2 := norm_natCast_prime_eq (K := K) p hϖ'
    have hn : ‖((σ ϖ : normInteger K) : K)‖ = ‖(ϖ : K)‖ := by
      obtain ⟨n, hn⟩ := exists_norm_eq_pow hϖ (x := σ ϖ) hϖ'.ne_zero
      obtain ⟨m, hm⟩ := exists_norm_eq_pow hϖ' (x := ϖ) hϖ.ne_zero
      have h0 := norm_unif_pos hϖ
      have h1' := norm_unif_lt_one hϖ
      rw [hn] at hm
      rw [← pow_mul] at hm
      have : 1 = n * m := by
        have := pow_right_injective₀ h0 h1'.ne (show ‖(ϖ : K)‖ ^ 1 = ‖(ϖ : K)‖ ^ (n * m) by rw [pow_one]; exact hm)
        exact this
      have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_right this.symm
      rw [hn, hn1, pow_one]
    rw [hn] at h2
    rw [h1] at h2
    exact (pow_right_injective₀ (norm_unif_pos hϖ) (norm_unif_lt_one hϖ).ne h2).symm

  have hphi : ∀ x : Gamma p ι, gammaPhi p ι a σ hσ x =
      ∑ j : Fin (ramIdx p hϖ), wittOverFrob p ι a ((gammaBasis p ι hϖ).repr x j) ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] ((σ ϖ) ^ (j : ℕ)) := by
    intro x
    conv_lhs => rw [eq_sum_tmul p ι hϖ x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gammaPhi_tmul p ι a σ hσ, map_pow]
  obtain ⟨finv, hfl, hfr⟩ : ∃ g : WittOver p ι → WittOver p ι,
      Function.LeftInverse g (wittOverFrob p ι a) ∧ Function.RightInverse g (wittOverFrob p ι a) :=
    ⟨Function.surjInv (wittOverFrob_bijective p ι a).2,
      Function.leftInverse_surjInv (wittOverFrob_bijective p ι a),
      Function.rightInverse_surjInv (wittOverFrob_bijective p ι a).2⟩
  have hsum : ∀ c : Fin (ramIdx p hϖ) → WittOver p ι, ∀ j : Fin (ramIdx p hϖ'),
      (gammaBasis p ι hϖ').repr (∑ i : Fin (ramIdx p hϖ), c i ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] ((σ ϖ) ^ (i : ℕ))) j =
        c (Fin.cast hram j) := by
    intro c j
    have : ∑ i : Fin (ramIdx p hϖ), c i ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] ((σ ϖ) ^ (i : ℕ)) =
        ∑ i : Fin (ramIdx p hϖ'), c (Fin.cast hram i) ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] ((σ ϖ) ^ (i : ℕ)) := by
      rw [← (finCongr hram.symm).sum_comp]
      rfl
    rw [this, repr_sum_tmul p ι hϖ']
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · apply (gammaBasis p ι hϖ).repr.injective
    ext j
    have h := congrArg (fun z => (gammaBasis p ι hϖ').repr z (Fin.cast hram.symm j)) hxy
    simp only [hphi, hsum] at h
    exact (wittOverFrob_bijective p ι a).1 (by simpa using h)
  · refine ⟨∑ j : Fin (ramIdx p hϖ), finv ((gammaBasis p ι hϖ').repr y (Fin.cast hram.symm j)) ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] (ϖ ^ (j : ℕ)), ?_⟩
    apply (gammaBasis p ι hϖ').repr.injective
    ext j
    rw [hphi, hsum, repr_sum_tmul p ι hϖ, hfr]
    simp
end GroundTheory.PAdicHodge.ExtRobba
