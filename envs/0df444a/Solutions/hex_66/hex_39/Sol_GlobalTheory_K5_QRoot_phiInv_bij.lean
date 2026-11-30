-- Prove2me | solution 1 for GlobalTheory.K5.QRoot.phiInv_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:40.62505+00:00
-- url     : https://prove2.me/submissions/044b3a55-c2c3-4c4c-a118-9260f4fbb94f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Theorems.hex_44.hex_64.Thm_GlobalTheory_K5_QRoot_uniq
import Theorems.hex_55.hex_3e.Thm_GlobalTheory_K5_QRoot_exist
import Theorems.hex_93.hex_98.Thm_GlobalTheory_K5_QRoot_fY_monic
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_K5_QRoot_fY_natDegree
import Theorems.hex_96.hex_f1.Thm_GlobalTheory_K5_QRoot_phiInv_mk_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
namespace GlobalTheory.K5.QRoot
theorem _root_.solution : Function.Bijective (phiInv p n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [phiInv_mk_eq] at hx
    have hc := uniq p n (fun j => (g %ₘ fY p n).coeff j) hx
    have hdeg : (g %ₘ fY p n).natDegree < p ^ n := by
      rw [← fY_natDegree p n]
      apply natDegree_modByMonic_lt g (fY_monic p n)
      intro h1
      have := fY_natDegree p n
      rw [h1, natDegree_one] at this
      exact (pow_ne_zero n hp.out.ne_zero) this.symm
    have h0 : g %ₘ fY p n = 0 := by
      refine Polynomial.ext fun j => ?_
      rw [coeff_zero]
      by_cases hj : j < p ^ n
      · exact hc j hj
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.1 hj))
    rw [AdjoinRoot.mk_eq_zero]
    exact (modByMonic_eq_zero_iff_dvd (fY_monic p n)).1 h0
  · intro y
    obtain ⟨c, hc⟩ := exist p n y
    refine ⟨∑ j ∈ Finset.range (p ^ n), AdjoinRoot.of (fY p n) (c j) * AdjoinRoot.root (fY p n) ^ j, ?_⟩
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, phiInv, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
end GlobalTheory.K5.QRoot
