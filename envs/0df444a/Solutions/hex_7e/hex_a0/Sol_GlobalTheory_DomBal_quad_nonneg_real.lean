-- Prove2me | solution 1 for GlobalTheory.DomBal.quad_nonneg_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:27:09.908107+00:00
-- url     : https://prove2.me/submissions/0a8ae7e5-a544-402e-b2d2-4cf49dc0e187

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan Matrix Polynomial
namespace GlobalTheory.DomBal
private theorem exists_nat_mul_rat_eq_int_iwasawa_decomposition {J : Type} [Fintype J] (q : J → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : J → ℤ, ∀ j, (N : ℚ) * q j = z j := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun i _ => (q i).den_pos),
    fun j => (q j).num * (((∏ i, (q i).den) / (q j).den : ℕ) : ℤ), fun j => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ j)
  beta_reduce
  rw [hm, Nat.mul_div_cancel_left m (q j).den_pos]
  have h := Rat.mul_den_eq_num (q j)
  push_cast
  linear_combination (m : ℚ) * h
end GlobalTheory.DomBal
end
end

set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan Matrix Polynomial
open GlobalTheory GlobalTheory.DomBal
namespace GlobalTheory.DomBal
theorem _root_.solution {J : Type} [Fintype J] (P : Matrix J J ℤ)
    (hP : ∀ z : J → ℤ, 0 ≤ ∑ j, ∑ k, z j * z k * P j k) (s : J → ℝ) :
    0 ≤ ∑ j, ∑ k, s j * s k * (P j k : ℝ) := by
  have hrat : ∀ q : J → ℚ, 0 ≤ ∑ j, ∑ k, (q j : ℝ) * (q k : ℝ) * (P j k : ℝ) := by
    intro q
    obtain ⟨N, hN, z, hz⟩ := exists_nat_mul_rat_eq_int_iwasawa_decomposition q
    have hzR : ∀ j, (N : ℝ) * (q j : ℝ) = (z j : ℝ) := fun j => by exact_mod_cast hz j
    have key : (N : ℝ) ^ 2 * ∑ j, ∑ k, (q j : ℝ) * (q k : ℝ) * (P j k : ℝ) =
        ∑ j, ∑ k, (z j : ℝ) * (z k : ℝ) * (P j k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hzR j, ← hzR k]; ring
    have hz0 : (0 : ℝ) ≤ ∑ j, ∑ k, (z j : ℝ) * (z k : ℝ) * (P j k : ℝ) := by exact_mod_cast hP z
    have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [← key] at hz0
    exact (mul_nonneg_iff_of_pos_left hNpos).mp hz0
  have hd : DenseRange (fun q : J → ℚ => fun j => (q j : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hc : IsClosed {s : J → ℝ | 0 ≤ ∑ j, ∑ k, s j * s k * (P j k : ℝ)} :=
    isClosed_le continuous_const (by fun_prop)
  exact isClosed_property hd hc hrat s
end GlobalTheory.DomBal
