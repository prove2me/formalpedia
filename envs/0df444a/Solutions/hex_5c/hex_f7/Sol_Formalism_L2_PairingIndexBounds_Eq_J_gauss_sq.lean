-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.gauss_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:01:37.394507+00:00
-- url     : https://prove2.me/submissions/a902a3db-9faa-4c2e-a0ab-5a75c77ee528

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Definitions.hex_5e.hex_53.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CardSmulMem
import Theorems.hex_cf.hex_60.Thm_Formalism_L2_PairingIndexBounds_Eq_J_sum_reps_perm
import Theorems.hex_65.hex_bf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_latA_stable
import Theorems.hex_63.hex_db.Thm_Formalism_L2_PairingIndexBounds_Eq_J_phi_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_85.hex_5e.Thm_Formalism_L2_Th1_H_UC_unitaryGauss
import Theorems.hex_87.hex_a4.Thm_Formalism_L2_Th1_H_phiBasic
import Theorems.hex_de.hex_5c.Thm_Formalism_L2_Th1_H_unitaryGauss
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2f.hex_a4.Thm_Formalism_Q3_CMConjugation_phi_conj
import Theorems.hex_62.hex_0c.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_phi_conj
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {Λ : AddSubgroup V} {α : V → ℂ} {δ Ae : V ≃ₗ[ℂ] V}
variable {ℓ ℓ' σ : V →ₗ[ℂ] V} {e : ℕ}
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (hU : UnitaryData H Λ α δ Ae) (hM : Multipliers H Λ δ ℓ ℓ' σ e)
    (he : ∀ x ∈ Λ, e • x ∈ latA Λ δ Ae) (hα : ∀ x ∈ Λ, α (ℓ x) = α x) {S : Finset V}
    (hS : IsReps (latA Λ δ Ae) Λ S) : gaussC H α Ae S ^ 2 = 1 := by
  obtain ⟨-, -, -, hwd⟩ := phiBasic V H Λ α δ Ae hU
  have hinj : ∀ x ∈ Λ, ∀ y ∈ Λ, ℓ x - ℓ y ∈ latA Λ δ Ae → x - y ∈ latA Λ δ Ae := by
    intro x hx y hy h
    rw [← map_sub] at h
    have h2 := latA_stable hU.cay ℓ' hM.l'Λ hM.l'δ h
    rw [hM.rel] at h2
    have h3 : (4 * e) • σ (x - y) ∈ latA Λ δ Ae := by
      rw [mul_smul]
      exact AddSubgroup.nsmul_mem _ (he _ (hM.sΛ _ (Λ.sub_mem hx hy))) 4
    have h4 := AddSubgroup.sub_mem _ h3 h2
    have h5 : (4 * e) • σ (x - y) - (-(x - y) + (4 * e) • σ (x - y)) = x - y := by abel
    rwa [h5] at h4
  have hsum := sum_reps_perm hS ℓ hM.lΛ hinj (phiC H α Ae) hwd
  have hreal : conj (gaussC H α Ae S) = gaussC H α Ae S := by
    unfold gaussC
    rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, ← hsum]
    congr 1
    exact Finset.sum_congr rfl fun x hx => (phi_conj hU hM he hα (hS.1 x hx)).symm
  have h8 := unitaryGauss V H Λ α δ Ae hU S hS
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hreal
  rw [hr] at h8 ⊢
  have h8' : (r ^ 2) ^ 4 = 1 := by
    have : ((r ^ 2) ^ 4 : ℝ) = r ^ 8 := by ring
    rw [this]
    exact_mod_cast h8
  have h2 := (pow_eq_one_iff_of_nonneg (sq_nonneg r) (by norm_num)).mp h8'
  exact_mod_cast h2
end Formalism.L2.PairingIndexBounds.Eq.J
