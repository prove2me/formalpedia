-- Prove2me | solution 1 for GlobalTheory.T.weylLattice_exact_exponent_block_cut
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:44.038975+00:00
-- url     : https://prove2.me/submissions/b21a52dd-be59-43ac-afb0-99405bb38b94

import Mathlib
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLatticeExactExponentBlockCut
import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_35.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLatticeExactExponentBlockCutStatement
import Theorems.hex_32.hex_78.Thm_Formalism_CohomologicalDescent_LA_exact_z_specialization
import Theorems.hex_3e.hex_ad.Thm_Formalism_CohomologicalDescent_LR_fock_smul_left
import Theorems.hex_bb.hex_35.Thm_Formalism_CohomologicalDescent_LR_fock_symm
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_2d.hex_a6.Thm_GlobalTheory_LeviCut_GridProof_comm_off
import Theorems.hex_a4.hex_f4.Thm_GlobalTheory_LeviCut_GridProof_commute_diag_rootP
import Theorems.hex_67.hex_cf.Thm_GlobalTheory_LeviCut_GridProof_commute_proj_proj
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_LeviCut_GridProof_fill
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_LeviCut_GridProof_grid_succ
import Theorems.hex_35.hex_5f.Thm_GlobalTheory_LeviCut_GridProof_keeps_grid
import Theorems.hex_49.hex_cb.Thm_GlobalTheory_LeviCut_GridProof_keeps_grid_pair
import Theorems.hex_c8.hex_32.Thm_GlobalTheory_LeviCut_GridProof_keeps_pair_row
import Theorems.hex_b4.hex_0e.Thm_GlobalTheory_LeviCut_GridProof_keeps_pair_twist
import Theorems.hex_c7.hex_db.Thm_GlobalTheory_LeviCut_GridProof_keeps_rootP_far
import Theorems.hex_84.hex_53.Thm_GlobalTheory_LeviCut_GridProof_keeps_rows_pair
import Theorems.hex_6f.hex_5a.Thm_GlobalTheory_LeviCut_GridProof_zero_of_comm
import Theorems.hex_20.hex_08.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_H_X_pow
import Theorems.hex_b7.hex_a0.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_H_Y_pow
import Theorems.hex_cb.hex_66.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_X_Y_pow
import Theorems.hex_b1.hex_84.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_coef_succ
import Theorems.hex_17.hex_d2.Thm_GlobalTheory_LeviCut_StepScalarProof_E_pow
import Theorems.hex_c3.hex_c2.Thm_GlobalTheory_LeviCut_StepScalarProof_partial_sum
import Theorems.hex_6c.hex_0c.Thm_GlobalTheory_LeviCut_StepScalarProof_phi_adjF_pow
import Theorems.hex_7f.hex_03.Thm_GlobalTheory_LeviCut_cut_incl
import Theorems.hex_d1.hex_7b.Thm_GlobalTheory_LeviCut_hw_first
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_LeviCut_lpBeta_apply
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_LeviCut_lpHw_pos
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_LeviCut_lpT_spec
import Theorems.hex_a3.hex_91.Thm_GlobalTheory_LeviCut_lp_comm
import Theorems.hex_27.hex_7c.Thm_GlobalTheory_LeviCut_lp_hw
import Theorems.hex_39.hex_93.Thm_GlobalTheory_LeviCut_lp_ten_int
import Theorems.hex_7d.hex_be.Thm_GlobalTheory_LeviCut_lp_vanish
import Theorems.hex_64.hex_08.Thm_GlobalTheory_LeviCut_nuNext_natAdd
import Theorems.hex_94.hex_81.Thm_GlobalTheory_LeviCut_prod_tmul_prod
import Theorems.hex_1b.hex_56.Thm_GlobalTheory_LeviCut_resT_lpMinor_le
import Theorems.hex_6a.hex_1c.Thm_GlobalTheory_StdDual_weylEqDualNabla
import Theorems.hex_23.hex_5c.Thm_GlobalTheory_T_adjoint_action_endomorphism_weight_bound
import Theorems.hex_3d.hex_a8.Thm_GlobalTheory_T_beta_integral_denominator_bound
import Theorems.hex_4d.hex_ba.Thm_GlobalTheory_T_dualWeylLattice_subst_increasing_map_stable
import Theorems.hex_04.hex_b4.Thm_GlobalTheory_T_dualWeylModuleStructureGl_proof
import Theorems.hex_67.hex_1b.Thm_GlobalTheory_T_dualWeylRestrictionLatticeTensor_of_substitutionStable
import Theorems.hex_0d.hex_23.Thm_GlobalTheory_T_dualWeylWeightSpreadBound_proof
import Theorems.hex_b3.hex_6a.Thm_GlobalTheory_T_dualWeyl_restriction_rowOperators
import Theorems.hex_23.hex_6a.Thm_GlobalTheory_T_dualWeyl_schur_endomorphism
import Theorems.hex_67.hex_0e.Thm_GlobalTheory_T_projectorGridScalar_of_projectorScalar
import Theorems.hex_ef.hex_ec.Thm_GlobalTheory_T_projector_grid_denominator_bound
import Theorems.hex_08.hex_ed.Thm_GlobalTheory_T_rank_two_consecutive_projector_invariance
import Theorems.hex_23.hex_ec.Thm_P2M_GlobalTheory_LeviCut_GridProof_keeps_range__ab5a2450df36
import Theorems.hex_36.hex_72.Thm_P2M_GlobalTheory_LeviCut_GridProof_keeps_range__pair_f60ad5ba9ceb
import Theorems.hex_d0.hex_9c.Thm_P2M_GlobalTheory_LeviCut_StepScalarProof_adj_apply__fd966f89d188
import Theorems.hex_6c.hex_05.Thm_P2M_GlobalTheory_LeviCut_resT_lpMinor_ge__6827172262f6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LA
noncomputable section
namespace GlobalTheory.LeviCut
theorem ExCut₂ (hG : GridInv) (hA : AdjBdd) (hS : GridScalar) (hI : GridInt) (hN : NablaGl) (hB : NablaBdd)
    (hSch : NablaSchur) (hL : LeviProj) (hD : BetaDen) : Formalism.CohomologicalDescent.E.ExCut := by
  intro N lam hlam l hl lo w hU a ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hcast : ∀ c, c = b → exZ c c le_rfl (LD.res c (fun i => lam (a + i))) l =
      exZ b b le_rfl (LD.res b (fun i => lam (a + i))) l := by rintro c rfl; rfl
  rw [hcast (a + b - a) (by omega), Nat.add_sub_cancel_left]
  have hA1 : Antitone (LD.res a lam) := fun i j hij =>
    hlam (show (Fin.castAdd b i) ≤ Fin.castAdd b j from hij)
  have hA2 : Antitone (LD.res b (fun i => lam (a + i))) := fun i j hij =>
    hlam (show (Fin.natAdd a i) ≤ Fin.natAdd a j by rw [Fin.le_def] at hij ⊢; simpa using hij)
  obtain ⟨m₁, hm₁, h₁⟩ := exact_z_specialization a a le_rfl _ hA1 l hl
  obtain ⟨m₂, hm₂, h₂⟩ := exact_z_specialization b b le_rfl _ hA2 l hl
  obtain ⟨m, hm, hden⟩ := hD l w hl
  have hsp : ∀ i j : Fin (a + b), i ≤ j → lam i + j ≤ lam j + w + i := fun i j _ => by
    have h1 := (hU i i.2).2
    have h2 := (hU j j.2).1
    simp only [UnitNormBounds.UN] at h1 h2
    omega
  have hK : ∀ i j : Fin (a + b), LD.res (a + b) lam i ≤ LD.res (a + b) lam j + (w + 1 - (a + b)) := fun i j => by
    have hpos : 0 < a + b := lt_of_le_of_lt (Nat.zero_le _) i.2
    have h1 := hsp ⟨0, hpos⟩ ⟨a + b - 1, by omega⟩ (by simp [Fin.le_def])
    have h2 := hlam (show (⟨0, hpos⟩ : Fin (a + b)) ≤ i by simp [Fin.le_def])
    have h3 := hlam (show j ≤ (⟨a + b - 1, by omega⟩ : Fin (a + b)) by rw [Fin.le_def]; have := j.2; simp only; omega)
    simp only [LD.res] at h1 h2 h3 ⊢
    omega
  have hw' : (w + 1 - (a + b)) + (a + b) ≤ w + 1 := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · omega
    · have h1 := hsp ⟨0, hpos⟩ ⟨a + b - 1, by omega⟩ (by simp [Fin.le_def])
      have h2 := hlam (show (⟨0, hpos⟩ : Fin (a + b)) ≤ ⟨a + b - 1, by omega⟩ by simp [Fin.le_def])
      simp only [LD.res] at h1 h2
      omega
  have key := cut_incl hG hA hS hI hN hB hSch hL a b (LD.res (a + b) lam) hlam _ _ _ w _ h₁ h₂ hK hw' hden
  refine Nat.sInf_le ⟨m₁ * m₂ * m ^ (a * b), ?_, fun x hx => ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hl).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hl).1 h with h | h
      · exact hm₁ h
      · exact hm₂ h
    · exact hm (hl.dvd_of_dvd_pow h)
  · convert key x hx using 3
    rw [pow_add, pow_add, mul_pow, ← pow_mul, mul_comm (Nat.log l w)]
    ring
end GlobalTheory.LeviCut
end
end
section
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
namespace GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
theorem lp_lat (hLat : ResLat) (p q : ℕ) (ν : Fin (p + q) → ℕ) (hν : Antitone ν) (c₁ c₂ : ℕ)
    (hc₁ : ∀ x ∈ dualWeyl ℤ p p (fun i => ν (Fin.castAdd q i)), (c₁ : ℤ) • x ∈ weyl ℤ p p le_rfl (fun i => ν (Fin.castAdd q i)))
    (hc₂ : ∀ x ∈ dualWeyl ℤ q q (fun j => ν (Fin.natAdd p j)), (c₂ : ℤ) • x ∈ weyl ℤ q q le_rfl (fun j => ν (Fin.natAdd p j)))
    (x : dualWeyl ℚ (p + q) (p + q) ν) (hx : x ∈ latV (p + q) ν (dualWeyl ℤ (p + q) (p + q) ν)) :
    ((c₁ * c₂ : ℕ) : ℤ) • lpT p q ν x ∈ latV (p + q) ν (weyl ℤ (p + q) (p + q) le_rfl ν) := by
  rw [latV, Submodule.mem_comap] at hx ⊢
  obtain ⟨f, hf, hfx⟩ := hx
  rw [GlobalTheory.StdDual.weylEqDualNabla (p + q) (p + q) le_rfl ν hν]
  refine ⟨(((c₁ * c₂ : ℕ) : ℤ) • lpT p q ν x).2, fun Q hQ => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hQ
  have hgQ : intQ (p + q) (p + q) g ∈ dualWeyl ℚ (p + q) (p + q) ν :=
    dualWeylMap ℤ ℚ (Int.castRingHom ℚ) (p + q) (p + q) ν g hg
  obtain ⟨z, hz⟩ := lp_ten_int p q ν hν c₁ c₂ hc₁ hc₂ _ _ (hLat p q ν g hg) (hLat p q ν f hf)
  refine ⟨z, ?_⟩
  have hK : lpK p q ν *
      (fockQ (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) (hw ℚ le_rfl (fun i => ν (Fin.castAdd q i))) *
        fockQ (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j))) (hw ℚ le_rfl (fun j => ν (Fin.natAdd p j)))) =
      fockQ (hw ℚ le_rfl ν) (hw ℚ le_rfl ν) := by
    have h1 := (lpHw_pos (fun i => ν (Fin.castAdd q i))).ne'
    have h2 := (lpHw_pos (fun j => ν (Fin.natAdd p j))).ne'
    rw [lpK]; field_simp
  have hs := lpT_spec p q ν ⟨intQ (p + q) (p + q) g, hgQ⟩ x
  rw [lpBeta_apply] at hs
  change fockQ (intQ (p + q) (p + q) g) (lpT p q ν x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) =
    lpK p q ν * lpTen p q (resT ℚ p q (intQ (p + q) (p + q) g)) (resT ℚ p q (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ)) at hs
  simp only [LinearMap.coe_restrictScalars, Submodule.coe_subtype] at hfx
  rw [← hfx] at hs
  simp only [LinearMap.coe_restrictScalars, Submodule.coe_subtype, Submodule.coe_smul_of_tower]
  rw [← Int.cast_smul_eq_zsmul ℚ, Formalism.CohomologicalDescent.LR.fock_smul_left, Formalism.CohomologicalDescent.LR.fock_symm, hs, ← hK]
  calc (((c₁ * c₂ : ℕ) : ℤ) : ℚ) * (lpK p q ν * lpTen p q _ _)
      = lpK p q ν * (((c₁ * c₂ : ℕ) : ℚ) * lpTen p q (resT ℚ p q (intQ (p + q) (p + q) g))
          (resT ℚ p q (intQ (p + q) (p + q) f))) := by push_cast; ring
    _ = _ := by rw [hz]; ring
end GlobalTheory.LeviCut
end
end
section
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
namespace GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
theorem leviProj_of : ResLat → ResHw → ResDer → LeviProj := by
  intro hLat hHw hDer p q ν hν c₁ c₂ hc₁ hc₂
  exact ⟨lpT p q ν, fun c hc d hd hcd => lp_comm hDer p q ν c d hc hd hcd,
    lp_lat hLat p q ν hν c₁ c₂ hc₁ hc₂, fun μ x hx hlt => lp_vanish hDer p q ν μ x hx hlt, lp_hw hHw p q ν hν⟩
end GlobalTheory.LeviCut
end
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.dualWeylLeviProjectionDenominators_of_hypotheses : GlobalTheory.LeviCut.ResLat → GlobalTheory.LeviCut.ResHw → GlobalTheory.LeviCut.ResDer → GlobalTheory.LeviCut.LeviProj := by
  first | exact @GlobalTheory.LeviCut.leviProj_of | exact GlobalTheory.LeviCut.leviProj_of | (intros; apply GlobalTheory.LeviCut.leviProj_of <;> assumption)
end
section
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
namespace GlobalTheory.LeviCut
theorem resHw_holds : ResHw := by
  intro p q ν hν
  rw [hw, map_prod, Fin.prod_univ_add]
  have e1 : ∀ i : Fin p, resT ℚ p q (lpMinor ℚ ((Fin.castAdd q i : ℕ) + 1) (by omega) (by omega) ^
      (ν (Fin.castAdd q i) - nuNext ν (Fin.castAdd q i))) =
      (lpMinor ℚ ((i : ℕ) + 1) (by omega) (by omega) ^ (ν (Fin.castAdd q i) - nuNext ν (Fin.castAdd q i))) ⊗ₜ[ℚ]
        (1 : MvPolynomial (Fin q × Fin q) ℚ) := by
    intro i
    rw [map_pow, resT_lpMinor_le p q _ _ _ (by simp <;> omega), Algebra.TensorProduct.tmul_pow, one_pow]
    rfl
  have e2 : ∀ j : Fin q, resT ℚ p q (lpMinor ℚ ((Fin.natAdd p j : ℕ) + 1) (by omega) (by omega) ^
      (ν (Fin.natAdd p j) - nuNext ν (Fin.natAdd p j))) =
      (lpMinor ℚ p le_rfl le_rfl ^ (ν (Fin.natAdd p j) - nuNext ν (Fin.natAdd p j))) ⊗ₜ[ℚ]
        (lpMinor ℚ ((j : ℕ) + 1) (by omega) (by omega) ^
          ((fun j => ν (Fin.natAdd p j)) j - nuNext (fun j => ν (Fin.natAdd p j)) j)) := by
    intro j
    rw [map_pow, resT_lpMinor_ge' p q _ ((j : ℕ) + 1) _ _ (by omega) (by simp <;> omega),
      Algebra.TensorProduct.tmul_pow, nuNext_natAdd]
  rw [Finset.prod_congr rfl fun i _ => e1 i, Finset.prod_congr rfl fun j _ => e2 j, prod_tmul_prod,
    prod_tmul_prod, Algebra.TensorProduct.tmul_mul_tmul, Finset.prod_const_one, one_mul,
    Finset.prod_pow_eq_pow_sum, hw_first p q ν hν]
  rfl
end GlobalTheory.LeviCut
end
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.dualWeyl_highest_weight_restriction_blockDiagonal : GlobalTheory.LeviCut.ResHw := by
  first | exact @GlobalTheory.LeviCut.resHw_holds | exact GlobalTheory.LeviCut.resHw_holds | (intros; apply GlobalTheory.LeviCut.resHw_holds <;> assumption)
end
section
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory.LeviCut.GridProof
theorem GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo (h1 : RankOne) (h2 : RankTwo) : GridInv := by
  intro W _ _ a b K D hD hB T hT
  have hcommG : ∀ c < a + b, Commute (D c c) (gridP D K a b a) := by
    intro c hc
    refine Commute.list_prod_right _ _ fun f hf => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_reverse, List.mem_range] at hi
    refine Commute.list_prod_right _ _ fun f hf => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_range'_1] at hj
    exact commute_diag_rootP hD K hc (by omega) (by omega)
  have hZ : ∀ c < a + b, D c c (gridP D K a b a T) = 0 :=
    fun c hc => zero_of_comm (hcommG c hc) (hT c hc c hc Iff.rfl)
  have hup : ∀ k, k + 1 < a + b → D k (k + 1) (gridP D K a b a T) = 0 := by
    intro k hk
    rcases lt_trichotomy (k + 1) a with hka | hka | hka
    ·
      have hT0 : PZ (a + b) D k T := ⟨fun c hc => hT c hc c hc Iff.rfl, hT k (by omega) (k + 1) hk (by omega)⟩
      refine (keeps_grid_pair (P := PZ (a + b) D k) (fun i => rowP D K i a b) k ?_ a (by omega) ?_ T hT0).2
      · exact keeps_rows_pair (rootP D K (k + 1)) (rootP D K k) b a
          (fun j hj1 hj2 => keeps_pair_twist hD hB h2 (by omega) (by omega))
          fun j j' h1 h2 h3 h4 h5 => commute_proj_proj
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (comm_off hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) _ _ _ _
      · intro m hm hmk hmk'
        exact keeps_range' _ _ _ fun j h1 h2 =>
          keeps_rootP_far hD K hk (by omega) (by omega) hmk hmk' (by omega) (by omega)
    ·
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      subst hka
      have e : gridP D K (k + 1) (b' + 1) (k + 1) =
          rootP D K k (k + 1) * (rowP D K k (k + 1 + 1) b' * gridP D K (k + 1) (b' + 1) k) := by
        unfold gridP
        rw [grid_succ]
        unfold rowP
        rw [List.range'_succ, List.map_cons, List.prod_cons, mul_assoc]
      have hcommR : ∀ c < k + 1 + (b' + 1), Commute (D c c) (rowP D K k (k + 1 + 1) b') := by
        intro c hc
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_range'_1] at hj
        exact commute_diag_rootP hD K hc (by omega) (by omega)
      have hcommG' : ∀ c < k + 1 + (b' + 1), Commute (D c c) (gridP D K (k + 1) (b' + 1) k) := by
        intro c hc
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_reverse, List.mem_range] at hi
        refine Commute.list_prod_right _ _ fun f hf => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
        rw [List.mem_range'_1] at hj
        exact commute_diag_rootP hD K hc (by omega) (by omega)
      have hU : ∀ c < k + 1 + (b' + 1),
          D c c ((rowP D K k (k + 1 + 1) b' * gridP D K (k + 1) (b' + 1) k) T) = 0 := by
        intro c hc
        rw [Module.End.mul_apply]
        exact zero_of_comm (hcommR c hc) (zero_of_comm (hcommG' c hc) (hT c hc c hc Iff.rfl))
      have := (h1 W (k + 1 + (b' + 1)) K D hD hB k (k + 1) (by omega) hk (by omega) _
        (hU k (by omega)) (hU (k + 1) hk)).1
      have e0 : k + 1 - k - 1 = 0 := by omega
      rw [e, Module.End.mul_apply]
      simpa only [rootP, e0] using this
    ·
      have hT0 : PZ (a + b) D k T := ⟨fun c hc => hT c hc c hc Iff.rfl, hT k (by omega) (k + 1) hk (by omega)⟩
      refine (keeps_grid (P := PZ (a + b) D k) (fun i => rowP D K i a b) a (fun i hi => ?_) T hT0).2
      exact keeps_range'_pair _ k (keeps_pair_row hD hB h2 hk (by omega)) b a (by omega) (by omega)
        fun m hm1 hm2 h3 h4 => keeps_rootP_far hD K hk (by omega) (by omega) (by omega) (by omega) h3 h4
  have hdown : ∀ k, k + 1 < a + b → D (k + 1) k (gridP D K a b a T) = 0 := fun k hk =>
    (h1 W (a + b) K D hD hB k (k + 1) (by omega) hk (by omega) _ (hZ k (by omega)) (hZ (k + 1) hk)).2 (hup k hk)
  exact fill hD _ hZ hup hdown
end
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.grid_invariance_of_rank_one_two : GlobalTheory.LeviCut.RankOne → GlobalTheory.LeviCut.RankTwo → GlobalTheory.LeviCut.GridInv := by
  first | exact @GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo | exact GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo | (intros; apply GlobalTheory.LeviCut.gridInv_of_rankOne_rankTwo <;> assumption)
end
section
open GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut.StepScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
theorem adjE_pow (E F H T : Module.End ℚ V) (v : V) (n : ℕ)
    (hEF : E * F - F * E = H) (hHF : H * F - F * H = -(F + F)) (hE : E v = 0) (hv : H v = (n : ℚ) • v)
    (hT : ∀ k : ℕ, 0 < k → T ((F ^ k) v) = 0) :
    ∀ k : ℕ, (∀ i, k < i → (((adj E) ^ k) T) ((F ^ i) v) = 0) ∧
      (((adj E) ^ k) T) ((F ^ k) v) =
        ((-1 : ℚ) ^ k * (k.factorial : ℚ) * ∏ t ∈ Finset.range k, ((n : ℚ) - t)) • T v := by
  have hEp := E_pow E F H v n hEF hHF hE hv
  intro k
  induction k with
  | zero =>
    refine ⟨fun i hi => ?_, by simp⟩
    simpa using hT i hi
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : ∀ y, (((adj E) ^ (k + 1)) T) y = E ((((adj E) ^ k) T) y) - (((adj E) ^ k) T) (E y) := by
      intro y
      rw [pow_succ', Module.End.mul_apply, adj_apply']
      simp [Module.End.mul_apply]
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hstep, hEp, map_smul, ih1 i' (by omega), ih1 (i' + 1) (by omega)]
      simp
    · rw [hstep, hEp, map_smul, ih1 (k + 1) (by omega), ih2, smul_smul, Finset.prod_range_succ,
        Nat.factorial_succ]
      simp only [map_zero, zero_sub]
      rw [← neg_smul]
      congr 1
      push_cast
      ring
end GlobalTheory.LeviCut.StepScalarProof
end
section
open GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut.StepScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
theorem stepScalar : StepScalar := by
  intro V _ _ E F H T v φ n K j hEF hHF hE hv hnK hφ hT
  have hA := adjE_pow E F H T v n hEF hHF hE hv hT
  have hB := phi_adjF_pow F φ hφ
  have hterm : ∀ k : ℕ, φ ((((adj F) ^ k * (adj E) ^ k) T) v) =
      (k.factorial : ℚ) * (∏ t ∈ Finset.range k, ((n : ℚ) - t)) * φ (T v) := by
    intro k
    rw [Module.End.mul_apply, hB, (hA k).2, map_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have hP : ∏ t ∈ Finset.range (K + 1), ((n : ℚ) - t) = 0 :=
    Finset.prod_eq_zero (i := n) (Finset.mem_range.2 (by omega)) (sub_self _)
  have hS := partial_sum n j K
  simp only [hP, mul_zero, zero_div, add_zero] at hS
  simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    hterm]
  have hc : ∀ k : ℕ, coef j k * ((k.factorial : ℚ) * (∏ t ∈ Finset.range k, ((n : ℚ) - t)) * φ (T v)) =
      (-1 : ℚ) ^ k * (j.factorial : ℚ) * (∏ t ∈ Finset.range k, ((n : ℚ) - t)) / ((k + j + 1).factorial : ℚ) *
        φ (T v) := by
    intro k
    have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((k + j + 1).factorial : ℚ) ≠ 0 := by positivity
    simp only [coef]
    field_simp
  simp only [hc, ← Finset.sum_mul]
  rw [mul_comm, ← mul_assoc, hS, one_mul]
end GlobalTheory.LeviCut.StepScalarProof
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.projector_value_highest_weight_vector : GlobalTheory.LeviCut.StepScalar := by
  first | exact @GlobalTheory.LeviCut.StepScalarProof.stepScalar | exact GlobalTheory.LeviCut.StepScalarProof.stepScalar | (intros; apply GlobalTheory.LeviCut.StepScalarProof.stepScalar <;> assumption)
end
section
open GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
open RankOnePf
theorem rankOne : RankOne := by
  intro W _ _ N K D hG hB o q ho hq hoq T hoT hqT
  have hqo : q ≠ o := Ne.symm hoq
  have hH : ∀ x, (D o o - D q q) x = D o o x - D q q x := fun x => rfl
  have hHT : (D o o - D q q) T = 0 := by rw [hH, hoT, hqT, sub_zero]
  have hXY : ∀ w, D o q (D q o w) = D q o (D o q w) + (D o o - D q q) w := by
    intro w
    have e := LinearMap.congr_fun (hG o q q o ho hq hq ho) w
    rw [if_pos (rfl : q = q), if_pos (rfl : o = o)] at e
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at e
    rw [hH]
    exact sub_eq_iff_eq_add'.mp e
  have hHX : ∀ w, (D o o - D q q) (D o q w) = D o q ((D o o - D q q) w) + (2 : ℚ) • D o q w := by
    intro w
    have e1 := LinearMap.congr_fun (hG o o o q ho ho ho hq) w
    rw [if_pos (rfl : o = o), if_neg hqo] at e1
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, sub_zero] at e1
    have e2 := LinearMap.congr_fun (hG q q o q hq hq ho hq) w
    rw [if_neg hqo, if_pos (rfl : q = q)] at e2
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, zero_sub, LinearMap.neg_apply] at e2
    rw [hH, hH, map_sub, sub_eq_iff_eq_add'.mp e1, sub_eq_iff_eq_add'.mp e2]
    module
  have hHY : ∀ w, (D o o - D q q) (D q o w) = D q o ((D o o - D q q) w) - (2 : ℚ) • D q o w := by
    intro w
    have e1 := LinearMap.congr_fun (hG o o q o ho ho hq ho) w
    rw [if_neg hoq, if_pos (rfl : o = o)] at e1
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, zero_sub, LinearMap.neg_apply] at e1
    have e2 := LinearMap.congr_fun (hG q q q o hq hq hq ho) w
    rw [if_pos (rfl : q = q), if_neg hoq] at e2
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, sub_zero] at e2
    rw [hH, hH, map_sub, sub_eq_iff_eq_add'.mp e1, sub_eq_iff_eq_add'.mp e2]
    module
  constructor
  ·
    have hterm : ∀ m : ℕ, D o q ((D q o ^ (m + 1)) ((D o q ^ (m + 1)) T)) =
        (D q o ^ (m + 1)) ((D o q ^ (m + 1 + 1)) T) +
          (((m + 1) * (m + 1 + 1) : ℕ) : ℚ) • (D q o ^ m) ((D o q ^ (m + 1)) T) := by
      intro m
      have hx : D o q ((D o q ^ (m + 1)) T) = (D o q ^ (m + 1 + 1)) T := by
        rw [pow_succ' (D o q) (m + 1), Module.End.mul_apply]
      rw [rankOne_X_Y_pow _ _ _ hXY hHY, rankOne_H_X_pow _ _ hHX, hHT, map_zero, zero_add, hx,
        map_smul]
      push_cast
      module
    have hsum : ∀ n : ℕ, D o q (∑ k ∈ Finset.range (n + 1), coef 0 k • (D q o ^ k) ((D o q ^ k) T)) =
        coef 0 n • (D q o ^ n) ((D o q ^ (n + 1)) T) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, map_add, ih, map_smul, hterm n]
        have hc := rankOne_coef_succ n
        rw [show coef 0 n = -(coef 0 (n + 1) * (((n + 1) * (n + 1 + 1) : ℕ) : ℚ)) by rw [hc, neg_neg]]
        module
    have hXK : (D o q ^ (K + 1)) T = 0 := by
      refine hB o ho q hq ((2 * (K + 1) : ℕ) : ℤ) _ ?_ (by push_cast; omega)
      have h := rankOne_H_X_pow _ _ hHX (K + 1) T
      rw [hHT, map_zero, zero_add, hH] at h
      rw [Int.cast_natCast]
      exact h
    have hp : proj K 0 (D o q) (D q o) T =
        ∑ k ∈ Finset.range (K + 1), coef 0 k • (D q o ^ k) ((D o q ^ k) T) := by
      simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    rw [hp, hsum K, hXK, map_zero, smul_zero]
  ·
    intro hXT
    have hYterm : ∀ k : ℕ, D o q ((D q o ^ (k + 1)) T) = -((((k + 1) * k : ℕ) : ℚ)) • (D q o ^ k) T := by
      intro k
      rw [rankOne_X_Y_pow _ _ _ hXY hHY, hXT, hHT, map_zero, map_zero, smul_zero, add_zero, zero_sub,
        neg_smul]
    have hYK : (D q o ^ (K + 1)) T = 0 := by
      refine hB q hq o ho ((2 * (K + 1) : ℕ) : ℤ) _ ?_ (by push_cast; omega)
      have h := rankOne_H_Y_pow _ _ hHY (K + 1) T
      rw [hHT, map_zero, zero_sub, hH] at h
      rw [Int.cast_natCast, ← neg_sub, h, neg_neg]
    have hdesc : ∀ d i : ℕ, i + d = K → (D q o ^ (i + 1)) T = 0 := by
      intro d
      induction d with
      | zero =>
        intro i hi
        rw [add_zero] at hi
        subst hi
        exact hYK
      | succ d ih =>
        intro i hi
        have h2 := ih (i + 1) (by omega)
        have h3 := hYterm (i + 1)
        rw [h2, map_zero] at h3
        rcases smul_eq_zero.mp h3.symm with h | h
        · exfalso
          have : ((((i + 1 + 1) * (i + 1) : ℕ) : ℚ)) ≠ 0 := by positivity
          exact this (neg_eq_zero.mp h)
        · exact h
    have := hdesc K 0 (by omega)
    simpa using this
end GlobalTheory.LeviCut
end
section
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.rank_one_projector_weight_zero_invariance : GlobalTheory.LeviCut.RankOne := by
  first | exact @GlobalTheory.LeviCut.rankOne | exact GlobalTheory.LeviCut.rankOne | (intros; apply GlobalTheory.LeviCut.rankOne <;> assumption)
end
section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LA
noncomputable section
namespace GlobalTheory.LeviCut
theorem exCut : Formalism.CohomologicalDescent.E.ExCut :=
  ExCut₂ (GlobalTheory.T.grid_invariance_of_rank_one_two GlobalTheory.T.rank_one_projector_weight_zero_invariance GlobalTheory.T.rank_two_consecutive_projector_invariance) GlobalTheory.T.adjoint_action_endomorphism_weight_bound (GlobalTheory.T.projectorGridScalar_of_projectorScalar GlobalTheory.T.projector_value_highest_weight_vector) GlobalTheory.T.projector_grid_denominator_bound
    GlobalTheory.T.dualWeylModuleStructureGl_proof GlobalTheory.T.dualWeylWeightSpreadBound_proof GlobalTheory.T.dualWeyl_schur_endomorphism
    (GlobalTheory.T.dualWeylLeviProjectionDenominators_of_hypotheses (GlobalTheory.T.dualWeylRestrictionLatticeTensor_of_substitutionStable GlobalTheory.T.dualWeylLattice_subst_increasing_map_stable) GlobalTheory.T.dualWeyl_highest_weight_restriction_blockDiagonal GlobalTheory.T.dualWeyl_restriction_rowOperators) GlobalTheory.T.beta_integral_denominator_bound
end GlobalTheory.LeviCut
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
set_option maxHeartbeats 1000000
theorem solution : Formalism.CohomologicalDescent.E.ExCut := by
  first | exact @GlobalTheory.LeviCut.exCut | exact GlobalTheory.LeviCut.exCut | (intros; apply GlobalTheory.LeviCut.exCut <;> assumption)
