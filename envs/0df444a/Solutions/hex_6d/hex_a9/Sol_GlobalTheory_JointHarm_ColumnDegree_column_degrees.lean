-- Prove2me | solution 1 for GlobalTheory.JointHarm.ColumnDegree.column_degrees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:36:09.817317+00:00
-- url     : https://prove2.me/submissions/324ed921-c2c1-43bc-8252-fcb13d26911e

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimirStatement
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Theorems.hex_60.hex_76.Thm_GlobalTheory_JointHarm_ColumnDegree_colOp_mem
import Theorems.hex_0d.hex_e2.Thm_GlobalTheory_JointHarm_ColumnDegree_rowOp_mem
import Theorems.hex_34.hex_9f.Thm_GlobalTheory_JointHarm_ColumnDegree_harmonic_rowOp
import Theorems.hex_1f.hex_52.Thm_GlobalTheory_JointHarm_ColumnDegree_coeff_euler
import Theorems.hex_1d.hex_2c.Thm_GlobalTheory_JointHarm_ColumnDegree_commute_euler
import Theorems.hex_41.hex_37.Thm_GlobalTheory_JointHarm_ColumnDegree_weight_nat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_ae.Thm_GlobalTheory_Capelli_colOp_apply
import Theorems.hex_e5.hex_b3.Thm_GlobalTheory_Capelli_commute_rowOp_left_mixedOp
import Theorems.hex_11.hex_11.Thm_GlobalTheory_Capelli_commute_rowOp_right_mixedOp
import Theorems.hex_80.hex_a6.Thm_GlobalTheory_Capelli_commute_rowOp_rowOp
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply
import Theorems.hex_36.hex_80.Thm_GlobalTheory_Capelli_mixedOp_lie
import Theorems.hex_5e.hex_5a.Thm_GlobalTheory_Capelli_pderiv_swap
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_b9.hex_e1.Thm_GlobalTheory_Capelli_rowOp_lie
import Theorems.hex_8a.hex_5c.Thm_GlobalTheory_JointHarm_colOp_monomial
import Theorems.hex_61.hex_0f.Thm_GlobalTheory_JointHarm_exists_highest_pair
import Theorems.hex_4e.hex_d8.Thm_GlobalTheory_JointHarm_iSup_eigenspace_eq_top
import Theorems.hex_be.hex_38.Thm_GlobalTheory_JointHarm_rowOp_monomial
import Theorems.hex_7c.hex_fb.Thm_GlobalTheory_T_sum_row_degree_eq_of_harmonic_highest_casimir
import Theorems.hex_f5.hex_f5.Thm_GlobalTheory_highest_weight_antitone
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
namespace GlobalTheory.JointHarm.ColumnDegree
private theorem coeff_apply_of_diagonal_on_monomials' {σ : Type} (g : Module.End ℂ (MvPolynomial σ ℂ))
    (w : (σ →₀ ℕ) → ℂ) (hg : ∀ u, g (monomial u 1) = w u • monomial u 1) (m : σ →₀ ℕ)
    (Q : MvPolynomial σ ℂ) : coeff m (g Q) = w m * coeff m Q := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial u c =>
    have hc : (monomial u c : MvPolynomial σ ℂ) = c • monomial u 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hc, map_smul, hg, smul_smul]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]
end GlobalTheory.JointHarm.ColumnDegree
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.ColumnDegree
namespace GlobalTheory.JointHarm.ColumnDegree
theorem _root_.solution (σ : Type) [Fintype σ] [DecidableEq σ] (k l n : ℕ)
    (z : Fin k × Fin n → σ) (y : Fin l × Fin n → σ) (hz : Function.Injective z)
    (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w) (P : MvPolynomial σ ℂ) (κ : Fin n → ℤ)
    (hP0 : P ≠ 0) (hharm : ∀ i j, ∑ t, pderiv (z (i, t)) (pderiv (y (j, t)) P) = 0)
    (hup : ∀ i j, i < j → mixedOp ℂ z y i j P = 0)
    (hwt : ∀ t, mixedOp ℂ z y t t P = (κ t : ℂ) • P) :
    Antitone κ ∧ ∀ m ∈ P.support, ∀ t, ∑ i, (m (z (i, t)) : ℤ) = max (κ t) 0 ∧
      ∑ j, (m (y (j, t)) : ℤ) = max (-κ t) 0 := by
  classical
  have hPV : P ∈ restrictTotalDegree σ ℂ P.totalDegree := by rw [mem_restrictTotalDegree]
  have hmixV : ∀ i j, ∀ Q ∈ restrictTotalDegree σ ℂ P.totalDegree,
      mixedOp ℂ z y i j Q ∈ restrictTotalDegree σ ℂ P.totalDegree := by
    intro i j Q hQ
    rw [mixedOp_apply, ← colOp_apply (K := ℂ) z i j Q, ← colOp_apply (K := ℂ) y j i Q]
    exact Submodule.sub_mem _ (colOp_mem z i j _ Q hQ) (colOp_mem y j i _ Q hQ)
  have hκ : Antitone κ :=
    highest_weight_antitone (mixedOp ℂ z y) (mixedOp_lie z hz y hy hzy)
      (restrictTotalDegree σ ℂ P.totalDegree) hmixV P hPV hP0 κ hup hwt

  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (MvPolynomial σ ℂ), ∀ Q, Q ∈ W ↔
      (Q ∈ restrictTotalDegree σ ℂ P.totalDegree ∧
        (∀ i j, ∑ t, pderiv (z (i, t)) (pderiv (y (j, t)) Q) = 0) ∧
        (∀ i j, i < j → mixedOp ℂ z y i j Q = 0) ∧ ∀ t, mixedOp ℂ z y t t Q = (κ t : ℂ) • Q) :=
    ⟨{ carrier := {Q | Q ∈ restrictTotalDegree σ ℂ P.totalDegree ∧
          (∀ i j, ∑ t, pderiv (z (i, t)) (pderiv (y (j, t)) Q) = 0) ∧
          (∀ i j, i < j → mixedOp ℂ z y i j Q = 0) ∧ ∀ t, mixedOp ℂ z y t t Q = (κ t : ℂ) • Q}
       add_mem' := by
         rintro Q R ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
         refine ⟨Submodule.add_mem _ h1 g1, fun i j => ?_, fun i j hij => ?_, fun t => ?_⟩
         · simp only [map_add, Finset.sum_add_distrib, h2 i j, g2 i j, add_zero]
         · rw [map_add, h3 i j hij, g3 i j hij, add_zero]
         · rw [map_add, h4 t, g4 t, smul_add]
       zero_mem' := ⟨Submodule.zero_mem _, fun i j => by simp, fun i j _ => map_zero _,
         fun t => by simp⟩
       smul_mem' := by
         rintro c Q ⟨h1, h2, h3, h4⟩
         refine ⟨Submodule.smul_mem _ c h1, fun i j => ?_, fun i j hij => ?_, fun t => ?_⟩
         · simp only [Derivation.map_smul, ← Finset.smul_sum, h2 i j, smul_zero]
         · rw [map_smul, h3 i j hij, smul_zero]
         · rw [map_smul, h4 t, smul_comm] }, fun Q => Iff.rfl⟩
  have hPW : P ∈ W := (hW P).2 ⟨hPV, hharm, hup, hwt⟩
  have hWz : ∀ a b, ∀ Q ∈ W, rowOp ℂ z a b Q ∈ W := by
    intro a b Q hQ
    obtain ⟨h1, h2, h3, h4⟩ := (hW Q).1 hQ
    refine (hW _).2 ⟨rowOp_mem z a b _ Q h1, fun i j => harmonic_rowOp z y hz hzy Q h2 a b i j,
      fun i j hij => ?_, fun t => ?_⟩
    · rw [← Module.End.mul_apply, ← (commute_rowOp_left_mixedOp z hz y hzy a b i j).eq,
        Module.End.mul_apply, h3 i j hij, map_zero]
    · rw [← Module.End.mul_apply, ← (commute_rowOp_left_mixedOp z hz y hzy a b t t).eq,
        Module.End.mul_apply, h4 t, map_smul]
  have hWy : ∀ a b, ∀ Q ∈ W, rowOp ℂ y a b Q ∈ W := by
    intro a b Q hQ
    obtain ⟨h1, h2, h3, h4⟩ := (hW Q).1 hQ
    have h2' : ∀ i j, ∑ t, pderiv (y (i, t)) (pderiv (z (j, t)) Q) = 0 := by
      intro i j
      rw [← h2 j i]
      exact Finset.sum_congr rfl fun t _ => pderiv_swap _ _ _
    refine (hW _).2 ⟨rowOp_mem y a b _ Q h1, fun i j => ?_, fun i j hij => ?_, fun t => ?_⟩
    · rw [← harmonic_rowOp y z hy (fun u w h => hzy w u h.symm) Q h2' a b j i]
      exact Finset.sum_congr rfl fun t _ => pderiv_swap _ _ _
    · rw [← Module.End.mul_apply, ← (commute_rowOp_right_mixedOp z y hy hzy a b i j).eq,
        Module.End.mul_apply, h3 i j hij, map_zero]
    · rw [← Module.End.mul_apply, ← (commute_rowOp_right_mixedOp z y hy hzy a b t t).eq,
        Module.End.mul_apply, h4 t, map_smul]

  obtain ⟨E, hE⟩ : ∃ E : Module.End ℂ (MvPolynomial σ ℂ), E = ∑ i, rowOp ℂ z i i := ⟨_, rfl⟩
  obtain ⟨zdeg, hzdeg⟩ : ∃ f : (σ →₀ ℕ) → ℤ, ∀ m, f m = ∑ i, ∑ t, (m (z (i, t)) : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hcoeffE : ∀ m Q, coeff m (E Q) = (zdeg m : ℂ) * coeff m Q := by
    intro m Q
    rw [hE, hzdeg]
    exact coeff_euler z m Q
  have hWE : ∀ Q ∈ W, E Q ∈ W := by
    intro Q hQ
    rw [hE, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => hWz i i Q hQ

  have hkey : ∀ Q ∈ W, Q ≠ 0 → ∀ μ : ℂ, E Q = μ • Q → μ = ((∑ t, max (κ t) 0 : ℤ) : ℂ) := by
    intro Q hQW hQ0 μ hμ
    obtain ⟨W', hW'⟩ : ∃ W' : Submodule ℂ (MvPolynomial σ ℂ), ∀ R, R ∈ W' ↔ (R ∈ W ∧ E R = μ • R) :=
      ⟨{ carrier := {R | R ∈ W ∧ E R = μ • R}
         add_mem' := by
           rintro R R' ⟨h1, h2⟩ ⟨g1, g2⟩
           exact ⟨W.add_mem h1 g1, by rw [map_add, h2, g2, smul_add]⟩
         zero_mem' := ⟨W.zero_mem, by simp⟩
         smul_mem' := by
           rintro c R ⟨h1, h2⟩
           exact ⟨W.smul_mem c h1, by rw [map_smul, h2, smul_comm]⟩ }, fun R => Iff.rfl⟩
    have hW'V : W' ≤ restrictTotalDegree σ ℂ P.totalDegree := fun R hR =>
      ((hW R).1 ((hW' R).1 hR).1).1
    have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_of_le hW'V
    have hEz : ∀ a b, Commute E (rowOp ℂ z a b) := by
      intro a b; rw [hE]; exact commute_euler z hz a b
    have hEy : ∀ a b, Commute E (rowOp ℂ y a b) := by
      intro a b; rw [hE]
      exact Commute.sum_left _ _ _ fun i _ => commute_rowOp_rowOp z y hzy i i a b
    have hW'z : ∀ a b, ∀ R ∈ W', rowOp ℂ z a b R ∈ W' := by
      intro a b R hR
      obtain ⟨h1, h2⟩ := (hW' R).1 hR
      refine (hW' _).2 ⟨hWz a b R h1, ?_⟩
      rw [← Module.End.mul_apply, (hEz a b).eq, Module.End.mul_apply, h2, map_smul]
    have hW'y : ∀ a b, ∀ R ∈ W', rowOp ℂ y a b R ∈ W' := by
      intro a b R hR
      obtain ⟨h1, h2⟩ := (hW' R).1 hR
      refine (hW' _).2 ⟨hWy a b R h1, ?_⟩
      rw [← Module.End.mul_apply, (hEy a b).eq, Module.End.mul_apply, h2, map_smul]
    have hQW' : Q ∈ W' := (hW' Q).2 ⟨hQW, hμ⟩
    have hW'0 : W' ≠ ⊥ := by
      intro h
      rw [h] at hQW'
      exact hQ0 ((Submodule.mem_bot ℂ).1 hQW')
    obtain ⟨v, hvW, hv0, hvz, hvy, a, b, ha, hb⟩ :=
      exists_highest_pair (rowOp ℂ z) (rowOp ℂ y) (rowOp_lie z hz) (rowOp_lie y hy)
        (commute_rowOp_rowOp z y hzy)
        (iSup_eigenspace_eq_top (fun i => rowOp ℂ z i i) (fun m i => ∑ t, (m (z (i, t)) : ℤ))
          (fun m i => rowOp_monomial z i m))
        (iSup_eigenspace_eq_top (fun i => rowOp ℂ y i i) (fun m i => ∑ t, (m (y (i, t)) : ℤ))
          (fun m i => rowOp_monomial y i m))
        W' hW'z hW'y hW'0
    obtain ⟨hvW1, hvE⟩ := (hW' v).1 hvW
    obtain ⟨-, hvH, hvU, hvK⟩ := (hW v).1 hvW1
    obtain ⟨a', ha'⟩ := weight_nat z v hv0 a ha
    obtain ⟨b', hb'⟩ := weight_nat y v hv0 b hb
    have haa : Antitone a := highest_weight_antitone (rowOp ℂ z) (rowOp_lie z hz) W' hW'z v hvW hv0 a hvz ha
    have hbb : Antitone b := highest_weight_antitone (rowOp ℂ y) (rowOp_lie y hy) W' hW'y v hvW hv0 b hvy hb
    have ha'a : Antitone a' := fun i j hij => by
      have h := haa hij
      rw [← ha' i, ← ha' j] at h
      exact_mod_cast h
    have hb'b : Antitone b' := fun i j hij => by
      have h := hbb hij
      rw [← hb' i, ← hb' j] at h
      exact_mod_cast h
    have hza : ∀ i, rowOp ℂ z i i v = (a' i : ℂ) • v := fun i => by
      rw [ha i, ← ha' i, Int.cast_natCast]
    have hyb : ∀ i, rowOp ℂ y i i v = (b' i : ℂ) • v := fun i => by
      rw [hb i, ← hb' i, Int.cast_natCast]
    have hT := GlobalTheory.T.sum_row_degree_eq_of_harmonic_highest_casimir σ k l n z y hz hy hzy v a' b' κ hv0 ha'a hb'b hκ hvz hza hvy hyb hvH hvU hvK
    have hEv : E v = ((∑ i, (a' i : ℤ) : ℤ) : ℂ) • v := by
      rw [hE, LinearMap.sum_apply]
      simp only [hza]
      rw [← Finset.sum_smul]
      push_cast
      rfl
    have hzero : (μ - ((∑ i, (a' i : ℤ) : ℤ) : ℂ)) • v = 0 := by
      rw [sub_smul, ← hvE, hEv, sub_self]
    rcases smul_eq_zero.1 hzero with h | h
    · rw [← hT]; exact sub_eq_zero.1 h
    · exact absurd h hv0

  have hdeg : ∀ m ∈ P.support, zdeg m = ∑ t, max (κ t) 0 := by
    intro m0 hm0
    by_contra hne
    have hiter : ∀ s : Finset ℤ, ∃ Q ∈ W, ∀ m,
        coeff m Q = (∏ D ∈ s, ((zdeg m : ℂ) - (D : ℂ))) * coeff m P := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨P, hPW, fun m => by simp⟩
      | insert D s hD ih =>
        obtain ⟨Q, hQW, hQ⟩ := ih
        refine ⟨E Q - (D : ℂ) • Q, W.sub_mem (hWE Q hQW) (W.smul_mem _ hQW), fun m => ?_⟩
        rw [coeff_sub, coeff_smul, hcoeffE, hQ, Finset.prod_insert hD, smul_eq_mul]
        ring
    obtain ⟨Q, hQW, hQ⟩ := hiter ((P.support.image zdeg).erase (zdeg m0))
    have hQm0 : coeff m0 Q ≠ 0 := by
      rw [hQ]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun D hD => sub_ne_zero.2 ?_)
        (mem_support_iff.1 hm0)
      intro h
      exact (Finset.mem_erase.1 hD).1 (by exact_mod_cast h.symm)
    have hQ0 : Q ≠ 0 := fun h => hQm0 (by rw [h, coeff_zero])
    have hEQ : E Q = (zdeg m0 : ℂ) • Q := by
      ext m
      rw [hcoeffE, coeff_smul, smul_eq_mul]
      by_cases hm : coeff m Q = 0
      · rw [hm, mul_zero, mul_zero]
      · have hmP : m ∈ P.support := by
          rw [mem_support_iff]
          intro h
          apply hm
          rw [hQ, h, mul_zero]
        have hmm : zdeg m = zdeg m0 := by
          by_contra hne'
          apply hm
          rw [hQ]
          refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := zdeg m)
            (f := fun D : ℤ => (zdeg m : ℂ) - (D : ℂ))
            (Finset.mem_erase.2 ⟨hne', Finset.mem_image_of_mem _ hmP⟩) (sub_self (zdeg m : ℂ))) _
        rw [hmm]
    exact hne (by exact_mod_cast hkey Q hQW hQ0 _ hEQ)
  refine ⟨hκ, fun m hm t => ?_⟩
  have hcol : ∀ t, (∑ i, (m (z (i, t)) : ℤ)) - ∑ j, (m (y (j, t)) : ℤ) = κ t := by
    intro t
    have h1 : coeff m (mixedOp ℂ z y t t P) =
        (((∑ i, (m (z (i, t)) : ℤ)) - ∑ j, (m (y (j, t)) : ℤ) : ℤ) : ℂ) * coeff m P := by
      refine coeff_apply_of_diagonal_on_monomials' _
        (fun u => (((∑ i, (u (z (i, t)) : ℤ)) - ∑ j, (u (y (j, t)) : ℤ) : ℤ) : ℂ))
        (fun u => ?_) m P
      rw [mixedOp_apply, ← colOp_apply (K := ℂ) z t t, ← colOp_apply (K := ℂ) y t t,
        colOp_monomial, colOp_monomial, ← sub_smul]
      push_cast
      rfl
    rw [hwt t, coeff_smul, smul_eq_mul] at h1
    have hc : coeff m P ≠ 0 := mem_support_iff.1 hm
    exact_mod_cast (mul_right_cancel₀ hc h1).symm
  have hsum : ∑ t, (∑ i, (m (z (i, t)) : ℤ)) = ∑ t, max (κ t) 0 := by
    rw [Finset.sum_comm, ← hzdeg]
    exact hdeg m hm
  have hle : ∀ t ∈ (Finset.univ : Finset (Fin n)), max (κ t) 0 ≤ ∑ i, (m (z (i, t)) : ℤ) := by
    intro t _
    have h0 : 0 ≤ ∑ j, (m (y (j, t)) : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h0' : 0 ≤ ∑ i, (m (z (i, t)) : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h := hcol t
    exact max_le (by linarith) h0'
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum.symm t (Finset.mem_univ t)
  have h := hcol t
  refine ⟨heq.symm, ?_⟩
  rcases le_total 0 (κ t) with hk | hk
  · rw [max_eq_left hk] at heq
    rw [max_eq_right (by linarith)]
    linarith
  · rw [max_eq_right hk] at heq
    rw [max_eq_left (by linarith)]
    linarith
end GlobalTheory.JointHarm.ColumnDegree
