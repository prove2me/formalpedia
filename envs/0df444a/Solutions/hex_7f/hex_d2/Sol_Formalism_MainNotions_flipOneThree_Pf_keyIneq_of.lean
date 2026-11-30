-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.keyIneq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:40:46.037386+00:00
-- url     : https://prove2.me/submissions/6dc33dd6-192f-4032-98ab-302cdaa0025f

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Theorems.hex_78.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_flattened_weight_dominant
import Theorems.hex_5f.hex_08.Thm_Formalism_MainNotions_flipOneThree_Pf_factorization_bound_mono_level
import Theorems.hex_f0.hex_4a.Thm_Formalism_MainNotions_flipOneThree_Pf_infimum_kappa_le_of_rho_bound
import Theorems.hex_9b.hex_02.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_dimensions_flattened_weights
import Theorems.hex_16.hex_f9.Thm_Formalism_MainNotions_flipOneThree_Pf_initial_level_shift_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (K : Cst) (hA : K.admitted D) (h61a : RhoSumLowerBoundEdge) (h60ab : RhoUpperBoundSmallDepth) (hE : RestEdge)
    (hD : RestDims) (X : Dat) (hF : FixedWeightNumericalFacts K X) (R : RS X.p X.n') : KeyIneq K X R := by
  intro A hAm B hBm
  have hAw : ∀ s, A s ∈ X.WaP K := fun s => (Fintype.mem_piFinset.1 hAm) s
  have hBw : ∀ s, B s ∈ X.WbP K := fun s => (Fintype.mem_piFinset.1 hBm) s
  have hD1nn : 0 ≤ X.D1 K := by
    unfold Dat.D1
    have := hF.d0nn
    positivity
  have hp1 : 1 ≤ X.p := R.std.1.prime.one_lt.le

  obtain ⟨e₀, he₀⟩ : ∃ e : Edge R.W R.Qq (X.m + 1), IsEdge X.p X.n' 1 e := by
    by_contra hne
    push Not at hne
    have h1 := h60ab X.p X.n' R X.m (flatW X.m A B) (flattened_weight_dominant _ _ _) 0 X.c4
      (⌈dL R (flatW X.m A B)⌉₊ + 1) (X.D1 K) hD1nn hF.d1 (fun e he => absurd he (hne e))
    have h2 := Nat.le_ceil (dL R (flatW X.m A B))
    push_cast at h1
    linarith

  have hWin : WinX X.TT X.m X.Y X.a X.bl X.bu (2 * cleaningBudget K.C₀ X.m X.N₁ X.a X.b') (2 * cleaningBudget K.C₀ X.m X.N₁ X.a X.b')
      (ex A) (ex B) := by
    constructor
    · intro s hs
      have h1 := Finset.mem_Icc.1 (hAw ⟨s, hs⟩)
      have h2 : ex A s = A ⟨s, hs⟩ := by simp [ex, hs]
      rw [h2]
      refine ⟨by exact_mod_cast h1.1, ?_⟩
      have h3 : (A ⟨s, hs⟩ : ℝ) ≤ ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) := by exact_mod_cast h1.2
      exact le_trans h3 hF.winA
    · intro s hs
      have h1 := Finset.mem_Icc.1 (hBw ⟨s, hs⟩)
      have h2 : ex B s = B ⟨s, hs⟩ := by simp [ex, hs]
      rw [h2]
      refine ⟨?_, ?_⟩
      · have h3 : (X.lb : ℝ) ≤ B ⟨s, hs⟩ := by exact_mod_cast h1.1
        exact le_trans (Nat.le_ceil _) h3
      · have h3 : (B ⟨s, hs⟩ : ℝ) ≤ ((X.ub + X.Jn K + X.ccl : ℕ) : ℝ) := by exact_mod_cast h1.2
        exact le_trans h3 hF.winB
  have hrho := hA.2.1 X.p R.W R.Qq R.O R.Kf R.ι R.σ R.jO R.w X.n' X.m X.TT X.G' X.N₁ X.Y (X.Yb / 2) X.a X.b' X.bl
    X.bu X.ccl X.Dp X.cStar (ex A) (ex B) X.c4 R.std hF.hyp' hWin hF.cb hF.d0 e₀ he₀
  have hdeg : ∀ s, A s + B s + 1 ≤ 8 * X.a := by
    intro s
    have h1 := (Finset.mem_Icc.1 (hAw s)).2
    have h2 := (Finset.mem_Icc.1 (hBw s)).2
    have h3 := hF.deg8
    omega
  obtain ⟨n, hn, hX⟩ := h61a X.p X.n' R X.m hF.m2 X.TT X.a A B hdeg _ X.c4 _ _ e₀ he₀ hF.d0nn hrho
  set t₁ : ℕ := ⌊t0I K.C₀ K.Ct X.p X.m X.TT X.G' X.N₁ X.a X.b' X.c4 (ex A) (ex B)⌋₊ with ht₁
  have hall : ∀ j : X.TT → ℕ, (∀ s, j s ≤ min (A s) (B s)) → ∀ e, IsEdge X.p X.n' 1 e →
      FacL R (flatW X.m (fun s => A s - j s) (fun s => B s - j s)) t₁ X.c4 e (n j) (X.D1 K) :=
    fun j hj e he => hE X.p X.n' R X.m _ (flattened_weight_dominant _ _ _) t₁ X.c4 (n j) _ e₀ e he₀ he (hn j hj)
  have hle : ∀ j : X.TT → ℕ, (∀ s, j s ≤ min (A s) (B s)) →
      (n j : ℝ) ≤ dL R (flatW X.m (fun s => A s - j s) (fun s => B s - j s)) :=
    fun j hj => h60ab X.p X.n' R X.m _ (flattened_weight_dominant _ _ _) t₁ X.c4 (n j) (X.D1 K) hD1nn hF.d1 (hall j hj)
  have hsmall : ∀ j : X.TT → ℕ, (∀ s, j s ≤ X.Jn K) → ∀ s, j s ≤ min (A s) (B s) := by
    intro j hj s
    have h1 := (Finset.mem_Icc.1 (hAw s)).1
    have h2 := (Finset.mem_Icc.1 (hBw s)).1
    have h3 := hF.jA
    have h4 := hF.jB
    have h5 := hj s
    exact le_min (by omega) (by omega)
  have hle2 : ∀ j : X.TT → ℕ, (∀ s, j s ≤ X.Jn K) →
      (n j : ℝ) ≤ (1 - X.kF K R (fun s => A s - j s) (fun s => B s - j s)) *
        dL R (flatW X.m (fun s => A s - j s) (fun s => B s - j s)) := by
    intro j hj
    have hj' := hsmall j hj
    have h1 := hle j hj'
    set d := dL R (flatW X.m (fun s => A s - j s) (fun s => B s - j s)) with hd
    rcases (le_trans (Nat.cast_nonneg (n j)) h1).eq_or_lt with h0 | hpos
    · rw [← h0] at h1 ⊢
      simpa using h1
    · have ht : t₁ ≤ X.tStar K (fun s => A s - j s) (fun s => B s - j s) := by
        have h7 := initial_level_shift_bound X hF.hyp'.2.2.2.1 K hp1 hF.j0nn A B j hj
        unfold Dat.tStar
        exact le_trans (Nat.floor_le_floor h7) (Nat.floor_le_ceil _)
      have hk := infimum_kappa_le_of_rho_bound X K R (fun s => A s - j s) (fun s => B s - j s) (1 - (n j : ℝ) / d)
        (by
          have : (n j : ℝ) / d ≤ 1 := (div_le_one hpos).2 h1
          linarith)
        (fun e he => ⟨n j, by
          rw [← hd]
          have : (1 - (1 - (n j : ℝ) / d)) * d = n j := by
            field_simp
            ring
          rw [this], factorization_bound_mono_level R _ ht _ e (hall j hj' e he)⟩)
      have h2 : (n j : ℝ) / d ≤ 1 - X.kF K R (fun s => A s - j s) (fun s => B s - j s) := by linarith
      exact (div_le_iff₀ hpos).1 h2

  classical
  set S := Fintype.piFinset (fun s : X.TT => Finset.range (min (A s) (B s) + 1)) with hSdef
  set S' := Fintype.piFinset (fun _ : X.TT => Finset.range (X.Jn K + 1)) with hS'def
  have hmemS : ∀ j, j ∈ S → ∀ s, j s ≤ min (A s) (B s) := fun j hj s =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hj s))
  have hmemS' : ∀ j, j ∈ S' → ∀ s, j s ≤ X.Jn K := fun j hj s =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hj s))
  have hsub : S' ⊆ S := by
    intro j hj
    refine Fintype.mem_piFinset.2 fun s => Finset.mem_range.2 (Nat.lt_succ_iff.2 (hsmall j (hmemS' j hj) s))
  have hsum : ∑ j ∈ S, (n j : ℝ) ≤ ∑ j ∈ S, (dL R (flatW X.m (fun s => A s - j s) (fun s => B s - j s)) -
      (if j ∈ S' then X.kF K R (fun s => A s - j s) (fun s => B s - j s) *
        dL R (flatW X.m (fun s => A s - j s) (fun s => B s - j s)) else 0)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hj' : j ∈ S'
    · simp only [hj', if_true]
      have := hle2 j (hmemS' j hj')
      linarith
    · simp only [hj', if_false, sub_zero]
      exact hle j (hmemS j hj)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub,
    sum_dimensions_flattened_weights hD R X.m (le_trans (by norm_num) hF.m2) X.TT A B] at hsum
  have hX' := le_trans hX hsum
  unfold Dat.kx
  set Hd := (dimHH (m := X.m) R.Kf X.TT (ex A) (ex B) : ℝ) / gaussianNumber (X.p ^ X.n') (X.m + 1) with hHd
  rw [mul_div_assoc, ← hHd] at hX'
  linarith [hX']
end Formalism.MainNotions.flipOneThree.Pf
