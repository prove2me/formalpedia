-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.mean_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:30.328777+00:00
-- url     : https://prove2.me/submissions/b85a82ac-94fc-41f0-b3dc-bba9f473de0a

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
import Theorems.hex_e5.hex_1b.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_pi_cast
import Theorems.hex_d9.hex_58.Thm_Formalism_MainNotions_flipOneThree_Pf_card_Icc_cast
import Theorems.hex_d8.hex_5e.Thm_Formalism_MainNotions_flipOneThree_Pf_ceil_cast
import Theorems.hex_fe.hex_60.Thm_Formalism_MainNotions_flipOneThree_Pf_floor_cast
import Theorems.hex_7b.hex_1d.Thm_Formalism_MainNotions_flipOneThree_Pf_kText_cast
import Theorems.hex_7a.hex_8e.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_of_meanN
import Theorems.hex_2b.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_first
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


section
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
private theorem sum_piFinset_Icc_shift_eq {ι : Type} [Fintype ι] [DecidableEq ι] (lo hi c : ℕ) (g : (ι → ℕ) → ℝ) :
    ∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc lo hi), g (fun s => A s + c) =
      ∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (lo + c) (hi + c)), g A := by
  refine Finset.sum_nbij' (fun A s => A s + c) (fun A s => A s - c) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc] at hA ⊢
    intro s
    have := hA s
    omega
  · intro A hA
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc] at hA ⊢
    intro s
    have := hA s
    omega
  · intro A _
    funext s
    show A s + c - c = A s
    omega
  · intro A hA
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc] at hA
    funext s
    have := hA s
    show A s - c + c = A s
    omega
  · intro A _
    rfl
end Formalism.MainNotions.flipOneThree.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (K : Cst) (hKp : K.Pos) (X : Dat) (hF : ColumnSpanNumericalFacts K X) (R : RS X.p X.n') (h0 : Avg K X R 0)
    (hc : Avg K X R X.ccl) (hx : MeanX K X R) :
    meanKap X.TT X.m X.Y X.ar X.bl X.bu (X.kText K R) ≤ K.Cmean * X.TT.card * X.N₁ / X.Y := by
  classical
  obtain ⟨arnn, uann, blnn, bunn, Y1, N1, Npos, wpos, below, eps⟩ := hF
  have hu : 0 ≤ X.ar + X.ar / (((X.m : ℝ) + 1) * X.Y) := by simpa [Dat.k] using uann
  have hIa : Formalism.MainNotions.flipOneThree.IaZ X.m X.Y X.ar = Finset.Icc ((X.a : ℕ) : ℤ) ((X.ua : ℕ) : ℤ) := by
    unfold Formalism.MainNotions.flipOneThree.IaZ Dat.a Dat.ua Dat.k
    rw [ceil_cast arnn, floor_cast hu]
  have hIb : Formalism.MainNotions.flipOneThree.IbZ X.bl X.bu = Finset.Icc ((X.lb : ℕ) : ℤ) ((X.ub : ℕ) : ℤ) := by
    unfold Formalism.MainNotions.flipOneThree.IbZ Dat.lb Dat.ub
    rw [ceil_cast blnn, floor_cast bunn]
  have hWa0 : X.Wa 0 = Finset.Icc X.a X.ua := by simp [Dat.Wa]
  have hWb0 : X.Wb 0 = Finset.Icc X.lb X.ub := by simp [Dat.Wb]
  have hcA : (X.Wa X.ccl).card = (Finset.Icc X.a X.ua).card := by
    simp only [Dat.Wa, Nat.card_Icc]; omega
  have hcB : (X.Wb X.ccl).card = (Finset.Icc X.lb X.ub).card := by
    simp only [Dat.Wb, Nat.card_Icc]; omega
  have hN : Fintype.card X.TT = X.N := by simp [Dat.N]
  have hNN : X.TT.card = X.N := rfl
  have hkf : ∀ A B, 0 ≤ X.kF K R A B := by
    intro A B
    unfold Dat.kF
    exact Real.sInf_nonneg fun x hx => hx.1
  have Ypos : (0 : ℝ) < X.Y := by linarith
  unfold Avg at h0 hc
  unfold MeanX at hx
  rw [hWa0, hWb0] at wpos below h0
  have hT : (0 : ℝ) < ((Finset.Icc X.a X.ua).card : ℝ) ^ X.N * ((Finset.Icc X.lb X.ub).card : ℝ) ^ X.N :=
    mul_pos (pow_pos (by exact_mod_cast wpos.1) _) (pow_pos (by exact_mod_cast wpos.2) _)
  have s0 := sum_of_meanN _ _ (X.kF K R) _ wpos.1 wpos.2 h0
  have sc := sum_of_meanN _ _ (X.kF K R) _ (by rw [hcA]; exact wpos.1) (by rw [hcB]; exact wpos.2) hc
  have s1 := sum_first X.a X.ua X.lb X.ub X.ccl (X.kF K R) hkf
  rw [hN] at s0 sc s1
  rw [hcA, hcB] at sc
  have hsh : (∑ A ∈ Fintype.piFinset (fun _ : X.TT => Finset.Icc X.a X.ua),
      ∑ B ∈ Fintype.piFinset (fun _ : X.TT => Finset.Icc X.lb X.ub),
        X.kF K R (fun s => A s + X.ccl) (fun s => B s + X.ccl)) =
      ∑ A ∈ Fintype.piFinset (fun _ : X.TT => X.Wa X.ccl),
        ∑ B ∈ Fintype.piFinset (fun _ : X.TT => X.Wb X.ccl), X.kF K R A B := by
    unfold Dat.Wa Dat.Wb
    rw [← sum_piFinset_Icc_shift_eq X.a X.ua X.ccl (fun A => ∑ B ∈ Fintype.piFinset
      (fun _ : X.TT => Finset.Icc (X.lb + X.ccl) (X.ub + X.ccl)), X.kF K R A B)]
    refine Finset.sum_congr rfl fun A _ => ?_
    exact sum_piFinset_Icc_shift_eq X.lb X.ub X.ccl (fun B => X.kF K R (fun s => A s + X.ccl) B)
  rw [← hsh] at sc
  have hS : (∑ aa ∈ Fintype.piFinset (fun _ : X.TT => Formalism.MainNotions.flipOneThree.IaZ X.m X.Y X.ar),
      ∑ bb ∈ Fintype.piFinset (fun _ : X.TT => Formalism.MainNotions.flipOneThree.IbZ X.bl X.bu), X.kText K R aa bb) =
      ∑ A ∈ Fintype.piFinset (fun _ : X.TT => Finset.Icc X.a X.ua),
        ∑ B ∈ Fintype.piFinset (fun _ : X.TT => Finset.Icc X.lb X.ub),
          ((if (∀ s, X.a + X.ccl ≤ A s ∧ X.lb + X.ccl ≤ B s) then
            X.kF K R (fun s => A s - X.ccl) (fun s => B s - X.ccl) else 1) +
          2 * X.kF K R (fun s => A s + X.ccl) (fun s => B s + X.ccl) +
            12 * X.N * X.k * X.ccl / X.b') := by
    rw [hIa, hIb, sum_pi_cast]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [sum_pi_cast]
    refine Finset.sum_congr rfl fun B _ => ?_
    exact kText_cast K X R blnn A B
  unfold Formalism.MainNotions.flipOneThree.meanKap
  rw [hS, hIa, hIb, card_Icc_cast, card_Icc_cast, hNN, div_le_iff₀ hT]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hN, Nat.cast_pow]
  have p1 := mul_le_mul_of_nonneg_left eps hT.le
  have p2 := mul_le_mul_of_nonneg_left hx hT.le
  have hN1 : (1 : ℝ) ≤ (X.N : ℝ) * (X.N₁ : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Npos) (by exact_mod_cast N1)
  have p3 : 2 / X.Y ≤ 8 * (X.N : ℝ) * X.N₁ / X.Y := by
    apply div_le_div_of_nonneg_right _ Ypos.le
    nlinarith
  have p4 := mul_le_mul_of_nonneg_left p3 hT.le
  unfold Cst.Cmean
  have e1 : ((Finset.Icc X.a X.ua).card : ℝ) ^ X.N * ((Finset.Icc X.lb X.ub).card : ℝ) ^ X.N * (1 / X.Y) +
      ((Finset.Icc X.a X.ua).card : ℝ) ^ X.N * ((Finset.Icc X.lb X.ub).card : ℝ) ^ X.N * (1 / X.Y) =
      ((Finset.Icc X.a X.ua).card : ℝ) ^ X.N * ((Finset.Icc X.lb X.ub).card : ℝ) ^ X.N * (2 / X.Y) := by ring
  have e2 : (6 * (K.CA + K.Cs) + 8) * (X.N : ℝ) * X.N₁ / X.Y *
      (((Finset.Icc X.a X.ua).card : ℝ) ^ X.N * ((Finset.Icc X.lb X.ub).card : ℝ) ^ X.N) =
      6 * (((Finset.Icc X.a X.ua).card : ℝ) ^ X.N * ((Finset.Icc X.lb X.ub).card : ℝ) ^ X.N *
        ((K.CA + K.Cs) * X.N * X.N₁ / X.Y)) +
      ((Finset.Icc X.a X.ua).card : ℝ) ^ X.N * ((Finset.Icc X.lb X.ub).card : ℝ) ^ X.N *
        (8 * (X.N : ℝ) * X.N₁ / X.Y) := by ring
  rw [e2]
  nlinarith [s0, s1, sc, below, p1, p2, p4, e1]
end Formalism.MainNotions.flipOneThree.Pf
