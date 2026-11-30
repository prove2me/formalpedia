-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.meanX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:31:44.498144+00:00
-- url     : https://prove2.me/submissions/1afd0cda-312a-4774-ba96-c0d4edda051b

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Theorems.hex_d2.hex_fd.Thm_Formalism_MainNotions_flipOneThree_Pf_segment_sum_kappa_bound
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a8.hex_9a.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_count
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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (K : Cst) (hK : K.Pos) (hA : K.admitted D) (X : Dat) (hF : MeanKappaNumericalFacts K X)
    (R : RS X.p X.n') : MeanX K X R := by
  unfold MeanX meanN
  have hN : Fintype.card X.TT = X.N := Fintype.card_coe _
  rw [hN]
  have hY : 0 < X.Y := lt_of_lt_of_le one_pos hF.hyp'.1
  have hCA : 0 < K.CA := hK.2.2.1
  have hCs : 0 < K.Cs := hK.2.2.2.2.2.2.2.2
  have hb0 : 0 ≤ (K.CA + K.Cs) * X.N * X.N₁ / X.Y := by positivity
  have hNpos : 0 < X.N := by
    obtain ⟨x, hx, -⟩ := hF.hyp'.2.2.1
    exact Finset.card_pos.2 ⟨x, hx⟩
  by_cases hca : (X.WaP K).card = 0
  · rw [hca]
    simpa [hNpos.ne'] using hb0
  by_cases hcb : (X.WbP K).card = 0
  · rw [hcb]
    simpa [hNpos.ne'] using hb0
  have hca' : 0 < (X.WaP K).card := Nat.pos_of_ne_zero hca
  have hcb' : 0 < (X.WbP K).card := Nat.pos_of_ne_zero hcb
  have hcaR : (0 : ℝ) < ((X.WaP K).card : ℝ) := by exact_mod_cast hca'
  have hcbR : (0 : ℝ) < ((X.WbP K).card : ℝ) := by exact_mod_cast hcb'
  rw [div_le_iff₀ (mul_pos (pow_pos hcaR _) (pow_pos hcbR _))]
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 hca'
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.1 hcb'
  have hWin : WinX X.TT X.m X.Y X.a X.bl X.bu (2 * cleaningBudget K.C₀ X.m X.N₁ X.a X.b') (2 * cleaningBudget K.C₀ X.m X.N₁ X.a X.b')
      (fun _ => a₀) (fun _ => b₀) := by
    have h1 := Finset.mem_Icc.1 ha₀
    have h2 := Finset.mem_Icc.1 hb₀
    constructor
    · intro s _
      refine ⟨by exact_mod_cast h1.1, ?_⟩
      have h3 : (a₀ : ℝ) ≤ ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) := by exact_mod_cast h1.2
      exact le_trans h3 hF.winA
    · intro s _
      refine ⟨?_, ?_⟩
      · have h3 : (X.lb : ℝ) ≤ b₀ := by exact_mod_cast h2.1
        exact le_trans (Nat.le_ceil _) h3
      · have h3 : (b₀ : ℝ) ≤ ((X.ub + X.Jn K + X.ccl : ℕ) : ℝ) := by exact_mod_cast h2.2
        exact le_trans h3 hF.winB
  have hkp : kapPI K.C₀ K.CE1 K.CE2 K.Cm K.Ckap X.p X.m X.TT X.G' X.N₁ X.Y X.a X.b' X.c4 ≤
      K.Cs * X.N * X.N₁ / X.Y :=
    (hA.2.2.1 X.p R.W R.Qq R.O R.Kf R.ι R.σ R.jO R.w X.n' X.m X.TT X.G' X.N₁ X.Y (X.Yb / 2) X.a X.b' X.bl X.bu
      X.ccl X.Dp X.cStar (fun _ => a₀) (fun _ => b₀) X.c4 R.std hF.hyp' hWin hF.cb _ hF.m0nn hF.m0le).2
  set PA := Fintype.piFinset (fun _ : X.TT => X.WaP K) with hPA
  set PB := Fintype.piFinset (fun _ : X.TT => X.WbP K) with hPB
  have hcPA : (PA.card : ℝ) = ((X.WaP K).card : ℝ) ^ X.N := by
    rw [hPA, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hN]
    push_cast
    rfl
  have hcPB : (PB.card : ℝ) = ((X.WbP K).card : ℝ) ^ X.N := by
    rw [hPB, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hN]
    push_cast
    rfl
  have e2 : ∑ A ∈ PA, ∑ B ∈ PB, ∑ jj, kapTI R.O K.C₀ K.CA K.CE1 K.CE2 K.Cm X.p X.n' X.m X.TT X.G' X.N₁ X.Y X.a X.b'
        X.c4 (ex A) (ex B) jj =
      ∑ jj, ∑ B ∈ PB, ∑ A ∈ PA, kapTI R.O K.C₀ K.CA K.CE1 K.CE2 K.Cm X.p X.n' X.m X.TT X.G' X.N₁ X.Y X.a X.b'
        X.c4 (ex A) (ex B) jj := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun B _ => Finset.sum_comm]
    rw [Finset.sum_comm]
  have e3 : ∑ jj, ∑ B ∈ PB, ∑ A ∈ PA, kapTI R.O K.C₀ K.CA K.CE1 K.CE2 K.Cm X.p X.n' X.m X.TT X.G' X.N₁ X.Y X.a X.b'
        X.c4 (ex A) (ex B) jj ≤
      ∑ jj : Fin (numSeg X.TT), (PB.card : ℝ) * (((X.WaP K).card : ℝ) ^ X.N *
        (K.CA * ((segS X.TT jj : ℝ) + 1) * X.N₁ / X.Y)) := by
    refine Finset.sum_le_sum fun jj _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun B hB => segment_sum_kappa_bound D K hK hA X hF R jj B (Fintype.mem_piFinset.1 hB) hca'
  have e4 : ∑ jj : Fin (numSeg X.TT), ((segS X.TT jj : ℝ) + 1) ≤ X.N := by
    have := sg_count X.TT hF.hyp'.2.2.2.1
    unfold Dat.N
    exact_mod_cast this
  have e5 : ∑ jj : Fin (numSeg X.TT), (PB.card : ℝ) * (((X.WaP K).card : ℝ) ^ X.N *
        (K.CA * ((segS X.TT jj : ℝ) + 1) * X.N₁ / X.Y)) =
      (PB.card : ℝ) * ((X.WaP K).card : ℝ) ^ X.N * (K.CA * X.N₁ / X.Y) *
        ∑ jj : Fin (numSeg X.TT), ((segS X.TT jj : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun jj _ => ?_
    ring
  have e6 : ∑ A ∈ PA, ∑ B ∈ PB, X.kx K R A B =
      (PA.card : ℝ) * ((PB.card : ℝ) * kapPI K.C₀ K.CE1 K.CE2 K.Cm K.Ckap X.p X.m X.TT X.G' X.N₁ X.Y X.a X.b' X.c4) +
      ∑ A ∈ PA, ∑ B ∈ PB, ∑ jj, kapTI R.O K.C₀ K.CA K.CE1 K.CE2 K.Cm X.p X.n' X.m X.TT X.G' X.N₁ X.Y X.a X.b'
        X.c4 (ex A) (ex B) jj := by
    unfold Dat.kx
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [e6, e2]
  have hpos : 0 ≤ (PB.card : ℝ) * ((X.WaP K).card : ℝ) ^ X.N * (K.CA * X.N₁ / X.Y) := by positivity
  have e7 := mul_le_mul_of_nonneg_left e4 hpos
  have e8 : (PA.card : ℝ) * ((PB.card : ℝ) * kapPI K.C₀ K.CE1 K.CE2 K.Cm K.Ckap X.p X.m X.TT X.G' X.N₁ X.Y X.a X.b'
      X.c4) ≤ (PA.card : ℝ) * ((PB.card : ℝ) * (K.Cs * X.N * X.N₁ / X.Y)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkp (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [e5] at e3
  rw [hcPA, hcPB] at *
  calc _ ≤ ((X.WaP K).card : ℝ) ^ X.N * (((X.WbP K).card : ℝ) ^ X.N * (K.Cs * X.N * X.N₁ / X.Y)) +
        ((X.WbP K).card : ℝ) ^ X.N * ((X.WaP K).card : ℝ) ^ X.N * (K.CA * X.N₁ / X.Y) * X.N :=
        add_le_add e8 (le_trans e3 e7)
    _ = _ := by ring
end Formalism.MainNotions.flipOneThree.Pf
