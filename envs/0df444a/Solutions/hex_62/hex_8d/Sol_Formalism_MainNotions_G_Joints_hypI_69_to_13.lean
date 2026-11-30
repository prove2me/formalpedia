-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.hypI_69_to_13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:06.549208+00:00
-- url     : https://prove2.me/submissions/f814a33e-d687-4010-9948-41f3f6a08f6e

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_e6.hex_68.Thm_Formalism_MainNotions_G_Joints_scale_facts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
set_option maxHeartbeats 2000000
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : D7) (L : SizeData₂ D) (K : Consts) (C₀ CH : ℝ) (hK : K.Nonneg) (hC₀ : C₀ = K.La)
    (hCH0 : 0 ≤ CH) (hCHk : CH ≤ K.kI) (hCHD : CH ≤ K.DI) (hCHr : 2 * CH ≤ K.rho) (hc : 0 ≤ cG L)
    (p n' : ℕ) (TT : Finset (Fin n')) (hp0 : L.sc.p0 D.R.k ≤ (p : ℝ)) (hpX : (p : ℝ) < L.sc.X')
    (hband : ¬ InBand0 D K L.sc p) (hH : Formalism.MainNotions.AuxBlock8.HypI D L K p n' TT.card)
    (hseg : (∃ x ∈ TT, IsTypeV x) ∧ 2 ≤ numSeg TT ∧ Formalism.MainNotions.flipOneThree.EvenGapHyp TT (Gp L.sc) (N1 L.sc)) :
    Formalism.MainNotions.flipOneThree.HypI C₀ CH p n' (D.R.k - 1) TT (Gp L.sc) (N1 L.sc) (L.sc.x ^ (Scale.A / 2)) (L.sc.x ^ L.sc.eps / 20)
      L.sc.a L.sc.b' L.sc.b' (L.sc.b' + ibW D K L.sc) ⌊cG L⌋₊ (DIf K L p n') (8 * (DIf K L p n' + 1)) := by
  obtain ⟨ha1, hb', hX', haX⟩ := scale_facts L.sc
  obtain ⟨hE, h2s, hgap⟩ := hseg
  dsimp only [Formalism.MainNotions.AuxBlock8.HypI] at hH
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hH
  subst hC₀
  have hk3 : 3 ≤ D.R.k := by omega
  have hkR : ((D.R.k - 1 : ℕ) : ℝ) + 1 = (D.R.k : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hk0 : (0 : ℝ) < D.R.k := by exact_mod_cast (show 0 < D.R.k by omega)
  have hLa0 : 0 ≤ La K L.sc := by
    unfold La; exact mul_nonneg (mul_nonneg hK.1 (by positivity)) (Real.log_nonneg ha1.le)
  have hx : 1 < L.sc.x := L.sc.one_lt_alt
  have hY1 : 1 ≤ L.sc.x ^ (Scale.A / 2) := Real.one_le_rpow hx.le (by unfold Scale.A; norm_num)
  have hNs : 0 ≤ Nstar D L.sc := by unfold Nstar Scale.delta1; positivity
  have hIb : 0 ≤ ibW D K L.sc := by unfold ibW; positivity
  have hIbb : 2 * ibW D K L.sc / L.sc.b' = 2 * (Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc) / D.R.k := by
    unfold ibW; field_simp
  have hN1 : (0 : ℝ) ≤ (N1 L.sc : ℝ) := Nat.cast_nonneg _
  have hsub : L.sc.b' + ibW D K L.sc - L.sc.b' = ibW D K L.sc := by ring
  have hde : 2 * Formalism.MainNotions.flipOneThree.deI CH K.La (D.R.k - 1) (N1 L.sc) L.sc.a L.sc.b' L.sc.b' (L.sc.b' + ibW D K L.sc) ≤
      rho D K L.sc := by
    unfold Formalism.MainNotions.flipOneThree.deI rho
    rw [hkR, hsub]
    have hL : Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a = La K L.sc := rfl
    rw [hL]
    have e : 2 * (CH * (N1 L.sc : ℝ) * La K L.sc / (D.R.k : ℝ) + 2 * ibW D K L.sc / L.sc.b') =
        (2 * CH) * ((N1 L.sc : ℝ) * La K L.sc) / (D.R.k : ℝ) + 2 * (2 * ibW D K L.sc / L.sc.b') := by ring
    rw [e, hIbb]
    have hm : (2 * CH) * ((N1 L.sc : ℝ) * La K L.sc) / (D.R.k : ℝ) ≤ K.rho * ((N1 L.sc : ℝ) * La K L.sc) / (D.R.k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCHr (mul_nonneg hN1 hLa0)) hk0.le
    have e2 : K.rho * (N1 L.sc : ℝ) * La K L.sc / (D.R.k : ℝ) = K.rho * ((N1 L.sc : ℝ) * La K L.sc) / (D.R.k : ℝ) := by ring
    have e3 : 2 * (2 * (Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc) / (D.R.k : ℝ)) =
        4 * Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc / (D.R.k : ℝ) := by ring
    linarith
  have hp1 : (1 : ℝ) < p := by
    have : (1 : ℝ) < (D.R.k : ℝ) ^ 2 * (L.sc.x ^ (Scale.A / 2)) ^ 2 := by
      have h3k : (3 : ℝ) ≤ D.R.k := by exact_mod_cast hk3
      have hk2 : (9 : ℝ) ≤ (D.R.k : ℝ) ^ 2 := by nlinarith
      have hY2 : (1 : ℝ) ≤ (L.sc.x ^ (Scale.A / 2)) ^ 2 := by nlinarith
      calc (1 : ℝ) < 9 * 1 := by norm_num
        _ ≤ (D.R.k : ℝ) ^ 2 * (L.sc.x ^ (Scale.A / 2)) ^ 2 := mul_le_mul hk2 hY2 (by norm_num) (by positivity)
    linarith
  have hlogb : 0 ≤ Real.logb p L.sc.a := Real.logb_nonneg hp1 ha1.le
  refine ⟨hY1, ?_, hE, h2s, hgap, ?_, ?_, h5, hb', le_rfl, by linarith, ?_, ?_, hCHk.trans h8, ?_, ?_, ?_, h2,
    ?_, ?_, ?_, ?_, le_rfl, ?_⟩
  · rw [hkR]; exact h1
  · unfold N1 orbitWindowCount; omega
  · omega
  · rw [hkR, hsub]; exact h6
  · rw [hsub]
    have : ibW D K L.sc = Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc * L.sc.b' / D.R.k := rfl
    rw [this]
    linarith only [h7]
  · rw [hkR]; exact h11
  · rw [hkR, haX]; exact h9
  · linarith only [hde, h3]
  · rw [hkR]
    have : 0 ≤ (TT.card : ℝ) * La K L.sc ^ 2 := by positivity
    have e : CH * (TT.card : ℝ) * Formalism.MainNotions.flipOneThree.LaI K.La (N1 L.sc) L.sc.a ^ 2 = CH * ((TT.card : ℝ) * La K L.sc ^ 2) := by
      unfold Formalism.MainNotions.flipOneThree.LaI La; ring
    have e' : K.kI * (TT.card : ℝ) * La K L.sc ^ 2 = K.kI * ((TT.card : ℝ) * La K L.sc ^ 2) := by ring
    rw [e]; rw [e'] at h10
    exact (mul_le_mul_of_nonneg_right hCHk this).trans h10
  · intro d hd ⟨hlo, hhi⟩
    apply hband
    refine ⟨hp0, hpX, d, hd.pos, ?_, ?_⟩
    · rw [haX] at hlo
      refine le_trans ?_ hlo
      exact mul_le_mul_of_nonneg_left (by linarith) hX'.le
    · rw [haX] at hhi
      refine le_trans hhi ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hX'.le
  · rw [hkR]
    have : ((⌊cG L⌋₊ : ℕ) : ℝ) ≤ cG L := Nat.floor_le hc
    exact this.trans h12
  · rw [hkR]
    refine le_trans ?_ (Nat.le_ceil _)
    have hDI : 0 ≤ K.DI := hCH0.trans hCHD
    have hB : 0 ≤ (L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) * Real.logb p L.sc.a := by
      positivity
    have e1 : CH * (TT.card : ℝ) * (L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) *
        Real.logb p L.sc.a = (CH * (TT.card : ℝ)) * ((L.sc.x ^ (Scale.A / 2)) ^ 2 *
          ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) * Real.logb p L.sc.a) := by ring
    have e2 : K.DI * NplusF L.sc n' * (L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) *
        Real.logb p L.sc.a = (K.DI * NplusF L.sc n') * ((L.sc.x ^ (Scale.A / 2)) ^ 2 *
          ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) * Real.logb p L.sc.a) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hCHD h13 (Nat.cast_nonneg _) hDI) hB
  · rw [hkR]
    refine le_trans ?_ h14
    have hcl : ((⌊cG L⌋₊ : ℕ) : ℝ) ≤ cG L := Nat.floor_le hc
    have hA : 0 ≤ (D.R.k : ℝ) ^ 3 * (TT.card : ℝ) * Qp L.sc p ^ 4 := by unfold Qp; positivity
    have hBB : (((8 * (DIf K L p n' + 1) : ℕ) : ℝ) + (TT.card : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) +
        (n' : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ)) ≤ (8 * ((DIf K L p n' : ℝ) + 1)) + (TT.card : ℝ) * cG L + (n' : ℝ) * cG L := by
      push_cast
      have := mul_le_mul_of_nonneg_left hcl (Nat.cast_nonneg (α := ℝ) TT.card)
      have := mul_le_mul_of_nonneg_left hcl (Nat.cast_nonneg (α := ℝ) n')
      linarith
    have hB0 : 0 ≤ (((8 * (DIf K L p n' + 1) : ℕ) : ℝ) + (TT.card : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) +
        (n' : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ)) := by positivity
    have e1 : CH * (D.R.k : ℝ) ^ 3 * (TT.card : ℝ) * ((p : ℝ) ^ Gp L.sc) ^ 4 *
        (((8 * (DIf K L p n' + 1) : ℕ) : ℝ) + (TT.card : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) + (n' : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ)) *
        L.sc.x ^ (Scale.A / 2) = (CH * ((D.R.k : ℝ) ^ 3 * (TT.card : ℝ) * Qp L.sc p ^ 4) *
        (((8 * (DIf K L p n' + 1) : ℕ) : ℝ) + (TT.card : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ) + (n' : ℝ) * ((⌊cG L⌋₊ : ℕ) : ℝ))) *
        L.sc.x ^ (Scale.A / 2) := by unfold Qp; ring
    have e2 : K.kI * (D.R.k : ℝ) ^ 3 * (TT.card : ℝ) * Qp L.sc p ^ 4 *
        ((8 * ((DIf K L p n' : ℝ) + 1)) + (TT.card : ℝ) * cG L + (n' : ℝ) * cG L) * L.sc.x ^ (Scale.A / 2) =
        (K.kI * ((D.R.k : ℝ) ^ 3 * (TT.card : ℝ) * Qp L.sc p ^ 4) *
        ((8 * ((DIf K L p n' : ℝ) + 1)) + (TT.card : ℝ) * cG L + (n' : ℝ) * cG L)) * L.sc.x ^ (Scale.A / 2) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCHk hA) hBB hB0 (mul_nonneg (hCH0.trans hCHk) hA)
end Formalism.MainNotions.G.Joints
