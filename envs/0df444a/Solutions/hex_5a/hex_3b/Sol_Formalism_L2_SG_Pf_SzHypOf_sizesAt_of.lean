-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SzHypOf.sizesAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:49:35.701219+00:00
-- url     : https://prove2.me/submissions/89326eda-37df-4b16-8e66-0308a515cc10

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Theorems.hex_78.hex_e5.Thm_Formalism_L2_SG_Pf_SzHypOf_gOf_place
import Theorems.hex_25.hex_f7.Thm_Formalism_L2_SG_Pf_SzHypOf_card_places
import Theorems.hex_17.hex_ae.Thm_Formalism_L2_SG_Pf_SzHypOf_deOf_eq
import Theorems.hex_f0.hex_db.Thm_Formalism_L2_SG_Pf_SzHypOf_gOf_hyp
import Theorems.hex_1c.hex_b1.Thm_Formalism_L2_SG_Pf_SzHypOf_massRatios_of
import Theorems.hex_1b.hex_e3.Thm_Formalism_L2_SG_Pf_SzHypOf_lBound_of
import Theorems.hex_a9.hex_21.Thm_Formalism_L2_SG_Pf_SzHypOf_columnCount_of
import Theorems.hex_ed.hex_f0.Thm_Formalism_L2_SG_Pf_SzHypOf_dstar_eq
import Theorems.hex_f4.hex_25.Thm_Formalism_L2_SG_Pf_SzHypOf_exists_continuousLinearMap_tens_update
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_8d.hex_a6.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_card_places
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_ad.hex_81.Thm_Formalism_L2_SG_Pf_CarrierTop_placeTie_ePl
import Theorems.hex_fe.hex_b5.Thm_Formalism_L2_SG_Pf_WFL_CayPair_PB
import Theorems.hex_93.hex_d0.Thm_Formalism_L2_SG_ThmSOwn_size_numbers_of_hypotheses
import Theorems.hex_f7.hex_e3.Thm_Formalism_MainNotions_BesselShellMomentBounds_card_places
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_cfg_ok
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_8d.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_isWord_deOf
import Theorems.hex_43.hex_43.Thm_Formalism_MainNotions_BridgeLemma_log_b
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_f4.hex_c2.Thm_Formalism_MainNotions_BridgeLemma_one_le_L
import Theorems.hex_69.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_one_le_f
import Theorems.hex_e4.hex_f7.Thm_Formalism_MainNotions_BridgeLemma_szaData_ColumnCount
import Theorems.hex_d1.hex_c5.Thm_Formalism_MainNotions_BridgeLemma_szaData_Dstar
import Theorems.hex_33.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_szaData_MassRatios
import Theorems.hex_ca.hex_9b.Thm_Formalism_MainNotions_BridgeLemma_sza_r_eq
import Theorems.hex_57.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_szf_card_Tau
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_9e.hex_44.Thm_Formalism_MainNotions_S_gamOf_eq
import Theorems.hex_1f.hex_fa.Thm_Formalism_MainNotions_S_one_le_f
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SzHypOf
variable (D : D7) (e : InfinitePlace D.host.E ≃ D.what₂.Tau)
variable {D e}
namespace Formalism.L2.SG.Pf.SzHypOf
theorem _root_.solution {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu CT CA Cn : ℝ} {k0 : ℕ} (hD : StandingNumericalData D C0)
    (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu (1 / 2) CT) (h256 : 256 ≤ Cl) (h70 : 70 ≤ C') (hCn : 8 * Cn ≤ C')
    (hk0 : k0 ≤ D.R.k) (hR : SzRowsAt D) (T : Formalism.L2.SG.SpectralTiesReal.STies D) {u u' : D.what₂.Word} (huu : u ≠ u')
    (hThr : ThresholdAtPlaces CA D u u') :
    Formalism.L2.SG.PoincareAmplitudeLowerBounds.SizesAt CA C0 large₂.CGam 5 (1 / 2) 3 Cn k0 D large₂ T u u' := by
  have hk5 := Formalism.MainNotions.BridgeLemma.five_le_k D
  have hDc := hD
  obtain ⟨-, -, -, -, d5, -, -, d8, d9, d10, -⟩ := hDc
  have hHc := hH
  obtain ⟨a1, a2, a3, -, -, a6, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a23, -, -⟩ := hHc
  have hL1 := Formalism.MainNotions.BridgeLemma.one_le_L large₂
  have hm := Formalism.MainNotions.BridgeLemma.m_eq D
  have hfpos : 0 < D.R.f := by
    have h2 := D.R.two_le_m
    have : 1 ≤ D.R.m ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  haveI : Nonempty D.what₂.Tau := Fintype.card_pos_iff.1 (by rw [Formalism.MainNotions.BridgeLemma.szf_card_Tau]; exact hfpos)
  obtain ⟨τ0⟩ := (inferInstance : Nonempty D.what₂.Tau)
  have hDel : (D.s.Del : ℝ) ≠ 0 := by
    have := (Formalism.MainNotions.BridgeLemma.cfg_ok hD hH τ0).hDel
    exact ne_of_gt (lt_of_lt_of_le one_pos this)
  set e := (Formalism.L2.Geo.Rec.StarEmbeddingNorm.ePl D).symm with he
  have hdu := deOf_eq D d5 hDel τ0 u
  have hdu' := deOf_eq D d5 hDel τ0 u'
  have hfR : ((Formalism.L2.SG.SpectralTiesReal.gOf D e).f : ℝ) = (D.R.f : ℝ) := by exact_mod_cast card_places D e
  have hmR : ((Formalism.L2.SG.SpectralTiesReal.gOf D e).m : ℝ) = (D.R.m : ℝ) := by
    show ((2 * D.R.rS + 2 : ℕ) : ℝ) = _
    rw [hm]
  have hlogb := Formalism.MainNotions.BridgeLemma.log_b large₂
  have cc := columnCount_of (e := e) d5 hDel τ0 u (Formalism.MainNotions.BridgeLemma.szaData_ColumnCount D u hR.2.1 hR.2.2.1)
  have cc' := columnCount_of (e := e) d5 hDel τ0 u' (Formalism.MainNotions.BridgeLemma.szaData_ColumnCount D u' hR.2.1 hR.2.2.1)
  rw [hdu] at cc
  rw [hdu'] at cc'
  have hDs : ∀ (w : D.what₂.Word) (de : ℕ → ℝ) (Tw : ℕ) (dw : ℝ),
      ((Formalism.L2.SG.SpectralTiesReal.gOf D e).size de Tw dw).Dstar = D.what₂.Dstar := fun w de Tw dw =>
    (dstar_eq de Tw dw w).trans (Formalism.MainNotions.BridgeLemma.szaData_Dstar D w hR.2.1 hR.2.2.1)
  have hΓ : ∀ w : D.what₂.Word, Real.exp (large₂.CGam * ((Formalism.L2.SG.SpectralTiesReal.gOf D e).m : ℝ) ^ 5 *
      ((Formalism.L2.SG.SpectralTiesReal.gOf D e).f : ℝ) * Real.log large₂.sc.b) = (D.mem w).A.GamP := by
    intro w
    rw [hmR, hfR, hlogb, ← Formalism.MainNotions.S.gamOf_eq large₂ w]
    rfl
  have hcho : ∀ (w : D.what₂.Word) (de : ℕ → ℝ), ((Formalism.L2.SG.SpectralTiesReal.gOf D e).size de (D.mem w).A.T (D.duS w)).ChoiceOfT C0
      (Real.exp (large₂.CGam * ((Formalism.L2.SG.SpectralTiesReal.gOf D e).m : ℝ) ^ 5 * ((Formalism.L2.SG.SpectralTiesReal.gOf D e).f : ℝ) *
        Real.log large₂.sc.b)) := by
    intro w de
    unfold Sz.SizeData.ChoiceOfT
    rw [hΓ w, hDs w de]
    obtain ⟨l1, l2⟩ := d10 w
    rw [zpow_neg, zpow_ofNat, div_eq_mul_inv] at l1
    rw [zpow_neg, zpow_ofNat] at l2
    exact ⟨l1, l2⟩
  have hfdl : ∀ (w : InfinitePlace D.host.E) (de : ℕ → ℝ) (Tw : ℕ) (dw : ℝ),
      Sz.FormalDegreeLower ((Formalism.L2.SG.SpectralTiesReal.gOf D e).place w) (1 / 2)
        (((Formalism.L2.SG.SpectralTiesReal.gOf D e).size de Tw dw).VV w) := by
    intro w de Tw dw
    rw [gOf_place]
    have hn : D.R.k + (2 * D.R.rS + 2) - 1 = D.R.r := by rw [Formalism.MainNotions.BridgeLemma.sza_r_eq]; omega
    have h := hR.2.2.2 (e w)
    unfold VV at h
    unfold Sz.SizeData.VV Sz.SizeData.n Sz.SizeData.m
    show _ ≤ D.dsig (e w) * ((Sz.sfac (D.R.k + (2 * D.R.rS + 2) - 1) : ℕ) : ℝ)
    rw [hn, Sz.sfac, Nat.cast_prod]
    exact h
  have hex := exists_continuousLinearMap_tens_update d5 d8 huu τ0
  have hlOf : Formalism.L2.SG.SpectralTiesReal.lOf D (Formalism.MainNotions.BridgeLemma.deOf D u) (Formalism.MainNotions.BridgeLemma.deOf D u') = Nat.find hex := by
    unfold Formalism.L2.SG.SpectralTiesReal.lOf
    exact dif_pos hex
  have hsl := Nat.find_spec hex
  obtain ⟨Th, hTh, hG⟩ := hThr
  refine ⟨e, τ0, C', Th, 256, fun x => Formalism.L2.SG.Pf.CarrierTop.placeTie_ePl T.X x, hk0, ?_, ?_, ?_, ?_, ?_, hDs u _ _ _, ?_⟩
  · rw [hdu, hdu']
    refine ⟨gOf_hyp hD hH (by linarith), Formalism.MainNotions.BridgeLemma.isWord_deOf D u, Formalism.MainNotions.BridgeLemma.isWord_deOf D u', ?_, ?_, ?_,
      ?_, ?_, a1, ?_, massRatios_of _ _ _ u (Formalism.MainNotions.BridgeLemma.szaData_MassRatios D u hR.1), lBound_of _ _ _ u, cc, cc',
      hcho u _, hcho u' _, fun w => hfdl w _ _ _, hTh, hG⟩
    · rw [hlOf]; exact hsl.1
    · rw [hlOf]; exact hsl.2.1
    · rw [hlOf]; exact hsl.2.2
    · rw [hmR]; exact (a23 u).1
    · rw [hmR]; exact (a23 u').1
    · rw [hmR, hfR, hlogb]; exact a2
  · unfold Sz.cExp; norm_num
  · show (256 : ℝ) * Real.log large₂.sc.b ≤ ((Formalism.L2.SG.SpectralTiesReal.gOf D e).f : ℝ) * Real.log (D.R.k : ℝ)
    rw [hfR, hlogb]
    nlinarith
  · have hkR : C' * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L ≤ D.R.k := a2
    have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
    have hmf : (D.R.m : ℝ) ≤ D.R.f := by
      have h := D.R.two_le_m
      have : D.R.m ≤ D.R.f := le_trans (Nat.le_self_pow (by norm_num) _) a3
      exact_mod_cast this
    have hf1 := Formalism.MainNotions.BridgeLemma.one_le_f D
    have hm5 : (32 : ℝ) ≤ (D.R.m : ℝ) ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hm2 5
    have h1 : (7 : ℝ) * D.R.f ≤ D.R.k := by
      have : (70 * 32 : ℝ) * D.R.f * 1 ≤ C' * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := by gcongr
      nlinarith
    have h2 : ((2 * D.R.rS + 2 + D.R.f + 5 : ℕ) : ℝ) ≤ D.R.k := by
      push_cast
      have : (2 * (D.R.rS : ℝ) + 2) = D.R.m := by exact_mod_cast hm.symm
      nlinarith
    exact_mod_cast h2
  · have hSN := Formalism.L2.SG.ThmSOwn.size_numbers_of_hypotheses hH (by linarith) h70 hCn
    show Formalism.FourierDecayAlt.PB.SizeNumbers D.R.k D.R.rS (Fintype.card _) large₂.sc.b (D.host.g 0) (D.host.g 1) (1 / 3) Cn
    rw [card_places D e]
    exact hSN
  · have e1 : (D.mem u).A.T ≡ (D.mem u').A.T [MOD (D.host.g 0 * D.host.g 1) ^ 2] :=
      ((d9 u).2 : _ ≡ 1 [MOD _]).trans ((d9 u').2 : _ ≡ 1 [MOD _]).symm
    exact e1
end Formalism.L2.SG.Pf.SzHypOf
