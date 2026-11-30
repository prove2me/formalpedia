-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.kernel_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:00:48.285954+00:00
-- url     : https://prove2.me/submissions/f6318251-c440-4780-b332-434ffe5a0037

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_64.hex_ec.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qP_eq_qp
import Theorems.hex_3c.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulSeries_eq_zero_below
import Theorems.hex_15.hex_53.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulSeries_eq_coeff_delta
import Theorems.hex_79.hex_29.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expansion_vanishes_below
import Theorems.hex_44.hex_91.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gamma_smul_series
import Theorems.hex_d1.hex_60.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_averageRing_mem_invariants
import Theorems.hex_6f.hex_74.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_average_of_invariant
import Theorems.hex_c3.hex_0c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_average_smul_invariant
import Theorems.hex_3c.hex_6e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_average_sub
import Theorems.hex_2b.hex_01.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_average_finset_sum
import Theorems.hex_4f.hex_6f.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_average_smul_invariant_ring
import Theorems.hex_3a.hex_dd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_average_scalar_smul
import Theorems.hex_4a.hex_cf.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_average_mem_pullback
import Theorems.hex_1e.hex_3a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_truncation_delta_invariant
import Theorems.hex_28.hex_ce.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pullback_mem_of_level_bound
import Theorems.hex_68.hex_3b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pole_clearing_multiplier
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_43.hex_36.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_Q_eq_q
import Theorems.hex_ca.hex_d3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Q_eq_q
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_5e.hex_e1.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_sub
import Theorems.hex_0f.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_sub
import Theorems.hex_a0.hex_37.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_conv_eq
import Theorems.hex_fc.hex_9e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRing_of
import Theorems.hex_52.hex_4c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRules_of
import Theorems.hex_91.hex_9b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_unique
import Theorems.hex_58.hex_7c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_p_ne_zero_LL
import Theorems.hex_6b.hex_80.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_eq_unit
import Theorems.hex_40.hex_a0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulS_div
import Theorems.hex_cf.hex_2c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulS_linMap
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_Q_eq_q
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_8c.hex_1c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow_A__581aa4b9031b
import Theorems.hex_f6.hex_82.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_qP_A__01e9dc1c5a58
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
set_option linter.unusedVariables false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) [IsDomain O]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] (hT2 : Formalism.MainNotions.CrystallineLiftingInputs.TTool2 W) (hTH : Formalism.MainNotions.CrystallineLiftingInputs.THor W)
    (h4 : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W) (hN : GamN W) (hA' : GamA W)
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (hl : 11 ≤ PD.p)
    (hΔ : IsUnit ((W.DelF.card : ℕ) : O))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀)
    (Mi hi : ZMod n → ℕ) (hp5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T Mi hi)
    (c : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (η bb X₀ σ : ℕ) (hTC : Formalism.MainNotions.CrystallineLiftingInputs.TCase PD.p 2 1 X₀ σ) (hX1 : bb + η ≤ X₀) (hX2 : bb + Mi c ≤ X₀ + 1)
    (w : W.DD T) (hwD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c w)
    (hw : Formalism.MainNotions.LiftingTheory.qp W ^ η • w ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1) 1)
    (K : ℕ) (hK : W.Q ^ K • w ∈ W.N T) (dd : ℤ → T.V ⊗[Qp] BdR) (hdd : ∃ m, LB m dd)
    (u : PowerSeries LL) (hu : W.lev c ζ W.q = X * u) (hu0 : constantCoeff u ≠ 0)
    (hexp : W.levN T c ζ ⟨W.Q ^ K • w, hK⟩ = smulS ((X * u) ^ K) dd)
    (hddF : ∀ s < (bb : ℤ), s ≠ 0 → dd s ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(η : ℤ))) :
    ∃ (N : ℕ) (ak : Fin N → LetA O n) (wk : Fin N → W.DD T), (∀ k, ak k ∈ W.AΔ) ∧
      (∀ k, wk k ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)) ∧
      ∀ R : ℕ, R < bb + η →
        ((PD.p : LL) ^ σ * coeff R (W.lev c ζ (Formalism.MainNotions.LiftingTheory.pk W 1 ^ hi (c - 1) * Formalism.MainNotions.LiftingTheory.qp W ^ η))) •
            dd 0 - ∑ k, coeff R (W.lev c ζ (ak k)) •
              ιV PD (LL := LL) (V := T.V) (φVB PD (LL := LL) (V := T.V)
                (φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (wk k)))) ∈
          Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(η : ℤ)) := by
  have hs : W.s = 1 := hCA.2.1
  have hp := p_ne_zero_LL W
  obtain ⟨κu, hκu⟩ := hΔ
  set κ : O := ((κu⁻¹ : Oˣ) : O) with hκdef
  have hκ : κ * (W.DelF.card : O) = 1 := by rw [hκdef, ← hκu, Units.inv_mul]
  set Fl := Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-(η : ℤ)) with hFl
  set π := Fl.mkQ with hπ
  have ER := expRules_of W h4 hN hA' hCA T hT c ζ hζ
  obtain ⟨⟨Sq, hSq, hqp⟩, -, hpku⟩ := expRing_of W hR hCA c ζ hζ
  obtain ⟨U, hU⟩ := qp_eq_unit W hs hR
  have hQq : W.Q = W.q := MC.Q_eq_q W hs

  set y := hi (c - 1) with hy
  set Pc : LetA O n := Formalism.MainNotions.LiftingTheory.pk W 1 ^ y * Formalism.MainNotions.LiftingTheory.qp W ^ η with hPc
  have hPcm : Pc ∈ W.AΔ := W.AΔ.mul_mem (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.ToolsR.φpow_AΔ 1 (Formalism.MainNotions.UnusedSlot80.ToolsR.qP_AΔ hR)) _)
    (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.ToolsR.qP_AΔ hR) _)
  have hPmem := pullback_mem_of_level_bound W T hR hs hmod Mi hi hp5 c η hw
  obtain ⟨hTT, -⟩ := hT2 hCA hl 2 1 X₀ σ hTC
  obtain ⟨-, hB, -, -, -, hF⟩ := hTT T hT (c - 1 - 1)
  obtain ⟨p', hp'm, hsp⟩ := hF _ hPmem
  rw [Submodule.mem_span_set'] at hsp
  obtain ⟨N, a, g, hsum⟩ := hsp
  choose wk hwkN hwkI hwkT using fun k => (g k).2
  set zk : Fin N → W.DD T := fun k => (g k : W.DD T) with hzk
  have hzinv : ∀ k, ∀ h ∈ W.DelF, W.γD T h (zk k) = zk k := fun k =>
    truncation_delta_invariant W T hR (c - 1 - 1) 2 1 X₀ σ (hwkI k).1 (hwkT k)
  have hPinv : ∀ h ∈ W.DelF, W.γD T h (Pc • w) = Pc • w := by
    intro h hh; rw [gamma_smul_series, hPcm h hh, hwD.2 h hh]
  have hfm : Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 X₀ ∈ W.AΔ := W.AΔ.mul_mem (W.AΔ.pow_mem hR.1 _)
    (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.ToolsR.qP_AΔ hR) _)
  set ak : Fin N → LetA O n := fun k => h2avA W κ (a k) with hak
  set p'' := h2avD W T κ p' with hp''
  have hrel : ∑ k, ak k • zk k = ((PD.p : ℕ) : O) ^ (2 * σ) • (Pc • w) -
      Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 X₀ • p'' := by
    have := congrArg (h2avD W T κ) hsum
    rw [average_finset_sum, average_sub, average_scalar_smul, average_of_invariant W T κ hκ hPinv, average_smul_invariant_ring W T κ hfm]
      at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => (average_smul_invariant W T κ (a k) (hzinv k)).symm
  have hp''m : p'' ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1 - 1) 2 := average_mem_pullback W T κ _ _ hp'm

  set g₀ : LetA O n := W.Q ^ Mi c * W.φA W.Q ^ Mi (c - 1) with hg₀
  set a₀ : LetA O n := ((U⁻¹ : (LetA O n)ˣ) : LetA O n) ^ Mi c * W.φA W.Q ^ Mi (c - 1) with ha₀
  have hQU : W.Q = ((U⁻¹ : (LetA O n)ˣ) : LetA O n) * Formalism.MainNotions.LiftingTheory.qp W := by
    rw [hU, ← mul_assoc, Units.inv_mul, one_mul]
  have hga : g₀ = Formalism.MainNotions.LiftingTheory.qp W ^ Mi c * a₀ := by
    rw [hg₀, ha₀, hQU]; ring
  have hφQ : W.φA W.Q = W.φA ((U⁻¹ : (LetA O n)ˣ) : LetA O n) * Formalism.MainNotions.LiftingTheory.pk W 1 := by
    rw [hQU, map_mul]; rfl
  set V₀ : PowerSeries LL := u ^ Mi c * W.lev c ζ (W.φA W.Q) ^ Mi (c - 1) with hV₀
  have hlevφQ : IsUnit (W.lev c ζ (W.φA W.Q)) := by
    rw [hφQ, map_mul]
    exact ((((U⁻¹ : (LetA O n)ˣ).isUnit).map W.φA).map (W.lev c ζ)).mul hpku
  have hV₀0 : constantCoeff V₀ ≠ 0 := by
    rw [hV₀, map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ ((hlevφQ.map constantCoeff).ne_zero))
  have hlg : W.lev c ζ g₀ = X ^ Mi c * V₀ := by
    rw [hg₀, map_mul, map_pow, map_pow, hV₀, show W.lev c ζ W.Q = X * u by rw [hQq, hu]]; ring
  have hlg0 : W.lev c ζ g₀ ≠ 0 := by
    rw [hlg]; intro h
    have := congrArg (coeff (Mi c)) h
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_zero] at this
    exact hV₀0 this

  have hexE : ∀ (x : W.DD T) (hx : g₀ • x ∈ W.N T), ∃ d : ℤ → T.V ⊗[Qp] BdR,
      Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T c ζ x d ∧ (∃ m, LB m d) ∧
        smulS (W.lev c ζ g₀) d = W.levN T c ζ ⟨g₀ • x, hx⟩ := by
    intro x hx
    obtain ⟨m, hm⟩ := W.levN_supp T c ζ ⟨g₀ • x, hx⟩
    obtain ⟨m', d, hd, hde⟩ := smulS_div (m := m) hm _ hlg0
    exact ⟨d, ⟨⟨m', hd⟩, g₀, hx, hlg0, fun k => (congrFun hde k).symm⟩, ⟨m', hd⟩, hde⟩

  have hzpull : ∀ k, zk k ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1 - 1) 2 := by
    intro k
    have h1 := (hB (wk k) (zk k) (hwkI k) (hwkT k)).1
    have h2 : ((W.φD T) ^ 2) (wk k) ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T (c - 1 - 1) 2 :=
      Submodule.subset_span ⟨wk k, ⟨hwkN k, (hwkI k).1⟩, rfl⟩
    have := Submodule.add_mem _ h1 (Submodule.smul_of_tower_mem _ (((PD.p : ℕ) : O) ^ σ) h2)
    rwa [sub_add_cancel] at this
  set μ : Fin N → T.V ⊗[Qp] BdR := fun k => ιV PD (LL := LL) (V := T.V) (φVB PD (LL := LL) (V := T.V)
    (φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (wk k)))) with hμ
  have hlet : c - 1 - 1 + ((2 : ℕ) : ZMod n) = c := by push_cast; ring
  have hzE : ∀ k, ∃ d : ℤ → T.V ⊗[Qp] BdR, Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T c ζ (zk k) d ∧ (∃ m, LB m d) ∧
      ∀ s : ℤ, s < X₀ → d s = if s = 0 then (PD.p : LL) ^ σ • μ k else 0 := by
    intro k
    have hx := pole_clearing_multiplier W T Mi hi hp5 c (hzpull k)
    obtain ⟨d, hdE, ⟨m, hm⟩, hde⟩ := hexE _ hx
    refine ⟨d, hdE, ⟨m, hm⟩, ?_⟩
    have hx' : (Formalism.MainNotions.LiftingTheory.qp W ^ Mi c * a₀) • zk k ∈ W.N T := by rw [← hga]; exact hx
    have hth := hTH hCA hl 2 1 X₀ σ hTC T hT (c - 1 - 1) (wk k) (zk k) (hwkN k) (hwkI k) (hwkT k)
      ζ (Mi c + X₀) (Mi c) a₀ hx' (Or.inl ⟨hζ, rfl⟩)
    rw [hlet] at hth
    obtain ⟨hneg, hpos⟩ := hth
    have hcm : Formalism.MainNotions.ArcLiftingSetup.cmpD W T (wk k) = W.cmp T ⟨wk k, hwkN k⟩ := by
      simp [Formalism.MainNotions.ArcLiftingSetup.cmpD, hwkN k]
    set c₀ : ℤ → T.V ⊗[Qp] BdR := fun s => if s = 0 then (PD.p : LL) ^ σ • μ k else 0 with hc₀
    have hc₀L : LB 0 c₀ := fun s hs => by simp [hc₀, show s ≠ 0 by omega]
    have hdiff : ∀ r < (Mi c : ℤ) + X₀, smulS (X ^ Mi c * V₀) (d - c₀) r = 0 := by
      intro r hr
      have hm' : LB (min m 0) d := LB_mono hm (min_le_left _ _)
      have hc₀' : LB (min m 0) c₀ := LB_mono hc₀L (min_le_right _ _)
      have e1 : smulS (W.lev c ζ g₀) d r = W.levN T c ζ ⟨g₀ • zk k, hx⟩ r := congrFun hde r
      have hsub : (⟨g₀ • zk k, hx⟩ : ↥(W.N T)) = ⟨(Formalism.MainNotions.LiftingTheory.qp W ^ Mi c * a₀) • zk k, hx'⟩ :=
        Subtype.ext (show g₀ • zk k = _ by rw [hga])
      rw [← hlg, smulS_sub hm' hc₀', Pi.sub_apply, sub_eq_zero, e1, hsub]
      rcases lt_or_ge r 0 with hr0 | hr0
      · rw [LB_smulS hc₀L _ r hr0]
        exact hneg r hr0
      · obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, by omega⟩
        rw [smulSeries_eq_coeff_delta hc₀L (M := (r' : ℤ) + 1) (fun s _ hs => by simp [hc₀, hs]) _ (J := 0)
          (by simp) r' (by omega)]
        rw [hpos r' (by omega), hga]
        have hc₀0 : c₀ 0 = (PD.p : LL) ^ σ • μ k := by simp [hc₀]
        rw [hc₀0]
        simp only [hμ, hcm]
        try rfl
    have hb := expansion_vanishes_below (LB_sub (LB_mono hm (min_le_left m 0)) (LB_mono hc₀L (min_le_right m 0)))
      (Mi c) V₀ hV₀0 _ hdiff
    intro s hs
    have := hb s (by omega)
    rw [Pi.sub_apply, sub_eq_zero] at this
    rw [this]
  choose dz hdzE hdzL hdz using hzE

  have hp''x := pole_clearing_multiplier W T Mi hi hp5 c hp''m
  obtain ⟨d'', hd''E, ⟨m'', hm''⟩, hd''e⟩ := hexE _ hp''x
  have hd''π : ∀ s < (η : ℤ) + 1 - Mi c, π (d'' s) = 0 := by
    have hprim : IsPrimitiveRoot ζ (PD.p ^ (0 + 1)) := by rwa [zero_add, pow_one]
    have hLv := (h4 T hT c 0 ζ hprim).1 ⟨g₀ • p'', hp''x⟩
    have h1 : ∀ r < (η : ℤ) + 1, smulS (X ^ Mi c * V₀) (fun j => π (d'' j)) r = 0 := by
      intro r hr
      rw [← hlg, ← smulS_linMap π hm'' _ r, hd''e, hπ, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Formalism.MainNotions.UnusedSlot80.LevR.filLev_anti W T c 0 (by omega) (hLv r)
    have hL : LB m'' (fun j => π (d'' j)) := fun j hj => by simp [hm'' j hj]
    intro s hs
    exact expansion_vanishes_below hL (Mi c) V₀ hV₀0 _ h1 s hs

  obtain ⟨mdd, hmdd⟩ := hdd
  have hwE : Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T c ζ w dd := by
    refine ⟨⟨mdd, hmdd⟩, W.Q ^ K, hK, ?_, fun k => ?_⟩
    · rw [map_pow, hQq, hu]
      exact pow_ne_zero _ (mul_ne_zero X_ne_zero (by intro h; exact hu0 (by rw [h, map_zero])))
    · rw [hexp, map_pow, hQq, hu]; rfl
  obtain ⟨-, -, hAdd, hOs, hAs, -, -⟩ := ER
  have hPE := hAs Pc w dd hwE

  have hLHS : ∀ s : Finset (Fin N), Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T c ζ (∑ k ∈ s, ak k • zk k)
      (∑ k ∈ s, Formalism.MainNotions.RamifiedCoefficientChains.Sh.conv (W.lev c ζ (ak k)) (dz k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have := hOs 0 w dd hwE
      rw [zero_smul] at this
      convert this using 1
      funext k; simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact hAdd _ _ _ _ (hAs _ _ _ (hdzE k)) ih
  have hRHS : Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T c ζ
      (((PD.p : ℕ) : O) ^ (2 * σ) • (Pc • w) - Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 X₀ • p'')
      ((fun k => algebraMap O LL (((PD.p : ℕ) : O) ^ (2 * σ)) •
          Formalism.MainNotions.RamifiedCoefficientChains.Sh.conv (W.lev c ζ Pc) dd k) +
        (fun k => algebraMap O LL (-1) •
          Formalism.MainNotions.RamifiedCoefficientChains.Sh.conv (W.lev c ζ (Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 X₀)) d'' k)) := by
    rw [sub_eq_add_neg, ← neg_one_smul O (Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 X₀ • p'')]
    exact hAdd _ _ _ _ (hOs _ _ _ hPE) (hOs _ _ _ (hAs _ _ _ hd''E))
  have hEq := isExp_unique W T c ζ (hrel ▸ hLHS Finset.univ) hRHS

  refine ⟨N, ak, wk, fun k => averageRing_mem_invariants W κ (a k), fun k => ⟨hwkN k, (hwkI k).1⟩, ?_⟩
  intro R hR
  have hER := congrArg (fun f => π (f R)) hEq
  simp only [Finset.sum_apply, Pi.add_apply, map_sum, map_add, map_smul] at hER

  have hl1 : ∀ k, π (Formalism.MainNotions.RamifiedCoefficientChains.Sh.conv (W.lev c ζ (ak k)) (dz k) R) =
      coeff R (W.lev c ζ (ak k)) • π ((PD.p : LL) ^ σ • μ k) := by
    intro k
    obtain ⟨mk, hmk⟩ := hdzL k
    rw [conv_eq, smulS_linMap π hmk]
    have hL : LB mk (fun j => π (dz k j)) := fun j hj => by simp [hmk j hj]
    rw [smulSeries_eq_coeff_delta hL (M := (X₀ : ℤ)) (fun s hs hs0 => by rw [hdz k s hs, if_neg hs0, map_zero])
      _ (J := 0) (by simp) R (by omega)]
    rw [hdz k 0 (by omega), if_pos rfl]

  have hPc0 : ∀ j < η, coeff j (W.lev c ζ Pc) = 0 := by
    intro j hj
    rw [hPc, map_mul, map_pow, map_pow, hqp, mul_pow, ← mul_assoc, coeff_mul_X_pow', if_neg (by omega)]
  have hl2 : π (Formalism.MainNotions.RamifiedCoefficientChains.Sh.conv (W.lev c ζ Pc) dd R) = coeff R (W.lev c ζ Pc) • π (dd 0) := by
    rw [conv_eq, smulS_linMap π hmdd]
    have hL : LB mdd (fun j => π (dd j)) := fun j hj => by simp [hmdd j hj]
    rw [smulSeries_eq_coeff_delta hL (M := (bb : ℤ)) (fun s hs hs0 => by
      rw [hπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hddF s hs hs0) _ hPc0 R
      (by omega)]

  have hf0 : ∀ j < X₀, coeff j (W.lev c ζ (Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 X₀)) = 0 := by
    intro j hj
    rw [Formalism.MainNotions.CrystallineLiftingInputs.fMX, map_mul, map_pow, map_pow, ← qP_eq_qp, qP_eq_qp, hqp, mul_pow,
      ← mul_assoc, coeff_mul_X_pow', if_neg (by omega)]
  have hl3 : π (Formalism.MainNotions.RamifiedCoefficientChains.Sh.conv (W.lev c ζ (Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 X₀)) d'' R) = 0 := by
    rw [conv_eq, smulS_linMap π hm'']
    have hL : LB m'' (fun j => π (d'' j)) := fun j hj => by simp [hm'' j hj]
    exact smulSeries_eq_zero_below hL hd''π _ hf0 R (by omega)
  rw [Finset.sum_congr rfl fun k _ => hl1 k, hl2, hl3, smul_zero, add_zero] at hER

  have hσ0 : (PD.p : LL) ^ σ ≠ 0 := pow_ne_zero _ hp
  simp only [map_smul, map_pow, map_natCast] at hER
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← hπ]
  refine (smul_eq_zero.mp ?_).resolve_left hσ0
  rw [map_sub, map_sum, smul_sub, Finset.smul_sum]
  have e3 : ∑ k, (PD.p : LL) ^ σ • π (coeff R (W.lev c ζ (ak k)) • μ k) =
      ∑ k, coeff R (W.lev c ζ (ak k)) • ((PD.p : LL) ^ σ • π (μ k)) :=
    Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
  rw [e3, hER, map_smul]
  simp only [smul_smul]
  rw [← sub_smul]
  convert zero_smul LL (π (dd 0)) using 2
  ring
end Formalism.MainNotions.N.Pv.LocalLengthBound
