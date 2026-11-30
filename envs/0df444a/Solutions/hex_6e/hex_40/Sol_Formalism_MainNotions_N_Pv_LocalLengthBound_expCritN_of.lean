-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.expCritN_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:41.204011+00:00
-- url     : https://prove2.me/submissions/2c6d6740-d52a-4342-a776-80da73b90e98

import Mathlib
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
import Theorems.hex_58.hex_be.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_self
import Theorems.hex_11.hex_c2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_smulA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_43.hex_36.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_Q_eq_q
import Theorems.hex_27.hex_17.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_lev_q_eq
import Theorems.hex_ca.hex_d3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Q_eq_q
import Theorems.hex_71.hex_20.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_Dg_smulS
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_06.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_X_pow
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_83.hex_8b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_eat_qp
import Theorems.hex_58.hex_02.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gam_q
import Theorems.hex_91.hex_9b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_unique
import Theorems.hex_47.hex_7a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_levN_smulS
import Theorems.hex_2a.hex_1e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_memCrit_of
import Theorems.hex_58.hex_7c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_p_ne_zero_LL
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_eb.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_Q_eq_q
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_5b.hex_6c.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__D_smulA_308cfdd6df7d
import Theorems.hex_8f.hex_cf.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL__D_smulA_af20ba8b4216
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_ba.hex_b3.Thm_P2M_Formalism_MainNotions_WachCoordinates__D_smulA_f04494b12ada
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
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hdom : IsDomain O)
    (hFr : IsFractionRing O LL) (h1 : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeFree W) (h3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W)
    (h4 : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hD : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hΓ : GamNΔ W) (hΔ : PtTrans W) :
    ∀ (T : LocLat G Qp LL O), IsCrys PD T.ρ → ∀ (i : ZMod n) (ζ : LL), IsPrimitiveRoot ζ PD.p →
      ∀ (x : W.DD T) (d : ℤ → T.V ⊗[Qp] BdR), Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x →
        Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T i ζ x d →
        ((∃ k : ℕ, Formalism.MainNotions.LiftingTheory.qp W ^ k • x ∈ W.N T) →
          (x ∈ W.N T ↔ ∀ k, d k ∈ Formalism.MainNotions.WachCoordinates.FilLev W T i 0 (-k))) := by
  intro T hT i ζ hζ x d hDL hd ⟨k, hk⟩
  have hs : W.s = 1 := hA.2.1
  haveI := hdom
  have hp := p_ne_zero_LL W
  have hFl : Antitone (Formalism.MainNotions.WachCoordinates.FilLev W T i 0) := Formalism.MainNotions.UnusedSlot80.LevR.filLev_anti W T i 0
  constructor
  · intro hx j
    rw [isExp_unique W T i ζ hd (isExp_self W T i ζ hx)]
    exact (h4 T hT i 0 ζ (by rwa [zero_add, pow_one])).1 ⟨x, hx⟩ j
  · intro hcoef
    obtain ⟨w, hw⟩ := hR.2.2.2.2.1
    rw [eat_qp] at hw
    have hQ : W.Q = (w : LetA O n) * Formalism.MainNotions.LiftingTheory.qp W := by rw [MC.Q_eq_q W hs, hw]
    have hQk : W.Q ^ k • x ∈ W.N T := by
      rw [hQ, mul_pow, mul_smul]; exact (W.N T).smul_mem _ hk
    refine memCrit_of W hA hFr h1 h3 h4 h5 hD T hT i x k hQk hDL.1 fun ζ' hζ' j => ?_

    obtain ⟨u, hu0, hq⟩ := MC.lev_q_eq W i hζ hp
    have hlevQ : W.lev i ζ W.Q = PowerSeries.X * u := by rw [MC.Q_eq_q W hs]; exact hq
    obtain ⟨m, hm⟩ := hd.1
    have hEQ : W.levN T i ζ ⟨W.Q ^ k • x, hQk⟩ = smulS ((PowerSeries.X * u) ^ k) d := by
      have := isExp_unique W T i ζ (isExp_self W T i ζ hQk) (isExp_smulA W T i ζ hd (W.Q ^ k))
      rw [this, map_pow, hlevQ]
    have hDgζ : ∀ j : ℤ, W.levN T i ζ ⟨W.Q ^ k • x, hQk⟩ j ∈
        Formalism.MainNotions.WachCoordinates.FilLev W T i 0 ((k : ℤ) - j) := by
      intro j
      rw [hEQ, mul_pow, smulS_mul hm, smulS_X_pow (LB_smulS hm _)]
      have := Dg_smulS hFl hm (s := 0) (fun j => by simpa using hcoef j) (u ^ k) (j - k)
      simp only at this ⊢
      rwa [show (0 : ℤ) - (j - (k : ℤ)) = (k : ℤ) - j by ring] at this

    obtain ⟨δ, hδ, a, hζa, hv⟩ := hΔ ζ' ζ hζ' hζ
    have hγy : W.γD T δ (W.Q ^ k • x) ∈ W.N T := W.N_Γ T δ _ hQk
    obtain ⟨vv, hvv, hvu⟩ := gam_q W δ
    obtain ⟨vU, rfl⟩ := hvu
    have hγQ : W.γA δ W.Q = W.Q * vU := by rw [MC.Q_eq_q W hs]; exact hvv
    have eγ : W.γD T δ (W.Q ^ k • x) = ((vU : LetA O n) ^ k) • (W.Q ^ k • x) := by
      rw [RL.γD_smulA, map_pow, hDL.2 δ hδ, hγQ, mul_pow, mul_comm, mul_smul]
    have eback : W.Q ^ k • x = (((vU⁻¹ : (LetA O n)ˣ) : LetA O n) ^ k) • W.γD T δ (W.Q ^ k • x) := by
      rw [eγ, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]
    have hsub : (⟨W.Q ^ k • x, hQk⟩ : ↥(W.N T)) =
        (((vU⁻¹ : (LetA O n)ˣ) : LetA O n) ^ k) • (⟨W.γD T δ (W.Q ^ k • x), hγy⟩ : ↥(W.N T)) :=
      Subtype.ext eback
    have htr : ∀ j, W.levN T i ζ' ⟨W.γD T δ (W.Q ^ k • x), hγy⟩ j =
        (algebraMap O LL (W.χΓ δ : O)) ^ j • W.levN T i ζ ⟨W.Q ^ k • x, hQk⟩ j :=
      fun j => hΓ T hT i ζ' ζ δ a hζ' hζa hv ⟨W.Q ^ k • x, hQk⟩ hγy j
    have hDg' : ∀ j : ℤ, W.levN T i ζ' ⟨W.γD T δ (W.Q ^ k • x), hγy⟩ j ∈
        Formalism.MainNotions.WachCoordinates.FilLev W T i 0 ((k : ℤ) - j) := fun j => by
      rw [htr j]; exact Submodule.smul_mem _ _ (hDgζ j)
    obtain ⟨m', hm'⟩ := W.levN_supp T i ζ' ⟨W.γD T δ (W.Q ^ k • x), hγy⟩
    rw [hsub, levN_smulS]
    exact Dg_smulS hFl hm' hDg' _ j
end Formalism.MainNotions.N.Pv.LocalLengthBound
