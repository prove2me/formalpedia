-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.h2Bound_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:06:05.778234+00:00
-- url     : https://prove2.me/submissions/2fa42175-d762-4f08-9f7d-9454e46839de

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
import Theorems.hex_cb.hex_02.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_scalar_integrality_relation
import Theorems.hex_82.hex_9b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_kernel_rank_bound
import Theorems.hex_ca.hex_e7.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_integral_coordinate_of_relation
import Theorems.hex_c0.hex_74.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_exponent_bound_second
import Theorems.hex_81.hex_df.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_filtration_gap_vanishing
import Theorems.hex_f6.hex_e9.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_comparison_linear_sum
import Theorems.hex_ce.hex_40.Thm_Formalism_CL_CSharpG_top_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5f.hex_f8.Thm_Formalism_KernelCokernelLengths_RowDegreeJointLemmas_aR_nonneg
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_77.hex_b3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_div_unique
import Theorems.hex_fc.hex_9e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRing_of
import Theorems.hex_81.hex_bd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gamma_levels_expansion
import Theorems.hex_58.hex_7c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_p_ne_zero_LL
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_9f.hex_e0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_parity_succ
import Theorems.hex_db.hex_a5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_aR_nonneg
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_bb.hex_3c.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumpsLet__c81dfb4865c4
import Theorems.hex_be.hex_bb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded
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
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n)
    [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
    (hinj : Function.Injective (algebraMap O LL))
    (hΔ : IsUnit ((W.DelF.card : ℕ) : O))
    (hC2 : Formalism.MainNotions.CrystallineLiftingInputs.PowerSeriesDVRFactorisation)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (h4 : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W)
    (hT2 : Formalism.MainNotions.CrystallineLiftingInputs.TTool2 W) (hTH : Formalism.MainNotions.CrystallineLiftingInputs.THor W)
    (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    (hχ0 : algebraMap O LL (W.χΓ W.gam : O) ≠ 0)
    (hχ : ∀ i : ℤ, i ≠ 0 → (algebraMap O LL (W.χΓ W.gam : O)) ^ i ≠ 1)
    (hγN : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (c : ZMod n) (ζ : LL), IsPrimitiveRoot ζ PD.p →
      ∀ (x : W.DD T) (hx : x ∈ W.N T) (hγx : W.γ T x ∈ W.N T) (k : ℤ),
        W.levN T c ζ ⟨W.γ T x, hγx⟩ k = (algebraMap O LL (W.χΓ W.gam : O)) ^ k • W.levN T c ζ ⟨x, hx⟩ k)
    (hγA : ∀ (c : ZMod n) (ζ : LL), IsPrimitiveRoot ζ PD.p → ∀ f : LetA O n,
      W.lev c ζ (W.γA W.gam f) = PowerSeries.rescale (algebraMap O LL (W.χΓ W.gam : O)) (W.lev c ζ f)) :
    H2Bound W := by
  intro d T₁ T₂ F b S η m hset c hc
  have hset' := hset
  obtain ⟨hCA, hl, hn, ⟨hDom, hDVR, hFrac⟩, -, hSur, -, -, hbig, hhalf⟩ := hset'
  haveI := hDom
  haveI := hDVR
  haveI := hFrac
  have hCA' := hCA
  obtain ⟨hbij, hs, hp2⟩ := hCA
  have hK1 : Module.finrank K₀ K = 1 := Formalism.MainNotions.UnusedSlot80.SatW.finrank_one_of_bij' hbij
  have hT₂ : IsCrys PD T₂.ρ := hSur.2.1
  obtain ⟨-, -, h9₂⟩ := h9 T₂ hT₂ hs hp2
  obtain ⟨hR, hmod₂⟩ := h9₂ hK1
  have h5₂ := h5 T₂ (boxM d b S η) (boxH d b S η) hT₂ (rk_jumpsLet₂ W hE hC hQ hset)
  have hN : GamN W := fun T hT i ζ hζ x hx k => hγN T hT i ζ hζ x x.2 hx k
  have hA' : GamA W := hγA
  have hcD : (c.val + d) % 2 = 0 := (Finset.mem_filter.mp hc).2
  have hcU : ((c - 1).val + d) % 2 ≠ 0 := by
    have := Formalism.MainNotions.RamifiedCoefficientChains.S9.parity_succ hn d (c - 1)
    rw [sub_add_cancel, hcD] at this
    exact fun h => this h.symm
  have hboxH : boxH d b S η (c - 1) = b (c - 1) + S := by unfold boxH; rw [if_neg hcU]
  have hboxM : boxM d b S η c = b c + S := by unfold boxM; rw [if_pos hcD]
  have hpu : ¬ IsUnit ((PD.p : ℕ) : O) := by
    intro hu
    have htop : Ideal.span {((PD.p : ℕ) : O)} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
    have h1 : (1 : O) = 0 := by
      apply IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := Ideal.span {((PD.p : ℕ) : O)})) 1
      intro k
      rw [htop, Ideal.top_pow, Submodule.top_smul]
      exact SModEq.top
    exact one_ne_zero h1

  have hl2 : 2 ≤ PD.p := by omega
  have haR := Formalism.MainNotions.RamifiedCoefficientChains.aR_nonneg PD.p (Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η) hl2
  have hb1 : ∀ i, 1 ≤ b i := by
    intro i
    have h1 := hbig i
    have h2 : (1 : ℝ) ≤ b i := by
      have : (0 : ℝ) ≤ η := by positivity
      linarith
    exact_mod_cast h2
  have hle : ∀ i, b i ≤ Finset.univ.sup b := fun i => Finset.le_sup (Finset.mem_univ i)
  have hH1 : b c + S + η ≤ Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η := by
    unfold Formalism.MainNotions.RamifiedCoefficientChains.hpar; have := hle c; omega
  have hH2 : b (c - 1) + S ≤ Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S + η := by
    unfold Formalism.MainNotions.RamifiedCoefficientChains.hpar; have := hle (c - 1); omega
  have hby : (b c : ℝ) / (PD.p : ℝ) ≤ ((b (c - 1) + S : ℕ) : ℝ) := by
    have h1 := hhalf (c - 1)
    have h2 : (b c : ℝ) ≤ ((Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S : ℕ) : ℝ) := by
      have : b c ≤ Formalism.MainNotions.RamifiedCoefficientChains.hpar n b S := by unfold Formalism.MainNotions.RamifiedCoefficientChains.hpar; have := hle c; omega
      exact_mod_cast this
    have hl' : (2 : ℝ) ≤ PD.p := by exact_mod_cast hl2
    have h3 : (b c : ℝ) / PD.p ≤ (b c : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hl'
    push_cast
    have : (0 : ℝ) ≤ S := by positivity
    linarith
  set X₀ : ℕ := 2 * b c + S + η with hX₀
  set σ : ℕ := ⌈(X₀ : ℝ) / ((PD.p : ℝ) - 1) ^ 2 + 1⌉₊ with hσ
  refine ⟨σ + h2cp PD.p (boxH d b S η (c - 1)) (b c), ?_, ?_⟩
  · rw [hboxH]
    exact exponent_bound_second PD.p _ (b c) (b (c - 1)) S η hl hH1 hH2 (hb1 _) hby
  intro ζ hζ u hu hu0 w hw K hK dd hdd hexp

  have hddF : ∀ s < (b c : ℤ), s ≠ 0 → dd s ∈ Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-(η : ℤ)) := by
    have hγw : W.γ T₂ w - w ∈ W.N T₂ := by
      obtain ⟨y', hy'N, -, hy'⟩ := hw.2.2.2
      rw [hy', pow_one]; exact (W.N T₂).smul_mem _ hy'N
    have hLv : ∀ (x : ↥(W.N T₂)) (k : ℤ), W.levN T₂ c ζ x k ∈ Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-k) :=
      (h4 T₂ hT₂ c 0 ζ (by rwa [zero_add, pow_one])).1
    obtain ⟨d', ⟨m', hm'⟩, hde, hχd⟩ := gamma_levels_expansion W T₂ hs c ζ hLv _ hχ0
      (fun x hx hγx k => hγN T₂ hT₂ c ζ hζ x hx hγx k) (hγA c ζ hζ) u hu hu0 hK hγw
    obtain ⟨md, hmd⟩ := hdd
    have hdd' : dd = d' := div_unique (m := min md m') (LB_mono hmd (min_le_left _ _))
      (LB_mono hm' (min_le_right _ _)) u hu0 K (hexp.symm.trans hde)
    intro s hs hs0
    have hmem : dd s ∈ Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-s) := by
      have h1 := hχd s
      rw [← hdd'] at h1
      have hne : (algebraMap O LL (W.χΓ W.gam : O)) ^ s - 1 ≠ 0 := sub_ne_zero.mpr (hχ s hs0)
      have := Submodule.smul_mem _ (((algebraMap O LL (W.χΓ W.gam : O)) ^ s - 1)⁻¹) h1
      rwa [inv_smul_smul₀ hne] at this
    rcases le_or_gt s η with hsη | hsη
    · exact Formalism.MainNotions.UnusedSlot80.LevR.filLev_anti W T₂ c 0 (by omega) hmem
    · rw [← filtration_gap_vanishing W hE hC hQ hset c hcD s (by omega) hs]; exact hmem

  obtain ⟨N, ak, wk, hakm, hwk, hKR⟩ := kernel_rank_bound W hT2 hTH h4 hN hA' hR hCA' hl hΔ T₂ hT₂ hmod₂
    (boxM d b S η) (boxH d b S η) h5₂ c ζ hζ η (b c) X₀ σ (Or.inr ⟨rfl, rfl, rfl⟩) (by omega)
    (by rw [hboxM]; omega) w hw.2.1 hw.1 K hK dd hdd u hu hu0 hexp hddF
  set Fl := Formalism.MainNotions.WachCoordinates.FilLev W T₂ c 0 (-(η : ℤ)) with hFl
  set π := Fl.mkQ with hπ
  set Pc : LetA O n := Formalism.MainNotions.LiftingTheory.pk W 1 ^ boxH d b S η (c - 1) * Formalism.MainNotions.LiftingTheory.qp W ^ η with hPc
  set μ : Fin N → T₂.V ⊗[Qp] BdR := fun k => ιV PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V)
    (φVB PD (LL := LL) (V := T₂.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T₂ (wk k)))) with hμ
  have hrel : ∀ R < b c + η, ((PD.p : LL) ^ σ * coeff R (W.lev c ζ Pc)) • π (dd 0) =
      ∑ k, coeff R (W.lev c ζ (ak k)) • π (μ k) := by
    intro R hR
    have h0 : π (((PD.p : LL) ^ σ * coeff R (W.lev c ζ Pc)) • dd 0 -
        ∑ k, coeff R (W.lev c ζ (ak k)) • μ k) = 0 := by
      rw [hπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hKR R hR
    rw [map_sub, map_sum, sub_eq_zero, map_smul] at h0
    rw [h0]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  obtain ⟨⟨Sq, hSq, hqp⟩, -, hpku⟩ := expRing_of W hR hCA' c ζ hζ
  have hPη : (PD.p : LL) ^ σ * coeff η (W.lev c ζ Pc) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (p_ne_zero_LL W)) ?_
    rw [hPc, map_mul, map_pow, map_pow, hqp, mul_pow, ← mul_assoc, coeff_mul_X_pow', if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hpku.map constantCoeff).ne_zero)
      (pow_ne_zero _ (hSq.map constantCoeff).ne_zero)
  have hSL : ∀ (mm : Fin N → O) (θ : LL), (∀ R < b c + η,
      ∑ k, algebraMap O LL (mm k) * coeff R (W.lev c ζ (ak k)) =
        θ * ((PD.p : LL) ^ σ * coeff R (W.lev c ζ Pc))) →
      ∃ o : O, algebraMap O LL o = (PD.p : LL) ^ (σ + h2cp PD.p (boxH d b S η (c - 1)) (b c)) * θ := by
    intro mm θ hθ
    have hα : ∑ k, mm k • ak k ∈ W.AΔ := Subalgebra.sum_mem _ fun k _ => W.AΔ.smul_mem (hakm k) _
    obtain ⟨o, ho⟩ := scalar_integrality_relation hC2 hR hCA' hpu hinj c ζ hζ (boxH d b S η (c - 1)) (b c) η (hb1 c)
      (by rw [hboxH]; exact hby) _ hα ((PD.p : LL) ^ σ * θ) (fun R hR => by
        rw [map_sum, map_sum]
        simp only [map_smul, coeff_smul]
        simp only [Algebra.smul_def]
        rw [hθ R hR, qP_eq_qp]
        ring)
    exact ⟨o, by rw [ho, pow_add]; ring⟩
  obtain ⟨o, ho⟩ := integral_coordinate_of_relation hinj (fun k => π (μ k)) (π (dd 0)) (b c + η) η (by have := hb1 c; omega)
    (fun R => (PD.p : LL) ^ σ * coeff R (W.lev c ζ Pc)) hPη (fun R k => coeff R (W.lev c ζ (ak k)))
    hrel _ hSL
  refine ⟨∑ k, o k • wk k, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hwk k), ?_⟩
  rw [comparison_linear_sum W T₂ o wk (fun k => (hwk k).1)]
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← hπ]
  simp only [map_sum, map_smul, map_sub]
  rw [ho, sub_eq_zero]
end Formalism.MainNotions.N.Pv.LocalLengthBound
