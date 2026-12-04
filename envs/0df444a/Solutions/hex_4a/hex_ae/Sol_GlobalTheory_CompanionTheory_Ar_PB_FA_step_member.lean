-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FA.step_member
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:32:13.487882+00:00
-- url     : https://prove2.me/submissions/28feb6fc-e72d-4071-9742-41583f31a737

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
import Definitions.hex_71.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlatWeightExtends
import Definitions.hex_bc.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagBundlePartialBlockMapStatement
import Definitions.hex_6e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedAtlasProjection
import Definitions.hex_77.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBundleMetricLineStatement
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_cd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothFunctionAsDegreeZeroMetric
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_f8.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingWeightRegFamilyTransport
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_94.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalNeZeroOfNotMem
import Definitions.hex_43.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NotMemMcPtsTop
import Definitions.hex_b1.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightDescendsOfSameOrbit
import Definitions.hex_d1.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsSmoothHermPullHerm
import Definitions.hex_e1.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MCoordIdealCompLeImageZ
import Definitions.hex_26.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelAnalyticDataExists
import Theorems.hex_78.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_central_regular
import Theorems.hex_9f.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_deg0_orbit
import Theorems.hex_58.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_dy_eq_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_b2.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_BlockPot_samePot_block
import Theorems.hex_4c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_dy_eq_zero
import Theorems.hex_75.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_flat_off_boundary
import Theorems.hex_9a.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_ImageIdeal_mCoordIdeal_comp_le_imageZ
import Theorems.hex_b2.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_StepLine_exists_stepLine
import Theorems.hex_fb.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_StepMap_factor
import Theorems.hex_da.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_isBlockMap_stepV
import Theorems.hex_7c.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_mem_range_step
import Theorems.hex_78.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_weight_descends_of_sameOrbit
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_c0.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_holoMap_of_blockProj
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_PB_PshPull_isPsh_pull
import Theorems.hex_6b.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_PB_SncPull_pullback_projection
import Theorems.hex_b1.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_PB_Transport_singWeight_regFamily_transport
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_7c.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_PB_enlarging_constants_smooth_members
import Theorems.hex_c1.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_exists_hermLine_log_eq_of_smooth
import Theorems.hex_5e.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_fs_pos_potential
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_70.hex_55.Thm_GlobalTheory_T_flag_bundle_partial_block_map
import Theorems.hex_0b.hex_c2.Thm_GlobalTheory_T_partial_flag_bundle_metric_line
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FA
theorem _root_.solution (hR : RegGlobalStatement) (hP : PullbackStatement) [Fintype Ψ] [DecidableEq Ψ]
    (M : FlagModel y Ψ N j) {n e : ℕ} (BM : BaseMetric M n) (R : AnLogRes (mCoordIdeal y) ⊤ e)
    (pr : R.X → BM.Rb.X) (hp : HoloMap R.A BM.Rb.A pr)
    (hdim : e = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2))
    (hb : ∀ x, SameOrbit (basePart M.blk (R.lift x x)) (BM.Rb.lift (pr x) (pr x)))
    (pL : IsPotential R.A (BM.L.pullback pr hp.1))
    (sL : IsSection R.A (BM.L.pullback pr hp.1) fun x y => BM.s (pr x) (pr y))
    (nL : IsSNC R.A (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) BM.m fun k => pr ⁻¹' BM.W k)
    (p : Ψ × Fin N) :
    ∃ (ph : R.X → ℝ) (phT : ℝ → R.X → ℝ) (line : ℝ → HermLine ι) (C₅ C t₀ : ℝ),
      IsStepMember BM R pr hp p ph phT line C₅ C t₀ := by
  have hv := isBlockMap_stepV M p
  obtain ⟨e', Rp, -, prp, hq, hpts, hch⟩ := GlobalTheory.T.flag_bundle_partial_block_map K ι Φ y Ψ N j M n e BM.Rb hdim (· = p) (PartialFlagBlocks M p)
    (stepIdx M p) Subtype.val (stepV M p) hv (mem_range_step M p)
  obtain ⟨pL', sL', nL', B, hB⟩ := GlobalTheory.CompanionTheory.Ar.PB.SncPull.pullback_projection e' n Rp.X BM.Rb.X Rp.A BM.Rb.A BM.Bat prp hq BM.L BM.s BM.nb BM.m
    BM.W BM.potL BM.sec BM.snc BM.norm_le hch
  have hkeep : ∀ k, ((∀ p', M.blk p' ≠ some k) ∨ M.blk p = some k) →
      k ∈ Set.range (Subtype.val : PartialFlagBlocks M p → K) := fun k hk => ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨ph', C₅, hw1, -, hsw, hgb⟩ := GlobalTheory.T.partial_flag_bundle_metric_line K ι Φ y Ψ N j M n e BM p (PartialFlagBlocks M p) (stepIdx M p)
    Subtype.val (stepV M p) hv hkeep e' Rp prp hq B hpts pL' sL' nL' hB
  have hn' : ∀ x, logNormSec (BM.L.pullback prp hq.1) (fun x y => BM.s (prp x) (prp y)) x ≤ 0 :=
    fun x => BM.norm_le (prp x)
  have hn : ∀ x, logNormSec (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) x ≤ 0 :=
    fun x => BM.norm_le (pr x)
  obtain ⟨hA', hfs', hΘ'⟩ := GlobalTheory.CompanionTheory.Ar.PB.fs_pos_potential (PartialFlagBlocks M p) (stepIdx M p) _ e' Rp
  obtain ⟨hA, hfs, hΘ⟩ := GlobalTheory.CompanionTheory.Ar.PB.fs_pos_potential K ι _ e R
  obtain ⟨h, hh, hso⟩ := GlobalTheory.CompanionTheory.Ar.PB.Proj.holoMap_of_blockProj (PartialFlagBlocks M p) (stepIdx M p) K ι Subtype.val (stepV M p) _ _ ⊤ e' e Rp R hv
    (GlobalTheory.CompanionTheory.Ar.PB.FA.ImageIdeal.mCoordIdeal_comp_le_imageZ K ι (PartialFlagBlocks M p) (stepIdx M p) Subtype.val (stepV M p) Φ y hv)
  obtain ⟨hfac, hinj⟩ := GlobalTheory.CompanionTheory.Ar.PB.FA.StepMap.factor K ι Φ y Ψ N j M p n e e' BM.Rb R Rp pr prp h hb hpts hso
  have hreg : ∃ (ph₂ : Rp.X → ℝ) (phT₂ : ℝ → Rp.X → ℝ) (C₅₂ C t₀ : ℝ),
      IsSingWeight Rp.A (BM.L.pullback prp hq.1) (fun x y => BM.s (prp x) (prp y))
        (potOf Rp (fsHerm (stepIdx M p) fun k => M.dy p k.1)) ph₂ C₅₂ ∧
      IsRegFamily Rp.A (potOf Rp (fsHerm (stepIdx M p) fun _ => 1)) (BM.L.pullback prp hq.1)
        (fun x y => BM.s (prp x) (prp y)) (potOf Rp (fsHerm (stepIdx M p) fun k => M.dy p k.1)) ph₂ phT₂ C t₀ ∧
      IsRegFamilyC2 Rp.A (fun x y => BM.s (prp x) (prp y)) ph₂ phT₂ ∧
      (∀ x, prp x ∉ bdry BM.s → ph₂ x = ph' x) ∧
      ((p.2 : ℕ) + 1 = N → Rp.A.Smooth ph₂ ∧ (∀ t, phT₂ t = ph₂) ∧
        IsPsh Rp.A (potOf Rp (fsHerm (stepIdx M p) (fun k => M.dy p k.1)) + LocPot.ofFun ph₂) ∧
        IsPsh Rp.A ((potOf Rp (fsHerm (stepIdx M p) (fun k => M.dy p k.1)) + LocPot.ofFun ph₂).rsmul (-1))) := by
    by_cases hc : (p.2 : ℕ) + 1 = N
    · have flat := GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.flat_off_boundary K ι Φ y Ψ N j M n BM p hc (PartialFlagBlocks M p) (stepIdx M p) Subtype.val (stepV M p) hv
        (fun k hk => hkeep k (Or.inl hk)) e' Rp prp hq ph' hpts hw1
      obtain ⟨u', C₀, hu', heq, p1, p2, s1, r1, c1⟩ := central_regular Rp.A
        (potOf Rp (fsHerm (stepIdx M p) fun _ => 1)) _ _ BM.m _ pL' sL' nL' hn' (hA' _ hfs') hΘ' _ ph' C₅ hsw flat.2
      exact ⟨u', fun _ => u', C₀, C₀, _, s1, r1, c1, heq, fun _ => ⟨hu', fun _ => rfl, p1, p2⟩⟩
    · obtain ⟨C, t₀, phT, r, c⟩ := hR Rp.A B (potOf Rp (fsHerm (stepIdx M p) fun _ => 1)) _ _ BM.m _ (hA' _ hfs') hΘ'
        pL' sL' nL' hn' hB _ ph' C₅ hsw hgb
      exact ⟨ph', phT, C₅, C, t₀, hsw, r, c, fun _ _ => rfl, fun h => absurd h hc⟩
  obtain ⟨ph₂, phT₂, C₅₂, C, t₀, s2, r2, c2, heq, hcen⟩ := hreg
  have hw := GlobalTheory.CompanionTheory.Ar.PB.FA.weight_descends_of_sameOrbit K ι Φ y Ψ N j M p e e' R Rp h (BM.hom p) (fsHerm ι (M.dy p)) ph'
    {x | prp x ∉ bdry BM.s} (BM.hom_deg p) hso hw1
  obtain rfl : pr = prp ∘ h := funext fun x => (hfac x).symm
  obtain ⟨C', t₀', h1, h2, h3⟩ := hP Rp.A R.A h hh (potOf Rp (fsHerm (stepIdx M p) fun _ => 1)) _
    (potOf R (fsHerm ι fun _ => 1)) _ BM.m _ BM.m _ (hA' _ hfs') hΘ' (hA _ hfs) hΘ pL' sL' nL' hn' nL _ ph₂ phT₂ C₅₂ C t₀
    s2 r2 c2
  have hfsd : IsPotential R.A (potOf R (fsHerm ι (M.dy p))) := hA _ (GroundTheory.Heights₂.Heights.LowerBoundFree.FlagHeightMultilinear.isSmoothHerm_fsHerm _)
  have hsp := GlobalTheory.CompanionTheory.Ar.PB.FA.BlockPot.samePot_block K ι (PartialFlagBlocks M p) (stepIdx M p) Subtype.val (stepV M p) _ _ _ _ e e' R Rp h hh (M.dy p) hv
    (dy_eq_zero M p) hso
  have tr := GlobalTheory.CompanionTheory.Ar.PB.Transport.singWeight_regFamily_transport e R.X R.A (potOf R (fsHerm ι fun _ => 1)) _ _ _ _ (ph₂ ∘ h) (fun t => phT₂ t ∘ h) C₅₂ C'
    t₀' (hA _ hfs) sL hfsd h1.1 hsp
  obtain ⟨T, hT⟩ : ∃ T, T = min (min t₀ t₀') (Real.exp (-1)) := ⟨_, rfl⟩
  have hT0 : 0 < T := by
    rw [hT]
    exact lt_min (lt_min r2.1 h2.1) (Real.exp_pos _)
  have hT1 : T ≤ t₀ := by rw [hT]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hT2 : T ≤ t₀' := by rw [hT]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hT3 : T ≤ Real.exp (-1) := by rw [hT]; exact min_le_right _ _
  have reg' := (GlobalTheory.CompanionTheory.Ar.PB.enlarging_constants_smooth_members e R.X R.A _ _ _ BM.nb BM.m _ pL sL nL hn (hA _ hfs) hΘ).2.1 _ _ _ _ _ |C'| T le_rfl hT0 hT2
    hT3 (tr.2 h2) hfsd
  have hB2 : ∀ t, ∃ Bt : HermLine (stepIdx M p), Bt.a = 0 ∧ (0 < t → t ≤ T → IsSmoothHerm Bt ∧
      ∀ x, Real.log (Bt.h (Rp.lift x x)) = phT₂ t x) := by
    intro t
    by_cases ht : 0 < t ∧ t ≤ T
    · obtain ⟨Bt, a0, hs, hl⟩ := GlobalTheory.CompanionTheory.Ar.PB.exists_hermLine_log_eq_of_smooth _ _ _ e' Rp (phT₂ t) (r2.2.2 t ht.1 (ht.2.trans hT1)).1
      exact ⟨Bt, a0, fun _ _ => ⟨hs, hl⟩⟩
    · exact ⟨fsHerm _ 0, rfl, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose Bf hBa hBs using hB2
  choose line hla hlon hls hll using fun t => GlobalTheory.CompanionTheory.Ar.PB.FA.StepLine.exists_stepLine K ι Φ y Ψ N j M p (Bf t) (hBa t)
  refine ⟨ph₂ ∘ h, fun t => phT₂ t ∘ h, line, C₅₂, |C'|, T, tr.1 h1, reg', h3, hla, hlon, ?_, ?_, ?_, ?_⟩
  · intro t h0 ht
    obtain ⟨hs, hl⟩ := hBs t h0 ht
    refine ⟨hls t hs, fun x => ?_⟩
    rw [hll t _ (R.mem x x (R.mem_U x)).1, ← deg0_orbit (Bf t) (hBa t) (hso x), hl]
    rfl
  · intro x hx
    rw [hw x hx]
    simp only [Function.comp]
    rw [heq _ hx]
  · intro x x' hx hk
    have e1 := hinj x x' hx hk
    exact ⟨by simp only [Function.comp, e1], fun t => by simp only [Function.comp, e1]⟩
  · intro hc t
    obtain ⟨hsm, hc1, p1, p2⟩ := hcen hc
    have hpp := GlobalTheory.CompanionTheory.Ar.PB.PshPull.isPsh_pull e e' R.X Rp.X R.A Rp.A h hh _ _ ph₂ hfsd (hA' _ (GroundTheory.Heights₂.Heights.LowerBoundFree.FlagHeightMultilinear.isSmoothHerm_fsHerm _)) hsm hsp
    refine ⟨?_, ?_, ?_⟩
    · show IsPsh R.A ((_ + LocPot.ofFun (phT₂ t ∘ h)).rsmul (-1))
      rw [hc1 t]
      exact hpp.2 p2
    · show IsPsh R.A (_ + LocPot.ofFun (phT₂ t ∘ h))
      rw [hc1 t]
      exact hpp.1 p1
    · show phT₂ t ∘ h = _
      rw [hc1 t]
end GlobalTheory.CompanionTheory.Ar.PB.FA
