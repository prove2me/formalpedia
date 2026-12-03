-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Cover.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:30:58.418886+00:00
-- url     : https://prove2.me/submissions/57000474-b740-4e90-bdf5-b46639e9dc89

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_b9.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBaseChartAtGoodPointStatement
import Definitions.hex_bf.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousOrbitSectionStatement
import Definitions.hex_54.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatementStatement
import Definitions.hex_e9.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapVarietiesArithmeticStatement
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_f9.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecond
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_cf.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithmeticHeight
import Theorems.hex_de.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Cover_valAt_eq_of_orbit
import Theorems.hex_80.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Cover_fstPt_mem
import Theorems.hex_41.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Cover_minorIJ_shear
import Theorems.hex_a2.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Cover_cb_notMem
import Theorems.hex_88.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Cover_twMinor_of_flag
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_69.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_one
import Theorems.hex_13.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_mCoordIdeal_eq_of_sameOrbit
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main
import Theorems.hex_6c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_exists_isValueAt
import Theorems.hex_c9.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_main
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_98.hex_d8.Thm_GlobalTheory_CompanionTheory_Relay_flag_adjacent_swap_varieties_arithmetic
import Theorems.hex_63.hex_c7.Thm_GlobalTheory_T_exists_base_chart_at_good_point
import Theorems.hex_ac.hex_aa.Thm_GlobalTheory_T_exists_continuous_orbit_section
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_T_flag_adjacent_swap_varieties_arithmetic
import Theorems.hex_13.hex_3b.Thm_GlobalTheory_T_log_period_statement
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
import Theorems.hex_10.hex_8b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__ne_cee9c8bea7a8
import Theorems.hex_fd.hex_c7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__self_3dfec9f712a6
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_16.hex_b6.Thm_PositivityTheory_Xgp_W_Swp_cb_notMem
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
import Theorems.hex_30.hex_cc.Thm_UpperTheory_Reformulated_B_MinorDeterminants_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Cover
open GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Cover
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → IsArithVar (mCoordIdeal y) (d + 2) → ∀ z ∈ mcPts (wP M τ a k₀ ca cb), ∃ (F : FrameData ι Ψ N M.Ω M.blk) (kb : Fin Rb.A.n) (V : Set (Fin n → ℂ)) (bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ) (r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X) (h : Ψ → Matrix (Fin N) (Fin N) ℂ), IsWCtx M Rb τ a b k₀ ca cb d F kb V bl r h ∧ z ∈ wO M Rb τ a k₀ ca cb F kb V r h := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d Rb τ a b k₀ ca cb hb hba hblk hca hcb hA z hz
  obtain ⟨hW, -, -, hImg, -⟩ := GlobalTheory.T.flag_adjacent_swap_varieties_arithmetic K ι Φ y Ψ N j M d τ a b k₀ ca cb hb hba hblk hca hcb hA
  obtain ⟨bs, fr, -⟩ := CPts.main K ι Φ y Ψ N j M
  have hz1 : fstPt k₀ z ∈ mcPts (mCoordIdeal y) := fstPt_mem hImg hz
  have hzb : baseOf M k₀ z ∈ mcPts (mCoordIdeal M.x) := bs _ hz1
  obtain ⟨F, hF, hG⟩ := fr _ hzb
  have hnon : Nonempty Rb.X := by
    obtain ⟨x, -⟩ := Rb.surj _ hzb fun h => by
      have := h.2 1 Submodule.mem_top
      simp at this
    exact ⟨x⟩
  obtain ⟨r, hr1, hr2⟩ := GlobalTheory.T.exists_continuous_orbit_section _ _ _ n Rb hnon
  have hx0 := hr1 _ hzb
  obtain ⟨kb, V, bl, hsrc, hV, hBC⟩ := GlobalTheory.T.exists_base_chart_at_good_point K ι Φ y Ψ N j M n Rb F (r (baseOf M k₀ z))
    (by rw [CovMap.mCoordIdeal_eq_of_sameOrbit hx0]; exact hG)
  obtain ⟨hblm, hblnorm, hblgood, hblorb⟩ := hBC.2.2.2.2 _ hV
  rw [(Rb.A.chart kb).left_inv hsrc] at hblorb
  generalize hzc : bl (Rb.A.chart kb (r (baseOf M k₀ z))) = zc at hblm hblnorm hblgood hblorb
  have horb : SameOrbit zc (baseOf M k₀ z) := orbit_trans (orbit_symm hblorb) hx0
  have hval : ∀ s, (∃ v, IsValueAt M.x s zc v) → valAt M.x s (baseOf M k₀ z) = valAt M.x s zc :=
    fun s hs => valAt_eq_of_orbit hblm hzb (orbit_symm horb) hs
  obtain ⟨c₀, hc₀, he⟩ := horb
  let c : Option K → ℂ := fun o => o.elim 1 fun k => if h : ∀ p, M.blk p ≠ some k then c₀ ⟨k, h⟩ else 1
  have hc : ∀ o, c o ≠ 0 := fun o => by
    rcases o with _ | k
    · exact one_ne_zero
    · by_cases h : ∀ p, M.blk p ≠ some k
      · simp only [c, Option.elim_some, dif_pos h]
        exact hc₀ _
      · simp only [c, Option.elim_some, dif_neg h]
        exact one_ne_zero
  let z' : (Σ o : Option K, ι (o.getD k₀)) → ℂ := fun p => c p.1 * z p
  have hz' : z' ∈ mcPts (wP M τ a k₀ ca cb) := mcPts_smul hW.2.1.2.1 c hc hz
  have hbp : basePart M.blk (fstPt k₀ z') = zc := by
    rw [he]
    funext q
    obtain ⟨⟨k, hk⟩, m⟩ := q
    show c (some k) * z ⟨some k, m⟩ = c₀ ⟨k, hk⟩ * z ⟨some k, m⟩
    simp only [c, Option.elim_some, dif_pos hk]
  have hbp2 : basePart M.blk (sndPt k₀ z') = zc := by
    rw [← hbp]
    funext q
    obtain ⟨⟨k, hk⟩, m⟩ := q
    have hne : k ≠ k₀ := fun e => hk (τ, a) (e ▸ hblk)
    show z' (v₁ k₀ ⟨k, m⟩) = z' (v₀ k₀ ⟨k, m⟩)
    rw [v₁_ne hne]
    rfl
  obtain ⟨h, t, H1, H2⟩ := (GlobalTheory.T.log_period_statement K ι Φ y Ψ N j M d τ a b k₀ ca cb hb hba hblk hca hcb hA F z' hF
    (hbp ▸ hblm) (hbp ▸ hblgood) (hbp ▸ hblnorm)).1 hz'
  have hh := H1.2.1
  refine ⟨F, kb, V, bl, r, h, ⟨hb, hba, hblk, hca, hcb, hA, hF, hBC, hr1, hr2, hh⟩, hz, hsrc, ?_, ?_, ?_⟩
  · rw [hzc] at *
    exact hV
  · intro p k hp
    obtain ⟨A, hA0, hA'⟩ := H1.2.2 p k hp
    have hk : c (some k) = 1 := by
      simp only [c, Option.elim_some]
      exact dif_neg fun e => e p hp
    have hw : ∀ m : ι k, fstPt k₀ z ⟨k, m⟩ =
        A * ∑ I, valAt M.x (F.u ⟨k, m⟩ I) (baseOf M k₀ z) * minorIJ (h p.1) I (stepCols N j p.2) := fun m => by
      have e : fstPt k₀ z' ⟨k, m⟩ = fstPt k₀ z ⟨k, m⟩ := by
        show c (some k) * z ⟨some k, m⟩ = z ⟨some k, m⟩
        rw [hk, one_mul]
      rw [← e, hA' m, hbp]
      congr 1
      exact Finset.sum_congr rfl fun I _ => by
        rw [hval _ (exists_isValueAt hblm (hblgood.2.1 _ I).1)]
    rw [twMinor_of_flag M hF hzb hG hp (hh p.1).1 hw, Matrix.nonsing_inv_mul _ (hh p.1).2.isUnit, CPts.minorIJ_one,
      mul_one]
    exact hA0
  · obtain ⟨A, hA0, hA'⟩ := H2.2.2 (τ, a) k₀ hblk
    have hbd := (H2.2.1 τ).1
    rw [Function.update_self] at hbd
    have hw : ∀ m : ι k₀, sndPt k₀ z ⟨k₀, m⟩ = A * ∑ I, valAt M.x (F.u ⟨k₀, m⟩ I) (baseOf M k₀ z) *
        minorIJ (h τ * (1 + Matrix.single cb ca t)) I (stepCols N j a) := fun m => by
      have e : sndPt k₀ z' ⟨k₀, m⟩ = sndPt k₀ z ⟨k₀, m⟩ := by
        show z' (v₁ k₀ ⟨k₀, m⟩) = z (v₁ k₀ ⟨k₀, m⟩)
        rw [v₁_self]
        exact one_mul _
      rw [← e, hA' m, hbp2, show (τ, a).1 = τ from rfl, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun I _ => by
        rw [hval _ (exists_isValueAt hblm (hblgood.2.1 _ I).1)]
    have := twMinor_of_flag M hF hzb hG (p := (τ, a)) hblk hbd hw (h τ)⁻¹ (stepCols N j a)
    refine fun e0 => hA0 ?_
    rw [show (τ, a).2 = a from rfl] at this
    rw [this, Matrix.nonsing_inv_mul_cancel_left _ _ (hh τ).2.isUnit, minorIJ_shear t (cb_notMem hca hcb), mul_one] at e0
    exact e0
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Cover
