-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_IndefiniteRowSideFullHecke_degFlPoly_eval__8dfbf1765a1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:28.618626+00:00
-- url     : https://prove2.me/submissions/5d666bb4-1e21-427e-a4dd-e2e8a9310c40

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_a4.hex_e5.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenFibreExists
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_ca.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightPolynomialWeightFormStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ec.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverDegreeOneRealisationStatement
import Definitions.hex_0d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyArithmeticStatement
import Definitions.hex_45.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyModelBaseMetricStatement
import Definitions.hex_93.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataUniformisedStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformisedDegreePolynomialAntisymmetricStatement
import Definitions.hex_c1.hex_bd.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFlAn
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_1e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphFactor
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_9e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainArithVarietyStatement
import Definitions.hex_86.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquationsStatement
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOneStatement
import Definitions.hex_ee.hex_43.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainUnitLogIntegralStatement
import Definitions.hex_92.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SymmetricFormPolynomialCoeffStatement
import Definitions.hex_19.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_WeightMapInjectiveStatement
import Definitions.hex_a2.hex_69.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_WeightGapDeltaEqAntisymmetricStatement
import Definitions.hex_24.hex_09.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoCoeffGapDeltaOneStatement
import Definitions.hex_1f.hex_64.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoFactorialProductEqStatement
import Definitions.hex_8b.hex_50.Def_Development_WeilBound_CoreStatements_IntegralPointHeights_NegativeIntegralPoints_FlDegFree
import Theorems.hex_03.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_IndefiniteRowSideFullHecke_FlDegC_arith
import Theorems.hex_37.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_IndefiniteRowSideFullHecke_FlDegC_fsHerm_smooth
import Theorems.hex_95.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_IndefiniteRowSideFullHecke_FlDegC_len_eq_cellDim
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_IndefiniteRowSideFullHecke_FlDegC_tower
import Theorems.hex_71.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_IndefiniteRowSideFullHecke_FlDegC_alg_const
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_IndefiniteRowSideFullHecke_FlDegC_degFl_vand
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_f0.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_PlurRe_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_3c.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Top_flagDeg_eq_weyl
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_09.hex_c1.Thm_GlobalTheory_T_flag_height_polynomial_weight_form
import Theorems.hex_b8.hex_61.Thm_GlobalTheory_T_flag_variety_boundary_dimension_drop
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_T_log_integral_multilinear
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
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
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_Xgp_per_diag_PerDiag_PlurRe_congr
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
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
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.IndefiniteRowSideFullHecke.FlDegC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.IndefiniteRowSideFullHecke
namespace GlobalTheory.CompanionTheory.Ar.IndefiniteRowSideFullHecke
theorem _root_.solution : PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) [Nonempty Ψ] (lam : Wt Ψ N), 2 ≤ N → eval (fun x => lam x.1 x.2) (PB.degFlPoly Ψ N) = flagDeg lam := by
  intro hIn II hII Ψ _ _ N _ lam hN
  obtain ⟨c, hC⟩ := degFl_vand hIn II hII Ψ N hN
  have hAr := (GlobalTheory.T.flag_variety_boundary_dimension_drop Ψ N hN).1
  have hL := (GlobalTheory.T.flag_height_polynomial_weight_form hIn II hII Ψ N hN hAr).2
  have hchain : IsChain (id : FlBlock Ψ N → FlBlock Ψ N) := ⟨Function.injective_id, fun _ q _ _ => ⟨q, rfl⟩⟩
  haveI hK : Nonempty (FlBlock Ψ N) := ⟨(Classical.arbitrary Ψ, ⟨0, by omega⟩)⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (FlBlock Ψ N) = n + 1 :=
    ⟨Fintype.card (FlBlock Ψ N) - 1, by have := Fintype.card_pos (α := FlBlock Ψ N); omega⟩
  obtain ⟨e, w, hcnt, hval⟩ := tower hIn II hII n (FlBlock Ψ N) hn id hchain
  have he : e = antisymDegree Ψ N := by
    have h1 := (arith (id : FlBlock Ψ N → FlBlock Ψ N) hchain).2.2.2
    have h2 := hAr.2.2.2
    have h3 : ringKrullDim (MRing (FlIdx Ψ N) ⧸ PFl Ψ N) = ((cellDim (id : FlBlock Ψ N → FlBlock Ψ N) + 1 + Fintype.card (FlBlock Ψ N) : ℕ) : WithBot ℕ∞) := h1
    rw [h3] at h2
    have h4 : cellDim (id : FlBlock Ψ N → FlBlock Ψ N) + 1 + Fintype.card (FlBlock Ψ N) = antisymDegree Ψ N + 1 + Fintype.card (FlBlock Ψ N) := by
      exact_mod_cast h2
    rw [len_eq_cellDim id w hcnt]
    omega
  subst he
  let pr : FlBlock Ψ N → Ψ × Fin N := fun q => (q.1, ⟨q.2, by have := q.2.2; omega⟩)
  have hpr : ∀ q, PB.yLineFl Ψ N (pr q) = unitLine (id : FlBlock Ψ N → FlBlock Ψ N) q := by
    intro q
    show fsHerm _ _ = fsHerm _ _
    congr 1
    funext q'
    simp [pr, Prod.ext_iff, Fin.ext_iff]
  let a : (Fin (antisymDegree Ψ N) → Ψ × Fin N) → ℝ := fun w' =>
    ptsIntegral (PFl Ψ N) (pot fun r => PB.yLineFl Ψ N (w' r)) fun _ => 1
  have ha : a (fun r => pr (w r)) = 1 := by
    show ptsIntegral (PFl Ψ N) (pot fun r => PB.yLineFl Ψ N (pr (w r))) (fun _ => 1) = 1
    simp only [hpr]
    exact hval
  have hsmY : ∀ p, IsSmoothHerm (PB.yLineFl Ψ N p) := fun p => fsHerm_smooth _ _
  have hsym : ∀ (π : Equiv.Perm (Fin (antisymDegree Ψ N))) (w' : Fin (antisymDegree Ψ N) → Ψ × Fin N),
      a (w' ∘ π) = a w' := by
    intro π w'
    have := (GlobalTheory.T.log_integral_multilinear II hII (FlBlock Ψ N) (FlIdx Ψ N) (PFl Ψ N) (antisymDegree Ψ N) Unit
      (fun _ => fsHerm (FlIdx Ψ N) 0) (fun _ _ => 0) hAr (fun _ => fsHerm_smooth _ _)).2
      (fun r => PB.yLineFl Ψ N (w' r)) (fun r => PB.yLineFl Ψ N (w' (π r))) π (fun _ => hsmY _) (fun _ => hsmY _)
      (fun _ => rfl)
    exact this
  have hcnt' : ∀ p : Ψ × Fin N, (Finset.univ.filter fun r => pr (w r) = p).card = N - 1 - (p.2 : ℕ) := by
    rintro ⟨τ, i⟩
    by_cases hi : (i : ℕ) < N - 1
    · have : (Finset.univ.filter fun r => pr (w r) = (τ, i)) = Finset.univ.filter fun r => w r = (τ, ⟨i, hi⟩) := by
        ext r
        simp [pr, Prod.ext_iff, Fin.ext_iff]
      rw [this, hcnt]
      rfl
    · have : (Finset.univ.filter fun r => pr (w r) = (τ, i)) = ∅ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have h2 := congrArg (fun x : Ψ × Fin N => (x.2 : ℕ)) h
        have := (w r).2.2
        simp only [pr] at h2
        omega
      rw [this]
      simp
      omega
  have hcst := alg_const Ψ N (antisymDegree Ψ N) a c (fun r => pr (w r)) hcnt' hsym ha (hL ▸ hC)
  obtain ⟨hW, -, -⟩ := flagDeg_eq_weyl Ψ N lam
  have hdim : Top.dimFl Ψ N = antisymDegree Ψ N := by
    simp [Top.dimFl, antisymDegree, Nat.choose_two_right]
  have hΔ : eval (fun x : Ψ × Fin N => lam x.1 x.2) (antisymDelta Ψ N) =
      ∏ τ, ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (lam τ a - lam τ b) := by
    simp [antisymDelta, map_prod]
  have hsplit : ∏ τ, ∏ i : Fin N, ∏ k : Fin N, (if i < k then (lam τ i - lam τ k) / ((k : ℝ) - (i : ℝ)) else 1) =
      (∏ τ, ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (lam τ a - lam τ b)) /
        ∏ _τ : Ψ, ∏ i : Fin N, ∏ k : Fin N, (if i < k then ((k : ℝ) - (i : ℝ)) else 1) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hI : Finset.Ioi i = Finset.univ.filter fun k => i < k := by
      ext k
      simp
    rw [hI, Finset.prod_filter, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hC, map_mul, eval_C, hW, hdim, hsplit, hΔ]
  have hPr : (∏ _τ : Ψ, ∏ i : Fin N, ∏ k : Fin N, (if i < k then ((k : ℝ) - (i : ℝ)) else 1)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcst
    exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hcst.symm
  rw [← hcst]
  field_simp
end GlobalTheory.CompanionTheory.Ar.IndefiniteRowSideFullHecke
