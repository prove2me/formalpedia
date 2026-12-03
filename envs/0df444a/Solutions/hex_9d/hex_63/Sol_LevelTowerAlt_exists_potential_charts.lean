-- Prove2me | solution 1 for LevelTowerAlt.exists_potential_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:32:32.441261+00:00
-- url     : https://prove2.me/submissions/754918c9-9cac-4e85-bcfd-efc287cf3b82

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
import Definitions.hex_ce.hex_97.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPotentialCharts
import Theorems.hex_43.hex_01.Thm_LevelTowerAlt_Charts_IsChartOf_conj
import Theorems.hex_22.hex_fc.Thm_LevelTowerAlt_Charts_IsChartOf_conj_iff
import Theorems.hex_99.hex_3a.Thm_LevelTowerAlt_Charts_IsChartOf_conj_ball
import Theorems.hex_5a.hex_15.Thm_LevelTowerAlt_Charts_IsChartOf_mem_bd
import Theorems.hex_2d.hex_23.Thm_LevelTowerAlt_Charts_good_chart
import Theorems.hex_44.hex_98.Thm_LevelTowerAlt_Charts_exists_eps
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_d6.hex_59.Thm_LevelTowerAlt_Charts_Good_affine
import Theorems.hex_1a.hex_43.Thm_LevelTowerAlt_Charts_Good_cj
import Theorems.hex_2b.hex_7d.Thm_LevelTowerAlt_Charts_Good_exists_chart
import Theorems.hex_42.hex_48.Thm_LevelTowerAlt_Charts_cj_cj
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_5f.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_cond_316c4d34b69f
import Theorems.hex_45.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_cond_bac5aea4635c
import Theorems.hex_51.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_cond_486996f34029
import Theorems.hex_22.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_cond_ec84fd83f2cc
import Theorems.hex_5b.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_cond_f9f2c3ab48b3
import Theorems.hex_12.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_cond_95b17f3446db
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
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
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt.Charts Metric Set
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (M : XModel D) (ref : HermLine J) (r : Fin D.nCharts → (Fin D.n → ℂ) → ℝ), IsSmoothHerm ref → IsConjInvariantH ref → (∀ a t, 0 < r a t) → ∃ (P : GroundTheory.Heights₂.Heights.Regular.PotentialCharts M.atlas) (S : Fin P.N → Finset (Fin D.n)) (κ : Equiv.Perm (Fin P.N)), ThRef M ref P.th ∧ Adapted M P S ∧ FromSnc M P ∧ SymmCharts M P κ ∧ ∀ j, ∃ (a : Fin D.nCharts) (t₀ : Fin D.n → ℂ) (ε : ℝ), ‖t₀‖ ≤ 1 / 2 ∧ 0 < ε ∧ 2 * ε ≤ r a t₀ ∧ ε ≤ 1 / 4 ∧ ((∀ t ∈ (P.chart j).target, (P.chart j).symm t = M.proj ((D.chart a).γ (t₀ + (ε : ℂ) • t)) ∧ P.q j t = Real.log (ref.h ((D.chart a).γ (t₀ + (ε : ℂ) • t)))) ∨ ∀ t ∈ (P.chart j).target, (P.chart j).symm t = M.proj (conjVec ((D.chart a).γ (t₀ + (ε : ℂ) • star t))) ∧ P.q j t = Real.log (ref.h ((D.chart a).γ (t₀ + (ε : ℂ) • star t)))) := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D M ref r hr hrc hr0
  classical
  let I := {p : Fin D.nCharts × (Fin D.n → ℂ) // ‖p.2‖ ≤ 1 / 2}
  choose ε hε0 hεr hε4 hεs using fun p : I => exists_eps p.1.2 (hr0 p.1.1 p.1.2)
  let g : I → (Fin D.n → ℂ) → (Σ k, J k) → ℂ := fun p t => (D.chart p.1.1).γ (p.1.2 + (ε p : ℂ) • t)
  let g' : I × Bool → (Fin D.n → ℂ) → (Σ k, J k) → ℂ := fun i => cond i.2 (cj (g i.1)) (g i.1)
  have hg : ∀ p, Good (mCoordIdeal D.y) (g p) := fun p => (good_chart D p.1.1).affine p.2 (hε0 p) (hε4 p)
  have hg' : ∀ i, Good (mCoordIdeal D.y) (g' i) := by
    rintro ⟨p, _ | _⟩
    exacts [hg p, (hg p).cj]
  have hg0 : ∀ p, g p 0 = (D.chart p.1.1).γ p.1.2 := fun p =>
    congrArg (D.chart p.1.1).γ (by rw [smul_zero, add_zero] : p.1.2 + (ε p : ℂ) • (0 : Fin D.n → ℂ) = p.1.2)
  choose E hEt hEs hEc using fun i => (hg' i).exists_chart M
  have hE : ∀ i, IsChartOf M (g' i) (E i) := fun i => ⟨hg' i, hEt i, hEs i, hEc i⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun p : I => (E (p, false)).source ∩ E (p, false) ⁻¹' ball 0 (1 / 4))
    (fun p => (E _).isOpen_inter_preimage isOpen_ball) (fun x _ => by
      obtain ⟨z, hz, rfl⟩ := M.surj x
      obtain ⟨a, t, ht, c, hc, e⟩ := D.chart_cover z hz
      have h0 : (0 : Fin D.n → ℂ) ∈ (E (⟨(a, t), ht⟩, false)).target := hEt _ ▸ mem_ball_self one_pos
      have e0 : g' (⟨(a, t), ht⟩, false) 0 = (D.chart a).γ t := hg0 ⟨(a, t), ht⟩
      have e1 : M.proj z = (E (⟨(a, t), ht⟩, false)).symm 0 := by
        rw [hEs]
        exact ((M.fibre _ ((hg' _).mem _ (mem_ball_self one_pos)) _ hz).2 ⟨c, hc, by rw [e0]; exact e⟩).symm
      refine mem_iUnion.2 ⟨⟨(a, t), ht⟩, ?_⟩
      rw [e1]
      refine ⟨(E _).map_target h0, ?_⟩
      rw [mem_preimage, (E _).right_inv h0]
      exact mem_ball_self (by norm_num))
  let sg := (Fintype.equivFin (F × Bool)).symm
  let ix : Fin (Fintype.card (F × Bool)) → I × Bool := fun j => ((sg j).1.1, (sg j).2)
  let fl : Equiv.Perm (F × Bool) := Equiv.prodCongr (Equiv.refl _) Equiv.boolNot
  let κ : Equiv.Perm (Fin (Fintype.card (F × Bool))) := (sg.trans fl).trans sg.symm
  have hκ : ∀ j, ix (κ j) = ((ix j).1, !(ix j).2) := fun j => by
    simp [ix, κ, fl, Equiv.boolNot]
  have hcj : ∀ j, g' (ix (κ j)) = cj (g' (ix j)) := fun j => by
    rw [hκ]
    rcases ix j with ⟨p, _ | _⟩
    · rfl
    · exact (cj_cj _).symm
  have hκκ : ∀ j, κ (κ j) = j := fun j => by
    have : ∀ x, fl (fl x) = x := fun x => by simp [fl, Equiv.boolNot, Prod.map]
    simp only [κ, Equiv.trans_apply, Equiv.apply_symm_apply, this, Equiv.symm_apply_apply]
  have hqq : ∀ j t, Real.log (ref.h (g' (ix (κ j)) (star t))) = Real.log (ref.h (g' (ix j) t)) := fun j t => by
    rw [hcj]
    simp only [cj, star_star]
    exact congrArg Real.log (hrc _)
  have hcov : ∀ x, ∃ j, x ∈ (E (ix j)).source ∩ E (ix j) ⁻¹' ball 0 (1 / 4) := fun x => by
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (hF (mem_univ x))
    refine ⟨sg.symm (⟨p, hp⟩, false), ?_⟩
    simpa only [ix, Equiv.apply_symm_apply] using hx
  have hdis : ∀ i : I × Bool, (∀ t, g' i t = (D.chart i.1.1.1).γ (i.1.1.2 + (ε i.1 : ℂ) • t)) ∨
      ∀ t, g' i t = conjVec ((D.chart i.1.1.1).γ (i.1.1.2 + (ε i.1 : ℂ) • star t)) := by
    rintro ⟨p, _ | _⟩
    exacts [Or.inl fun _ => rfl, Or.inr fun _ => rfl]
  refine ⟨famCharts (fun j => g' (ix j)) (fun j => E (ix j)) (fun j => hE _) hcov ref hr,
    fun j => Finset.univ.filter fun i => (i : ℕ) < (D.chart (ix j).1.1.1).a ∧ (ix j).1.1.2 i = 0, κ,
    fun x y hy => ⟨_, OpenPartialHomeomorph.open_source _, hy, subset_rfl, _, (hE _).sec, (hE _).holo, fun _ => 0,
      fun _ => analyticOnNhd_const, fun _ _ => sub_self _⟩,
    fun j z hz hs => ?_, fun j => ⟨hEt _, (ix j).1.1.1, (ix j).1.1.2, ε (ix j).1, (ix j).1.2, hε0 _, hε4 _,
      fun i _ hi => hεs _ i hi, ?_⟩, ⟨hκκ, hqq, fun j z hz => ?_⟩,
    fun j => ⟨(ix j).1.1.1, (ix j).1.1.2, ε (ix j).1, (ix j).1.2, hε0 _, hεr _, hε4 _, ?_⟩⟩
  · have hs' : M.proj z ∈ (E (ix j)).source := hs
    have ht : ‖E (ix j) (M.proj z)‖ < 2 := (mem_ball_zero_iff.1 ((hE _).mem_ball hs')).trans one_lt_two
    change _ ↔ E (ix j) (M.proj z) ∈ _
    rw [(hE _).mem_bd hz hs']
    rcases hdis (ix j) with h | h
    · rw [h, SncPiece.mem_bd_iff D (ix j).1.2 (hε0 _) (hε4 _) (fun i _ hi => hεs _ i hi) ht]
      simp [ReciprocityTheory.AnForm.A.coordDiv]
    · rw [h, SncPiece.conj_mem_bd_iff, SncPiece.mem_bd_iff D (ix j).1.2 (hε0 _) (hε4 _) (fun i _ hi => hεs _ i hi)
        (by rwa [norm_star])]
      simp [ReciprocityTheory.AnForm.A.coordDiv]
  · exact (hdis (ix j)).imp (fun h t _ => (hEs _ t).trans (congrArg M.proj (h t)))
      fun h t _ => (hEs _ t).trans (congrArg M.proj (h t))
  · have h' : IsChartOf M (cj (g' (ix j))) (E (ix (κ j))) := hcj j ▸ hE (ix (κ j))
    exact ⟨(hE _).conj_iff h' hz, (hE _).conj_ball h' hz _, (hE _).conj_ball h' hz _,
      fun hs => ((hE _).conj h' hz hs).2⟩
  · refine (hdis (ix j)).imp (fun h t _ => ⟨(hEs _ t).trans (congrArg M.proj (h t)), ?_⟩)
      fun h t _ => ⟨(hEs _ t).trans (congrArg M.proj (h t)), ?_⟩
    · change Real.log (ref.h (g' (ix j) t)) = _
      rw [h]
    · change Real.log (ref.h (g' (ix j) t)) = _
      rw [h]
      exact congrArg Real.log (hrc _)
end LevelTowerAlt
