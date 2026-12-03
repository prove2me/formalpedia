-- Prove2me | solution 1 for LevelTowerAlt.lower_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:32:38.558742+00:00
-- url     : https://prove2.me/submissions/c60b9fb1-e999-41a1-94e0-494ff515efc2

import Mathlib
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodDecompositionNearBoundary
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
import Definitions.hex_03.hex_3b.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPhiNormSq
import Theorems.hex_2b.hex_62.Thm_LevelTowerAlt_limit_strong
import Theorems.hex_f3.hex_12.Thm_LevelTowerAlt_eig_indep
import Theorems.hex_68.hex_5c.Thm_LevelTowerAlt_oFamily_image
import Theorems.hex_66.hex_c8.Thm_LevelTowerAlt_exists_phiNormSq
import Theorems.hex_6a.hex_a1.Thm_GlobalTheory_CompanionTheory_Relay_isotropic_sublattice_covolume_positive
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_98.Thm_GlobalTheory_T_exists_eigenComponent_polynomial
import Theorems.hex_b2.hex_e3.Thm_GlobalTheory_T_first_minimum_and_cusp_weight_bounds
import Theorems.hex_ee.hex_c5.Thm_GlobalTheory_T_isotropic_sublattice_covolume_positive
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
namespace LevelTowerAlt
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
    [Module (𝓞 E) Λ] {Ψ : Type} [Fintype Ψ] (L : ActPeriods E n a g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) {m : ℕ}
    (b : Ψ → Fin m → (Fin n → ℂ) → Fin g → ℂ) (hσ : IsCMFam σ) (hm : 1 ≤ m)
    (hb : IsEigFrames (Metric.ball 0 1) L.B σ b) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ w (hw : w ∈ logCover L.a_le), ‖expCover a w‖ < δ →
      -C ≤ (L.riem w hw).logDet (fun τ i => b τ i (expCover a w)) + (L.riem w hw).cuspW σ := by
  classical
  have hne : Nonempty Ψ := by
    by_contra hn
    obtain ⟨s⟩ : Nonempty (E →+* ℂ) := inferInstance
    obtain ⟨τ, -⟩ := (hσ.2 (s.comp (algebraMap (𝓞 E) E))).2 fun ⟨τ, _⟩ => hn ⟨τ⟩
    exact hn ⟨τ⟩
  obtain ⟨W, I, per, Hb, M, u, hI, hsat, hinj, hact, hM, hu, hν⟩ := limit_strong E n a g Λ Ψ L σ m b hσ hb
  have hIW : I ≤ W := fun x hx => ((hI x).1 hx).1
  have hiso : ∀ w (hw : w ∈ logCover L.a_le), IsIsoSub (L.riem w hw).form I :=
    fun w hw x hx y hy => ((hI x).1 hx).2 y (hIW hy)
  have hw₀ : (fun k : Fin n => if k.val < a then (-1 : ℂ) else 0) ∈ logCover L.a_le := by
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · have hi : (Fin.castLE L.a_le i).val < a := i.2
      simp only [hi, if_true]
      norm_num
    · simp [not_lt.2 hk]
  have hfam : ∃ (r : ℕ) (y : Fin r → Λ), (∀ i, y i ∈ I) ∧ LinearIndependent (𝓞 E) y ∧
      (Submodule.span (𝓞 E) (Set.range y)).toAddSubgroup.relIndex I.toAddSubgroup ≠ 0 := by
    by_cases h : I = ⊥
    · refine ⟨0, Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, ?_⟩
      rw [h]
      simp
    · obtain ⟨r, y, -, h1⟩ := (GlobalTheory.T.isotropic_sublattice_covolume_positive E g Λ Ψ (L.riem _ hw₀) σ I hσ (hiso _ hw₀) h).1
      exact ⟨r, y, h1⟩
  obtain ⟨r, y, hy, hli, hidx⟩ := hfam
  let y' : Fin r → W := fun i => ⟨y i, hIW (hy i)⟩
  have hli' : LinearIndependent (𝓞 E) y' := LinearIndependent.of_comp W.subtype hli
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨ν, hν'⟩ := exists_phiNormSq (L.B 0) (fun x y => y ⬝ᵥ Hb *ᵥ star x) _ 1 σ (fun τ i => b τ i 0) _
    (oFamily_image per (L.B 0) hIW hinj hact y' hy hli' hidx) (fun τ => (hb.2 0 h0 τ).1) (fun τ => (hb.2 0 h0 τ).2)
    (fun τ a => ((GlobalTheory.T.exists_eigenComponent_polynomial E (σ τ)).choose_spec _ (L.B 0)).2.1 _)
    fun τ => eig_indep per (L.B 0) M u hinj hact hM hu y' hy hli' (σ τ) (x₀ := b τ ⟨0, hm⟩ 0)
      (by rw [← (hb.2 0 h0 τ).2]; exact Submodule.subset_span ⟨_, rfl⟩) ((hb.2 0 h0 τ).1.ne_zero ⟨0, hm⟩)
  obtain ⟨δ, hδ, h⟩ := (hν ν hν').2 1 one_pos
  refine ⟨min δ 1, lt_min hδ one_pos, 1 - Real.log ν, fun w hw hwδ => ?_⟩
  have h1 := (abs_lt.1 (h w hw (hwδ.trans_le (min_le_left _ _)))).1
  have hz : expCover a w ∈ Metric.ball (0 : Fin n → ℂ) 1 :=
    mem_ball_zero_iff.2 (hwδ.trans_le (min_le_right _ _))
  have hrk : (L.riem w hw).HasRank σ m := fun τ => by
    show Module.finrank ℂ (eigSp (L.B (expCover a w)) (σ τ)) = m
    rw [← (hb.2 _ hz τ).2, finrank_span_eq_card (hb.2 _ hz τ).1, Fintype.card_fin]
  obtain ⟨-, -, h2, h3, -⟩ := GlobalTheory.T.first_minimum_and_cusp_weight_bounds E g Λ Ψ (L.riem w hw) σ m hσ hrk hm
  have h4 : -Real.log ((L.riem w hw).nz σ I) ≤ (L.riem w hw).cuspW σ := by
    by_cases hI0 : I = ⊥
    · have : (L.riem w hw).nz σ I = 1 := by
        refine dif_neg ?_
        rintro ⟨r, v, hr, hv, hl, -⟩
        exact hl.ne_zero ⟨0, hr⟩ (by simpa [hI0] using hv ⟨0, hr⟩)
      rw [this, Real.log_one, neg_zero]
      exact h3
    · exact (h2 I ⟨hI0, hsat, hiso w hw⟩).1
  linarith
end LevelTowerAlt
