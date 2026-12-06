-- Prove2me | solution 1 for GlobalTheory.T.archimedean_flat_decomposition_indexing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:03.823394+00:00
-- url     : https://prove2.me/submissions/2a183ff2-6298-447d-97bd-23ea71f22169

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ArchimedeanFlatDecompositionIndexing
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_ce.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ArchimedeanFlatDecompositionIndexingStatement
import Theorems.hex_5a.hex_0c.Thm_GlobalTheory_LeadJets_cpt_zero
import Theorems.hex_f1.hex_ea.Thm_GlobalTheory_LeadJets_jets
import Theorems.hex_49.hex_09.Thm_GlobalTheory_ManyForms_card_multiLt_succ
import Theorems.hex_a7.hex_da.Thm_GlobalTheory_QuotNoMax_exists_dir
import Theorems.hex_c8.hex_ba.Thm_GlobalTheory_QuotientMax_quot_contOn
import Theorems.hex_ff.hex_bb.Thm_GlobalTheory_QuotientMax_quot_far
import Theorems.hex_b1.hex_21.Thm_GlobalTheory_QuotientMax_quot_inv
import Theorems.hex_06.hex_5a.Thm_GlobalTheory_QuotientMax_quot_near
import Theorems.hex_8e.hex_2b.Thm_GlobalTheory_QuotientMax_sat_open
import Theorems.hex_d2.hex_3d.Thm_GlobalTheory_QuotientMax_sumSq_far
import Theorems.hex_b0.hex_9d.Thm_GlobalTheory_Shares_spanMem_ssgt_zero
import Theorems.hex_e8.hex_85.Thm_GlobalTheory_T_componentModelWeight_dimension_dictionary
import Theorems.hex_59.hex_61.Thm_GlobalTheory_T_levi_log_sum_sq_fibre_zero_and_nonpos_at_max
import Theorems.hex_61.hex_fa.Thm_GlobalTheory_UpperModel_exists_mul_ne
import Theorems.hex_c4.hex_a5.Thm_GlobalTheory_UpperModel_isBddSec_sum
import Theorems.hex_6c.hex_a3.Thm_GlobalTheory_UpperModel_pnorm_pos
import Theorems.hex_20.hex_73.Thm_GlobalTheory_UpperModel_s_xs
import Theorems.hex_75.hex_2b.Thm_GlobalTheory_UpperModel_zero_mem_OmF
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_5d.hex_1f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_cpt_zero__5071344b4ecc
import Theorems.hex_0d.hex_f6.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lact_rmul__89f1ed0b782e
import Theorems.hex_6f.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigC_phla_nsmul
import Theorems.hex_e9.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigC_phla_sub
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_oneF_mem
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_43.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_lact
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_51.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_phla_add_nsmul
import Theorems.hex_28.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_eq
import Theorems.hex_10.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_sq
import Theorems.hex_c4.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_s_diffOn
import Theorems.hex_35.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sumSq_cdAt
import Theorems.hex_44.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sum_pnorm_sq
import Theorems.hex_fa.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sums_pos
import Theorems.hex_a2.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_cd_dmin
import Theorems.hex_b7.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_dmin_ne
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_cpt_zero
import Theorems.hex_a0.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_FD_reductionTheory_holds
import Theorems.hex_4a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_siegelSpaceAlgebra_holds
import Theorems.hex_b3.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_readings_holomorphic_cuspForms
import Theorems.hex_98.hex_47.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_add
import Theorems.hex_cb.hex_36.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_const_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
section Rec
variable {K : Type} [Field K] [NumberField K] (eO : 𝓞 K ≃+* D.what₂.O)
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra (𝓞 K) (R j)]
  [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)]
end Rec
end Formalism.L2.Pj
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.Shares
theorem spanMem_rdR {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (u : WeightFamilies.Wt D j)
    (F : (recB h.toLawsCore).Cusp j u) (k : (T.U j T.σ₀).Comp) :
    rdR h j F k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0 := by
  have hF : F.1 ∈ T.C j u := by
    rw [← cutR_eq T.C hj]; exact F.2
  exact spanMem_ssgt_zero _ _
    (ReciprocityTheory.ChartRestriction.G.PullbackSections.readings_holomorphic_cuspForms (U := T.U j) siegelSpaceAlgebra_holds T.good_σ₀ (wtA u) u.n ⟨F.1, hF⟩ k)
end GlobalTheory.Shares
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.Shares
theorem span_readings_components : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ u : WeightFamilies.Wt D j, (∀ g ∈ R.sp u Set.univ, ∃ f : ∀ k : (T.U j T.σ₀).Comp, Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ, (∀ k, f k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0) ∧ ∀ y, g y = f (e y).1 (e y).2.1) ∧ (∀ (A : ∀ k : (T.U j T.σ₀).Comp, Set (Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ)) (s : Set ((recB h.toLawsCore).Cusp j u)), OntoBy h j u A s → ∀ f : ∀ k : (T.U j T.σ₀).Comp, Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ, (∀ k, f k ∈ A k) → (fun y => f (e y).1 (e y).2.1) ∈ R.sp u s) ∧ ∀ (F : (recB h.toLawsCore).Cusp j u) (k : (T.U j T.σ₀).Comp), rdR h j F k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0 := by
  intro D T h j hj n R e hR u
  refine ⟨fun g hg => ?_, fun A s hA f hf => ?_, fun F k => spanMem_rdR h j hj u F k⟩
  · unfold Rdg.sp at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨F, -, rfl⟩ := hg
      exact ⟨fun k => rdR h j F k, fun k => spanMem_rdR h j hj u F k, fun y => hR.2 u F y⟩
    | zero =>
      exact ⟨fun _ => 0, fun k => (siegelSpaceAlgebra_holds _ _ (laR T j u k) (laR T j u k) 0).2.2.1.1, fun _ => rfl⟩
    | add g g' _ _ hg hg' =>
      obtain ⟨f, hf, e1⟩ := hg
      obtain ⟨f', hf', e2⟩ := hg'
      refine ⟨fun k => f k + f' k,
        fun k => (siegelSpaceAlgebra_holds _ _ (laR T j u k) (laR T j u k) 0).2.2.1.2.1 _ (hf k) _ (hf' k), fun y => ?_⟩
      simp only [Pi.add_apply, e1, e2]
    | smul a g _ hg =>
      obtain ⟨f, hf, e1⟩ := hg
      refine ⟨fun k => a • f k,
        fun k => (siegelSpaceAlgebra_holds _ _ (laR T j u k) (laR T j u k) 0).2.2.1.2.2 a _ (hf k), fun y => ?_⟩
      simp only [Pi.smul_apply, e1]
  · obtain ⟨m, a, F, hF, hsum⟩ := hA f hf
    have : (fun y => f (e y).1 (e y).2.1) = ∑ i, a i • R.ev ((recPlusN h j hj n).inc u (F i)) := by
      funext y
      rw [hsum _ _ (e y).2.2, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, hR.2 u (F i) y, smul_eq_mul]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i, hF i, rfl⟩)
end GlobalTheory.Shares
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_span_cuspReadings_iff_components : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ u : WeightFamilies.Wt D j, (∀ g ∈ R.sp u Set.univ, ∃ f : ∀ k : (T.U j T.σ₀).Comp, Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ, (∀ k, f k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0) ∧ ∀ y, g y = f (e y).1 (e y).2.1) ∧ (∀ (A : ∀ k : (T.U j T.σ₀).Comp, Set (Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ)) (s : Set ((recB h.toLawsCore).Cusp j u)), OntoBy h j u A s → ∀ f : ∀ k : (T.U j T.σ₀).Comp, Frame ((T.U j T.σ₀).X k).Ψ D.R.r → ℂ, (∀ k, f k ∈ A k) → (fun y => f (e y).1 (e y).2.1) ∈ R.sp u s) ∧ ∀ (F : (recB h.toLawsCore).Cusp j u) (k : (T.U j T.σ₀).Comp), rdR h j F k ∈ ((T.U j T.σ₀).X k).SSgt (laR T j u k) 0 := by
  first | exact @GlobalTheory.Shares.span_readings_components | exact GlobalTheory.Shares.span_readings_components | (intros; apply GlobalTheory.Shares.span_readings_components <;> assumption)
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
noncomputable section
namespace GlobalTheory.QuotientMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ)
theorem exists_max (hf : X.IsBddSec (Xa.Fp + Xa.T • Xa.L) f)
    (hO : ∀ j, (fun z : V (nd X) => f (cpt X (Fl.xs j) z)) =O[𝓝 0] fun z => ‖z‖ ^ (Xa.T + nd X + 7))
    (hpos : ∃ x ∈ X.dom, 0 < quot X Xa Fl f x) :
    ∃ x0 ∈ X.dom, (∃ k, Fl.s k x0 ≠ 0) ∧ 0 < quot X Xa Fl f x0 ∧
      ∀ x ∈ X.dom, quot X Xa Fl f x ≤ quot X Xa Fl f x0 := by
  obtain ⟨x1, hx1, hε⟩ := hpos
  have hρ : ∀ j, ∃ ρ : ℝ, 0 < ρ ∧
      IsOpen {x | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ z' ∈ Metric.ball (0 : V (nd X)) ρ,
        x = lact γ (rmul (cpt X (Fl.xs j) z') b)} ∧
      ∀ z ∈ Metric.ball (0 : V (nd X)) ρ, cpt X (Fl.xs j) z ∈ X.dom ∧
        quot X Xa Fl f (cpt X (Fl.xs j) z) < quot X Xa Fl f x1 := by
    intro j
    obtain ⟨ρ0, hρ0, hop⟩ := sat_open X (Fl.xs_mem j)
    obtain ⟨ρ1, hρ1, h1⟩ := Metric.eventually_nhds_iff_ball.mp (quot_near X Xa Fl f j (hO j) hε)
    exact ⟨min ρ0 ρ1, lt_min hρ0 hρ1, hop _ (min_le_left _ _),
      fun z hz => h1 z (Metric.ball_subset_ball (min_le_right _ _) hz)⟩
  choose ρ hρ0 hop hsm using hρ
  set U : Set (Frame X.Ψ r) := ⋃ j, {x | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r,
    ∃ z' ∈ Metric.ball (0 : V (nd X)) (ρ j), x = lact γ (rmul (cpt X (Fl.xs j) z') b)} with hUdef
  have hU : IsOpen U := isOpen_iUnion hop
  have hxs : ∀ j, Fl.xs j ∈ U := fun j => Set.mem_iUnion.mpr
    ⟨j, 1, X.Γ.one_mem, ExtFPf.oneF X, ExtFPf.oneF_mem X, 0, Metric.mem_ball_self (hρ0 j), by
      rw [ExtFPf.rmul_oneF, KU.lact_one, VanishPf.cpt_zero]⟩
  have hsat : ∀ x ∈ U, ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ U := by
    intro x hx γ hγ b hb
    obtain ⟨j, γ', hγ', b', hb', z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨j, γ * γ', X.Γ.mul_mem hγ hγ', rmul b' b, ExtFPf.mul_mem X hb' hb,
      z, hz, ?_⟩
    rw [← PoinPf.lact_rmul', KU.lact_lact, ExtFPf.rmul_assoc]
  have hUsm : ∀ x ∈ U, quot X Xa Fl f x < quot X Xa Fl f x1 := by
    intro x hx
    obtain ⟨j, γ', hγ', b', hb', z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    rw [quot_inv X Xa Fl f hf.1 hγ' (hsm j z hz).1 hb']
    exact (hsm j z hz).2
  obtain ⟨d, hd, hfar⟩ := sumSq_far X Xa Fl hU hxs hsat
  obtain ⟨δ, hδ, hsmall⟩ := quot_far X Xa Fl f hf (A := Uᶜ) hd hfar hε
  obtain ⟨Kc, hKc, hKsub, hrep⟩ := reductionTheory_holds r X δ hδ
  have hSpos : ∀ x ∈ Kc \ U, 0 < sumSq X Xa Fl x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hfar x (hKsub hx.1) hx.2)
  have hmove : ∀ x ∈ X.dom, quot X Xa Fl f x1 ≤ quot X Xa Fl f x →
      ∃ y ∈ Kc \ U, quot X Xa Fl f y = quot X Xa Fl f x := by
    intro x hx hle
    have hxU : x ∉ U := fun h => absurd (hUsm x h) (not_lt.mpr hle)
    have hl : δ ≤ X.la1 x := by
      by_contra h
      exact absurd (hsmall x hx hxU (not_le.mp h)) (not_lt.mpr hle)
    obtain ⟨γ, hγ, b, hb, hy⟩ := hrep x hx hl
    have he := quot_inv X Xa Fl f hf.1 hγ hx hb
    exact ⟨_, ⟨hy, fun h => absurd (he ▸ hUsm _ h) (not_lt.mpr hle)⟩, he⟩
  obtain ⟨y1, hy1, he1⟩ := hmove x1 hx1 le_rfl
  obtain ⟨x0, hx0, hmax⟩ := (hKc.diff hU).exists_isMaxOn ⟨y1, hy1⟩
    (quot_contOn X Xa Fl f hf.1 (fun x hx => hKsub hx.1) hSpos)
  have hge : quot X Xa Fl f x1 ≤ quot X Xa Fl f x0 := he1 ▸ hmax hy1
  refine ⟨x0, hKsub hx0.1, ?_, hε.trans_le hge, fun x hx => ?_⟩
  · by_contra h
    push Not at h
    have h0 := hSpos x0 hx0
    simp [sumSq, Data.pnorm, h] at h0
  · rcases le_or_gt (quot X Xa Fl f x1) (quot X Xa Fl f x) with hle | hlt
    · obtain ⟨y, hy, he⟩ := hmove x hx hle
      exact he ▸ hmax hy
    · exact hlt.le.trans hge
end GlobalTheory.QuotientMax
end
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
noncomputable section
namespace GlobalTheory.QuotientMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ)
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ), X.IsBddSec (Xa.Fp + Xa.T • Xa.L) f → (∀ j, (fun z : V (nd X) => f (cpt X (Fl.xs j) z)) =O[𝓝 0] fun z => ‖z‖ ^ (Xa.T + nd X + 7)) → let Φ : Frame X.Ψ r → ℝ := fun x => X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 * X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 * (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) / (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2); (∃ x ∈ X.dom, 0 < Φ x) → ∃ x0 ∈ X.dom, (∃ k, Fl.s k x0 ≠ 0) ∧ 0 < Φ x0 ∧ ∀ x ∈ X.dom, Φ x ≤ Φ x0 := by
  intro E _ _ _ r X Xa Fl f hf hO Φ hpos
  have he : Φ = quot X Xa Fl f := by
    funext x
    simp only [Φ, quot, thetaFac, sumSq, mul_assoc]
  rw [he] at hpos ⊢
  exact exists_max X Xa Fl f hf hO hpos
end GlobalTheory.QuotientMax
end
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.normQuotientThetaFlat_attains_sup_off_common_zeros : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ), X.IsBddSec (Xa.Fp + Xa.T • Xa.L) f → (∀ j, (fun z : V (nd X) => f (cpt X (Fl.xs j) z)) =O[𝓝 0] fun z => ‖z‖ ^ (Xa.T + nd X + 7)) → let Φ : Frame X.Ψ r → ℝ := fun x => X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 * X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 * (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) / (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2); (∃ x ∈ X.dom, 0 < Φ x) → ∃ x0 ∈ X.dom, (∃ k, Fl.s k x0 ≠ 0) ∧ 0 < Φ x0 ∧ ∀ x ∈ X.dom, Φ x ≤ Φ x0 := by
  first | exact @GlobalTheory.QuotientMax.main | exact GlobalTheory.QuotientMax.main | (intros; apply GlobalTheory.QuotientMax.main <;> assumption)
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.QuotNoMax
private theorem contDiffAt_two_log_sum_normSq {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {z0 : V n} (hz : z0 ∈ U) {M : ℕ}
    {w : Fin M → V n → ℂ} (hw : ∀ k, DifferentiableOn ℂ (w k) U)
    (hp : 0 < ∑ k, Complex.normSq (w k z0)) :
    ContDiffAt ℝ 2 (fun z => Real.log (∑ k, Complex.normSq (w k z))) z0 := by
  have h := (OW.sumSq_cdAt hU hw hz).log hp.ne'
  exact_mod_cast contDiffAt_infty.mp h 2
end GlobalTheory.QuotNoMax
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.QuotNoMax
private theorem exists_pow_mul_mul_mem_subring {n : ℕ} {f : V n → ℝ} {x : V n} (c : ℝ) (hf : ContDiffAt ℝ 2 f x)
    {ξ : Fin n → ℂ} :
    (leviV n (fun y => ((c * f y : ℝ) : ℂ)) x ξ).re = c * (leviV n (fun y => (f y : ℂ)) x ξ).re := by
  rw [ReciprocityTheory.L2DbarEstimates.Y.LocalMaximumSecondDerivative.leviV_ofReal_const_mul c hf, Complex.re_ofReal_mul]
end GlobalTheory.QuotNoMax
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.QuotNoMax
private theorem re_leviV_add {n : ℕ} {f g : V n → ℝ} {x : V n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) {ξ : Fin n → ℂ} :
    (leviV n (fun y => ((f y + g y : ℝ) : ℂ)) x ξ).re =
      (leviV n (fun y => (f y : ℂ)) x ξ).re + (leviV n (fun y => (g y : ℂ)) x ξ).re := by
  rw [ReciprocityTheory.L2DbarEstimates.Y.LocalMaximumSecondDerivative.leviV_ofReal_add hf hg, Complex.add_re]
end GlobalTheory.QuotNoMax
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.QuotNoMax
theorem no_localMax {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {z0 : V n} (hz : z0 ∈ U) {a b c d : V n → ℂ}
    (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U) (hc : DifferentiableOn ℂ c U)
    (hd : DifferentiableOn ℂ d U) (ha0 : a z0 ≠ 0) (hb0 : b z0 ≠ 0) (hc0 : c z0 ≠ 0) (hd0 : d z0 ≠ 0)
    {s : Fin n → V n → ℂ} (hs : ∀ k, DifferentiableOn ℂ (s k) U) {k0 : Fin n} (hs0 : s k0 z0 ≠ 0)
    {φ : V n → ℝ} (hφ : ContDiffAt ℝ 2 φ z0)
    (hpos : ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < (leviV n (fun w => ((φ w : ℝ) : ℂ)) z0 ξ).re) (t e : ℝ) :
    ¬ IsLocalMax (fun z => Real.log (Complex.normSq (a z)) + Real.log (Complex.normSq (b z)) +
      Real.log (Complex.normSq (c z)) + t * Real.log (Complex.normSq (d z)) +
      e * Real.log (∑ k, Complex.normSq (s k z)) + (1 / 2) * φ z) z0 := by
  intro hmax
  have hUz : U ∈ 𝓝 z0 := hU.mem_nhds hz
  have hev : ∀ {f : V n → ℂ}, DifferentiableOn ℂ f U → ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ f z := by
    intro f hf
    filter_upwards [hUz] with z hzU using hf.differentiableAt (hU.mem_nhds hzU)
  obtain ⟨ξ, hξ0, hξ⟩ := exists_dir s k0 z0 ((hs k0).differentiableAt hUz).continuousAt hs0
  have hT := GlobalTheory.T.levi_log_sum_sq_fibre_zero_and_nonpos_at_max n z0 ξ

  have hone : ∀ {f : V n → ℂ}, DifferentiableOn ℂ f U → f z0 ≠ 0 →
      (leviV n (fun z => ((Real.log (Complex.normSq (f z)) : ℝ) : ℂ)) z0 ξ).re = 0 := by
    intro f hf hf0
    have hq : ∀ _k : Fin 1, fderiv ℂ (fun z => f z / f z) z0 (WithLp.toLp 2 ξ) = 0 := by
      intro _
      have hc1 : (fun z => f z / f z) =ᶠ[𝓝 z0] fun _ => (1 : ℂ) := by
        filter_upwards [((hf.differentiableAt hUz).continuousAt).eventually_ne hf0] with z hz
          using div_self hz
      rw [hc1.fderiv_eq]
      simp
    have h1 := hT.1 1 (fun _ => f) 0 (fun _ => hev hf) hf0 hq
    have heq : (fun z => ((Real.log (Complex.normSq (f z)) : ℝ) : ℂ)) =
        fun z => ((Real.log (∑ k : Fin 1, ‖(fun _ => f) k z‖ ^ 2) : ℝ) : ℂ) := by
      funext z
      rw [Fin.sum_univ_one, Complex.normSq_eq_norm_sq]
    rw [heq]
    exact h1

  have hS : (leviV n (fun z => ((Real.log (∑ k, Complex.normSq (s k z)) : ℝ) : ℂ)) z0 ξ).re = 0 := by
    have h1 := hT.1 n s k0 (fun k => hev (hs k)) hs0 hξ
    have heq : (fun z => ((Real.log (∑ k, Complex.normSq (s k z)) : ℝ) : ℂ)) =
        fun z => ((Real.log (∑ k, ‖s k z‖ ^ 2) : ℝ) : ℂ) := by
      funext z
      simp only [Complex.normSq_eq_norm_sq]
    rw [heq]
    exact h1

  have cone : ∀ {f : V n → ℂ}, DifferentiableOn ℂ f U → f z0 ≠ 0 →
      ContDiffAt ℝ 2 (fun z => Real.log (Complex.normSq (f z))) z0 := by
    intro f hf hf0
    have h := contDiffAt_two_log_sum_normSq hU hz (w := fun _ : Fin 1 => f) (fun _ => hf)
      (by simpa using Complex.normSq_pos.mpr hf0)
    simpa using h
  have hsp : 0 < ∑ k, Complex.normSq (s k z0) :=
    lt_of_lt_of_le (Complex.normSq_pos.mpr hs0)
      (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (s k z0)) (Finset.mem_univ k0))
  have cA := cone ha ha0
  have cB := cone hb hb0
  have cC := cone hc hc0
  have cD := cone hd hd0
  have cS := contDiffAt_two_log_sum_normSq hU hz hs hsp
  have cDt : ContDiffAt ℝ 2 (fun z => t * Real.log (Complex.normSq (d z))) z0 :=
    contDiffAt_const.mul cD
  have cSe : ContDiffAt ℝ 2 (fun z => e * Real.log (∑ k, Complex.normSq (s k z))) z0 :=
    contDiffAt_const.mul cS
  have cH : ContDiffAt ℝ 2 (fun z => (1 / 2 : ℝ) * φ z) z0 := contDiffAt_const.mul hφ
  have cF := ((((cA.add cB).add cC).add cDt).add cSe).add cH
  have hle := hT.2 _ cF hmax
  rw [re_leviV_add ((((cA.add cB).add cC).add cDt).add cSe) cH,
    re_leviV_add (((cA.add cB).add cC).add cDt) cSe,
    re_leviV_add ((cA.add cB).add cC) cDt,
    re_leviV_add (cA.add cB) cC, re_leviV_add cA cB,
    exists_pow_mul_mul_mem_subring t cD, exists_pow_mul_mul_mem_subring e cS, exists_pow_mul_mul_mem_subring (1 / 2) hφ,
    hone ha ha0, hone hb hb0, hone hc hc0, hone hd hd0, hS] at hle
  have hp := hpos ξ hξ0
  linarith
end GlobalTheory.QuotNoMax
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.QuotNoMax
private theorem contDiffAt_two_phla_cpt {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (la : Wt X.Ψ r) (x0 : Frame X.Ψ r) {z : V (nd X)} (hz : z ∈ OmF X x0) :
    ContDiffAt ℝ 2 (fun w => phla X la (cpt X x0 w)) z := by
  have hO := (OntoB.isOpen_OmF X x0).mem_nhds hz
  have hlog : ∀ τ (i : Fin (r + 1)), ContDiffAt ℝ 2
      (fun w => Real.log ‖dmin X.Gm (cpt X x0 w) τ i‖) z := by
    intro τ i
    have hd : ContDiffAt ℝ 2 (fun w => dmin X.Gm (cpt X x0 w) τ i) z := by
      exact_mod_cast contDiffAt_infty.mp ((OntoB.cd_dmin X x0 τ i).contDiffAt) 2
    exact (hd.norm ℝ (OntoB.dmin_ne hz τ i)).log (norm_ne_zero_iff.mpr (OntoB.dmin_ne hz τ i))
  have hsum : ContDiffAt ℝ 2 (fun w => ∑ τ, ∑ i : Fin r, (la τ i : ℝ) *
      (Real.log ‖dmin X.Gm (cpt X x0 w) τ i.succ‖ -
        Real.log ‖dmin X.Gm (cpt X x0 w) τ i.castSucc‖)) z := by
    refine ContDiffAt.sum fun τ _ => ContDiffAt.sum fun i _ => ?_
    exact contDiffAt_const.mul ((hlog τ i.succ).sub (hlog τ i.castSucc))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hO] with w hw
  have hne : ∀ τ (i : Fin (r + 1)), dmin X.Gm (cpt X x0 w) τ i ≠ 0 :=
    fun τ i => OntoB.dmin_ne hw τ i
  have hq : ∀ τ (i : Fin r), 0 < ‖dmin X.Gm (cpt X x0 w) τ i.succ / dmin X.Gm (cpt X x0 w) τ i.castSucc‖ :=
    fun τ i => norm_pos_iff.mpr (div_ne_zero (hne _ _) (hne _ _))
  simp only [phla, Data.nfac]
  rw [Real.log_prod (fun τ _ => (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hq τ i) _).ne'),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hq τ i) _).ne'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_rpow (hq τ i), norm_div,
    Real.log_div (norm_ne_zero_iff.mpr (hne _ _)) (norm_ne_zero_iff.mpr (hne _ _))]
  ring
end GlobalTheory.QuotNoMax
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.QuotNoMax
private theorem logq_lemma_4 {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (hf : f x ≠ 0) (h2 : Xa.th2 x ≠ 0) (h1 : Xa.th1 x ≠ 0) (he : Xa.et x ≠ 0)
    (hs : 0 < ∑ k, Complex.normSq (Fl.s k x)) :
    0 < X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2) ∧
    Real.log (X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2)) =
      Real.log (Complex.normSq (f x)) + Real.log (Complex.normSq (Xa.th2 x)) +
      Real.log (Complex.normSq (Xa.th1 x)) +
      ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) * Real.log (Complex.normSq (Xa.et x)) +
      (-((Xa.T : ℝ) + nd X + 6 + 1 / 2)) * Real.log (∑ k, Complex.normSq (Fl.s k x)) +
      (1 / 2) * phla X Xa.L x := by
  have hm : 0 < Xa.i * (Xa.g0 / 2) := by
    obtain ⟨k, hk⟩ := Xa.genus_even
    have := Xa.genus_pos
    have := Xa.i_pos
    exact Nat.mul_pos (by omega) (by omega)
  have hmR : ((Xa.i * (Xa.g0 / 2) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [OW.pnorm_sq X _ f hx, OW.pnorm_sq X _ Xa.th2 hx, OW.pnorm_sq X _ Xa.th1 hx,
    OW.pnorm_sq X _ Xa.et hx, OW.sum_pnorm_sq X _ Fl.s hx]
  have pf := Complex.normSq_pos.mpr hf
  have p2 := Complex.normSq_pos.mpr h2
  have p1 := Complex.normSq_pos.mpr h1
  have pe := Complex.normSq_pos.mpr he
  refine ⟨by positivity, ?_⟩
  rw [Real.log_div, Real.log_rpow, Real.log_mul, Real.log_rpow, Real.log_mul, Real.log_mul,
    Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul]
  · simp only [Real.log_exp]
    rw [OW.phla_add_nsmul X hx, BigC.phla_sub X hx, BigC.phla_sub X hx, BigC.phla_nsmul X hx,
      BigC.phla_nsmul X hx, BigC.phla_nsmul X hx]
    field_simp
    push_cast
    ring
  all_goals positivity
end GlobalTheory.QuotNoMax
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.QuotNoMax
theorem no_pos_max : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ), X.IsSec (Xa.Fp + Xa.T • Xa.L) f → let Φ : Frame X.Ψ r → ℝ := fun x => X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 * X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 * (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) / (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2); ∀ x0 ∈ X.dom, (∃ k, Fl.s k x0 ≠ 0) → 0 < Φ x0 → ¬ ∀ x ∈ X.dom, Φ x ≤ Φ x0 := by
  intro E _ _ _ r X Xa Fl f hf Φ x0 hx0 hk hΦ hmax
  obtain ⟨k0, hk0⟩ := hk
  have hU := OntoB.isOpen_OmF X x0
  have h0U : (0 : V (nd X)) ∈ OmF X x0 := by
    show cpt X x0 0 ∈ X.dom
    rw [DivLC.cpt_zero']
    exact hx0
  have d2 : DifferentiableOn ℂ Xa.th2 X.dom := Xa.secondTheta_vanishes.1.1.1.1
  have d1 : DifferentiableOn ℂ Xa.th1 X.dom := Xa.firstTheta_vanishes.1.1.1.1
  have de : DifferentiableOn ℂ Xa.et X.dom := Xa.et_sec.1
  have ha := OntoB.hol_comp X x0 hf.1
  have hb := OntoB.hol_comp X x0 d2
  have hc := OntoB.hol_comp X x0 d1
  have hd := OntoB.hol_comp X x0 de
  have hs : ∀ k, DifferentiableOn ℂ (fun z => Fl.s k (cpt X x0 z)) (OmF X x0) :=
    fun k => OntoB.hol_comp X x0 (OW.s_diffOn Fl k)

  have hi : Xa.i ≠ 0 := by have := Xa.i_pos; omega
  have hg : Xa.g0 / 2 ≠ 0 := by
    obtain ⟨k, hk⟩ := Xa.genus_even
    have := Xa.genus_pos
    omega
  have hΦ' : 0 < X.pnorm (Xa.Fp + Xa.T • Xa.L) f x0 ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x0 ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x0 ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x0 ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) x0 ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2) := hΦ
  have hf0 : f x0 ≠ 0 := by
    intro h0
    have hp : X.pnorm (Xa.Fp + Xa.T • Xa.L) f x0 = 0 := by rw [OW.pnorm_eq, h0, norm_zero, zero_mul]
    rw [hp] at hΦ'
    simp at hΦ'
  have h20 : Xa.th2 x0 ≠ 0 := by
    intro h0
    have hp : X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x0 = 0 := by
      rw [OW.pnorm_eq, h0, norm_zero, zero_mul]
    rw [hp] at hΦ'
    simp at hΦ'
  have h10 : Xa.th1 x0 ≠ 0 := by
    intro h0
    have hp : X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x0 = 0 := by rw [OW.pnorm_eq, h0, norm_zero, zero_mul]
    rw [hp] at hΦ'
    simp at hΦ'
  have he0 : Xa.et x0 ≠ 0 := by
    intro h0
    have hp : X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x0 = 0 := by
      rw [OW.pnorm_eq, h0, norm_zero, zero_mul]
    rw [hp] at hΦ'
    simp [hi, hg] at hΦ'

  have cont : ∀ {g : Frame X.Ψ r → ℂ}, DifferentiableOn ℂ (fun z => g (cpt X x0 z)) (OmF X x0) →
      g x0 ≠ 0 → ∀ᶠ z in 𝓝 (0 : V (nd X)), g (cpt X x0 z) ≠ 0 := by
    intro g hg' hg0
    exact (hg'.continuousOn.continuousAt (hU.mem_nhds h0U)).eventually_ne
      (by simpa only [DivLC.cpt_zero'] using hg0)
  have hev : ∀ᶠ z in 𝓝 (0 : V (nd X)), cpt X x0 z ∈ X.dom ∧ f (cpt X x0 z) ≠ 0 ∧
      Xa.th2 (cpt X x0 z) ≠ 0 ∧ Xa.th1 (cpt X x0 z) ≠ 0 ∧ Xa.et (cpt X x0 z) ≠ 0 ∧
      Fl.s k0 (cpt X x0 z) ≠ 0 := by
    filter_upwards [hU.mem_nhds h0U, cont ha hf0, cont hb h20, cont hc h10, cont hd he0,
      cont (hs k0) hk0] with z h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hl0 := (logq_lemma_4 X Xa Fl f hx0 hf0 h20 h10 he0 (OW.sums_pos Fl hk0)).2

  have hLM : IsLocalMax (fun z => Real.log (Complex.normSq (f (cpt X x0 z))) +
      Real.log (Complex.normSq (Xa.th2 (cpt X x0 z))) + Real.log (Complex.normSq (Xa.th1 (cpt X x0 z))) +
      ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) * Real.log (Complex.normSq (Xa.et (cpt X x0 z))) +
      (-((Xa.T : ℝ) + nd X + 6 + 1 / 2)) * Real.log (∑ k, Complex.normSq (Fl.s k (cpt X x0 z))) +
      (1 / 2) * phla X Xa.L (cpt X x0 z)) 0 := by
    refine Filter.Eventually.mono hev ?_
    rintro z ⟨hzd, h2, h3, h4, h5, h6⟩
    obtain ⟨hpz, hlz⟩ := logq_lemma_4 X Xa Fl f hzd h2 h3 h4 h5 (OW.sums_pos Fl h6)
    have hle : Real.log (X.pnorm (Xa.Fp + Xa.T • Xa.L) f (cpt X x0 z) ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 (cpt X x0 z) ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 (cpt X x0 z) ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et (cpt X x0 z) ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) (cpt X x0 z) ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2)) ≤ Real.log (X.pnorm (Xa.Fp + Xa.T • Xa.L) f x0 ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x0 ^ 2 *
      X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x0 ^ 2 *
      (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x0 ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) /
      (∑ k, X.pnorm Xa.L (Fl.s k) x0 ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2)) :=
      Real.log_le_log hpz (hmax _ hzd)
    simp only [DivLC.cpt_zero']
    linarith
  exact no_localMax hU h0U ha hb hc hd (by simpa only [DivLC.cpt_zero'] using hf0)
    (by simpa only [DivLC.cpt_zero'] using h20) (by simpa only [DivLC.cpt_zero'] using h10)
    (by simpa only [DivLC.cpt_zero'] using he0) hs (k0 := k0)
    (by simpa only [DivLC.cpt_zero'] using hk0) (contDiffAt_two_phla_cpt X Xa.L x0 h0U)
    (fun ξ hξ => Xa.posL x0 hx0 0 h0U ξ hξ) _ _ hLM
end GlobalTheory.QuotNoMax
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.quotient_no_positive_max_off_common_zeros : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ), X.IsSec (Xa.Fp + Xa.T • Xa.L) f → let Φ : Frame X.Ψ r → ℝ := fun x => X.pnorm (Xa.Fp + Xa.T • Xa.L) f x ^ 2 * X.pnorm ((nd X + 4) • Xa.L - Xa.Fp) Xa.th2 x ^ 2 * X.pnorm (2 • Xa.L - Xa.de) Xa.th1 x ^ 2 * (X.pnorm ((Xa.i * (Xa.g0 / 2)) • Xa.de) Xa.et x ^ 2) ^ ((1 : ℝ) / (Xa.i * (Xa.g0 / 2) : ℕ)) / (∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2) ^ ((Xa.T : ℝ) + nd X + 6 + 1 / 2); ∀ x0 ∈ X.dom, (∃ k, Fl.s k x0 ≠ 0) → 0 < Φ x0 → ¬ ∀ x ∈ X.dom, Φ x ≤ Φ x0 := by
  first | exact @GlobalTheory.QuotNoMax.no_pos_max | exact GlobalTheory.QuotNoMax.no_pos_max | (intros; apply GlobalTheory.QuotNoMax.no_pos_max <;> assumption)
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
namespace GlobalTheory.UpperModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem exists_comb {X : Data E r} {Xa : ArchInM X} (Fl : FlatM X Xa) (e m : ℕ)
    (f : Fin m → Frame X.Ψ r → ℂ) (hf : ∀ q, DifferentiableOn ℂ (f q) X.dom)
    (hm : Fl.δ * (e + nd X).choose (nd X) < m) :
    ∃ u : Fin m → ℂ, u ≠ 0 ∧ ∀ j, (fun z : V (nd X) => ∑ q, u q * f q (cpt X (Fl.xs j) z))
      =O[𝓝 0] fun z => ‖z‖ ^ (e + 1) := by
  classical
  have hj := fun q => LeadJets.jets (T := e) (a0 := e + 1) (U := fun j => OmF X (Fl.xs j))
    (f := fun j z => f q (cpt X (Fl.xs j) z))
    (w := fun j z => Fl.w0 (cpt X (Fl.xs j) z)) (s := fun j z k => Fl.s k (cpt X (Fl.xs j) z))
    (t := fun j _ k => if k = j then 1 else 0) le_rfl
    (fun j => OntoB.isOpen_OmF X _)
    (fun j => zero_mem_OmF (Fl.xs_mem j))
    (fun j => OntoB.hol_comp X _ (hf q))
    (fun j => OntoB.hol_comp X _ Fl.weightForm_vanishes.1.1.1.1)
    (fun j k => OntoB.hol_comp X _ (Fl.s_van k).1.1.1.1)
    (fun j k => differentiableOn_const _)
    (fun j => by simpa only [LeadJets.cpt_zero] using Fl.w0_ne j)
    (fun j k => by simpa only [LeadJets.cpt_zero] using s_xs Fl j k)
    Fl.coord
    (fun v => ⟨v, fun j => by simp⟩)
  choose cc hcc using hj
  let v : Fin m → (Fin Fl.δ × multiLt (nd X) (e + 1) → ℂ) := fun q p => cc q p.2.1 p.1
  have hdep : ¬ LinearIndependent ℂ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, ManyForms.card_multiLt_succ] at this
    omega
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hu' : ∀ α ∈ multiLt (nd X) (e + 1), ∀ k, ∑ q, u q * cc q α k = 0 := fun α hα k => by
    simpa [v] using congrFun hu (k, ⟨α, hα⟩)
  refine ⟨u, fun h => hi (by simp [h]), fun j => ?_⟩
  have hz : ∀ (s : Fin (nd X) → ℂ) (w : ℂ) (t : Fin Fl.δ → ℂ),
      ∑ q, u q * LeadJets.leadVal s w t e (e + 1) (cc q) = 0 := fun s w t => by
    unfold LeadJets.leadVal
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul, hu' α hα k, zero_mul]
  have hsum := IsBigO.sum (s := Finset.univ) fun q _ => (hcc q j).const_mul_left (u q)
  refine hsum.congr_left fun z => ?_
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
end GlobalTheory.UpperModel
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
namespace GlobalTheory.UpperModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem exists_s_ne {X : Data E r} {Xa : ArchInM X} (Fl : FlatM X Xa) :
    ∃ k, ∃ x ∈ X.dom, Fl.s k x ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨x, hx, -⟩ := Xa.et_ne
  obtain ⟨j, -⟩ := (Fl.S_eq x hx).1 fun k => h k x hx
  apply Fl.coord j
  have hev : (fun z : V (nd X) => (WithLp.toLp 2 fun k =>
      Fl.s k (cpt X (Fl.xs j) z) / Fl.w0 (cpt X (Fl.xs j) z) : V (nd X))) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(OntoB.isOpen_OmF X (Fl.xs j)).mem_nhds (zero_mem_OmF (Fl.xs_mem j))] with z hz
    ext k
    simp [h k _ hz]
  rw [hev.fderiv_eq, fderiv_const_apply]
  have hn := Xa.n_ge
  haveI : Nonempty (Fin (nd X)) := ⟨⟨0, by omega⟩⟩
  have := LinearMap.det_zero' (EuclideanSpace.basisFun (Fin (nd X)) ℂ).toBasis
  simpa [ContinuousLinearMap.det] using this
end GlobalTheory.UpperModel
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
namespace GlobalTheory.UpperModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem upper : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (m : ℕ) (f : Fin m → Frame X.Ψ r → ℂ), (∀ q, X.IsBddSec (Xa.Fp + Xa.T • Xa.L) (f q)) → (∀ u : Fin m → ℂ, (∀ x ∈ X.dom, ∑ q, u q * f q x = 0) → u = 0) → m ≤ Fl.δ * (Xa.T + 2 * nd X + 6).choose (nd X) := by
  intro E _ _ _ r X Xa Fl m f hf hind
  by_contra hm
  obtain ⟨u, hu, hO⟩ := exists_comb Fl (Xa.T + nd X + 6) m f (fun q => (hf q).1.1) (by
    rw [show Xa.T + nd X + 6 + nd X = Xa.T + 2 * nd X + 6 by ring]; omega)
  have hg := isBddSec_sum X hf u
  have hg0 : ∃ x ∈ X.dom, ∑ q, u q * f q x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (hind u h)
  obtain ⟨k, hk⟩ := exists_s_ne Fl
  have d1 := hg.1.1
  have d2 := Xa.secondTheta_vanishes.1.1.1.1
  have d3 := Xa.firstTheta_vanishes.1.1.1.1
  have d4 := Xa.et_sec.1
  have d5 := (Fl.s_van k).1.1.1.1
  obtain ⟨x, hx, hne⟩ := exists_mul_ne (((d1.mul d2).mul d3).mul d4) d5
    (exists_mul_ne ((d1.mul d2).mul d3) d4 (exists_mul_ne (d1.mul d2) d3
      (exists_mul_ne d1 d2 hg0 Xa.secondTheta_ne_zero) Xa.firstTheta_ne_zero) Xa.et_ne) hk
  simp only [Pi.mul_apply, ne_eq, mul_eq_zero, not_or] at hne
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hne
  obtain ⟨x0, hx0, hs0, hpos, hmax⟩ := GlobalTheory.T.normQuotientThetaFlat_attains_sup_off_common_zeros E r X Xa Fl _ hg hO ⟨x, hx, by
    have p1 := pnorm_pos X (Xa.Fp + Xa.T • Xa.L) (P := fun x => ∑ q, u q * f q x) hx h1
    have p2 := pnorm_pos X ((nd X + 4) • Xa.L - Xa.Fp) hx h2
    have p3 := pnorm_pos X (2 • Xa.L - Xa.de) hx h3
    have p4 := pnorm_pos X ((Xa.i * (Xa.g0 / 2)) • Xa.de) hx h4
    have p5 : 0 < ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ _, pow_pos (pnorm_pos X _ hx h5) 2⟩
    positivity⟩
  exact GlobalTheory.T.quotient_no_positive_max_off_common_zeros E r X Xa Fl _ hg.1 x0 hx0 hs0 hpos hmax
end GlobalTheory.UpperModel
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.UpperRecord
theorem finrank_le_of_parts {Y ι : Type} {Z : ι → Type} (V : Submodule ℂ (Y → ℂ)) (e : Y ≃ Σ k, Z k)
    (d : ι → ℕ) (C δ : ℕ) (en : Fin δ ≃ Σ k, Fin (d k))
    (hb : ∀ (k : ι) (m : ℕ) (g : Fin m → V),
      LinearIndependent ℂ (fun q (z : Z k) => (g q).1 (e.symm ⟨k, z⟩)) → m ≤ d k * C) :
    Module.finrank ℂ V ≤ δ * C := by
  classical
  let ρ : ∀ k, V →ₗ[ℂ] (Z k → ℂ) := fun k =>
    (LinearMap.funLeft ℂ ℂ fun z : Z k => e.symm ⟨k, z⟩).comp V.subtype
  have hr : ∀ k, Module.rank ℂ (LinearMap.range (ρ k)) ≤ (d k * C : ℕ) := fun k => by
    refine rank_le fun s hs => ?_
    have hs' := (hs.comp s.equivFin.symm s.equivFin.symm.injective).map' (LinearMap.range (ρ k)).subtype
      (Submodule.ker_subtype _)
    choose g hg using fun q : Fin s.card => (s.equivFin.symm q).1.2
    refine hb k s.card g ?_
    have heq : (fun q (z : Z k) => (g q).1 (e.symm ⟨k, z⟩)) = _ := funext hg
    rw [heq]
    exact hs'
  have hfin : ∀ k, Module.Finite ℂ (LinearMap.range (ρ k)) := fun k =>
    Module.rank_lt_aleph0_iff.1 ((hr k).trans_lt (Cardinal.natCast_lt_aleph0))
  have hfr : ∀ k, Module.finrank ℂ (LinearMap.range (ρ k)) ≤ d k * C := fun k =>
    Module.finrank_le_of_rank_le (hr k)
  let s : Finset ι := Finset.univ.image fun q => (en q).1
  have hs : ∀ k, k ∉ s → d k = 0 := fun k hk => by
    by_contra h0
    exact hk (Finset.mem_image.2 ⟨en.symm ⟨k, ⟨0, Nat.pos_of_ne_zero h0⟩⟩, Finset.mem_univ _, by simp⟩)
  let Φ : V →ₗ[ℂ] (∀ k : s, LinearMap.range (ρ k)) := LinearMap.pi fun k => (ρ k).rangeRestrict
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hk : ∀ k, ρ k g = 0 := fun k => by
      by_cases hk : k ∈ s
      · exact congrArg Subtype.val (congrFun hg ⟨k, hk⟩)
      · have h0 : Module.finrank ℂ (LinearMap.range (ρ k)) = 0 := by
          have := hfr k
          rw [hs k hk] at this
          omega
        have := Submodule.finrank_eq_zero.1 h0
        exact (Submodule.eq_bot_iff _).1 this _ ⟨g, rfl⟩
    ext y
    have := congrFun (hk (e y).1) (e y).2
    simpa [ρ, LinearMap.funLeft_apply] using this
  have hsum : ∑ k : s, d k ≤ δ := by
    have hinj : Function.Injective fun p : Σ k : s, Fin (d k) => en.symm ⟨p.1.1, p.2⟩ := by
      rintro ⟨⟨k, hk⟩, a⟩ ⟨⟨k', hk'⟩, a'⟩ hp
      have := en.symm.injective hp
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 this
      obtain rfl := eq_of_heq h2
      rfl
    simpa using Fintype.card_le_of_injective _ hinj
  calc Module.finrank ℂ V ≤ Module.finrank ℂ (∀ k : s, LinearMap.range (ρ k)) :=
        LinearMap.finrank_le_finrank_of_injective hΦ
    _ = ∑ k : s, Module.finrank ℂ (LinearMap.range (ρ k)) := Module.finrank_pi_fintype ℂ
    _ ≤ ∑ k : s, d k * C := Finset.sum_le_sum fun k _ => hfr k
    _ = (∑ k : s, d k) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ δ * C := Nat.mul_le_mul_right _ hsum
end GlobalTheory.UpperRecord
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
namespace GlobalTheory.UpperRecord
theorem upper : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → Module.finrank ℂ (R.sp (addL wF wL Tn) Set.univ) ≤ δ * (Tn + 2 * WeightFamilies.dimY D j + 6).choose (WeightFamilies.dimY D j) := by
  intro D T h j hj n R e hR N wL wF w Tn c1 A t Fl δ xs en _
  refine finrank_le_of_parts _ e (fun k => (Fl.Fl k).δ) _ δ en fun k m g hg => ?_
  choose f hf hgf using fun q => (GlobalTheory.T.mem_span_cuspReadings_iff_components D T h j hj n R e hR (addL wF wL Tn)).1 (g q).1 (g q).2
  have hw := (GlobalTheory.T.componentModelWeight_dimension_dictionary D T h j hj k).2.2.1 wF wL Tn
  have := GlobalTheory.UpperModel.upper _ _ _ (A.Xa k) (Fl.Fl k) m (fun q => f q k) (fun q => by
    rw [A.hF, A.hL, A.hT, ← hw]
    exact (hf q k).1.1) (fun u hu => by
    funext q
    refine Fintype.linearIndependent_iff.1 hg u ?_ q
    funext z
    have := hu z.1 z.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hgf q, e.apply_symm_apply])
  rwa [A.hT, A.dim] at this
end GlobalTheory.UpperRecord
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (n : SecNorm (recB h.toLawsCore)) (R : Rdg (recPlusN h j hj n)) (e : R.Y ≃ DomPt T j), IsRdgU h j hj n R e → ∀ (N : ℕ) (wL wF : WeightFamilies.Wt D j) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (Tn : ℕ) (c1 : ℝ) (A : ArchAt h j w wF Tn c1) (t : Idx D j N → ℂ) (Fl : FlatAt h j A t) (δ : ℕ) (xs : Fin δ → R.Y) (en : Fin δ ≃ Σ k : (T.U j T.σ₀).Comp, Fin (Fl.Fl k).δ), (∀ q, e (xs q) = ⟨(en q).1, ⟨(Fl.Fl (en q).1).xs (en q).2, (Fl.Fl (en q).1).xs_mem _⟩⟩) → Module.finrank ℂ (R.sp (addL wF wL Tn) Set.univ) ≤ δ * (Tn + 2 * WeightFamilies.dimY D j + 6).choose (WeightFamilies.dimY D j) := by
  first | exact @GlobalTheory.UpperRecord.upper | exact GlobalTheory.UpperRecord.upper | (intros; apply GlobalTheory.UpperRecord.upper <;> assumption)
