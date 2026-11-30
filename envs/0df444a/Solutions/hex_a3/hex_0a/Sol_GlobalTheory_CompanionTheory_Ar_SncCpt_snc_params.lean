-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncCpt.snc_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:48.244519+00:00
-- url     : https://prove2.me/submissions/02cfc21c-223b-4c88-8faa-e1cbaff75721

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_5a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionRegularLocalRingStatement
import Definitions.hex_4b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCoverAndCone
import Definitions.hex_8e.hex_6f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_AnChart
import Definitions.hex_d0.hex_2b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LocTransfer
import Definitions.hex_d1.hex_1f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLocA
import Definitions.hex_4d.hex_41.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineMultihomogClassify
import Definitions.hex_04.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterAlgRes
import Definitions.hex_db.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterMinor
import Definitions.hex_56.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RationalRelationInChartIdealStatement
import Definitions.hex_d5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartIdealLocalizationMapStatement
import Definitions.hex_6b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseElementFormStatement
import Definitions.hex_65.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerDifferentialsSpanLocalStatement
import Definitions.hex_a1.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularLocalChartCoordsStatement
import Definitions.hex_37.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTorusTranslatesCoverStatement
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBis
import Definitions.hex_69.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusStableSncCharts
import Theorems.hex_a2.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_SncCpt_exists_ev
import Theorems.hex_ca.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_SncCpt_isUnit_loc
import Theorems.hex_66.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_SncCpt_span_eq_of_unit
import Theorems.hex_b6.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_SncCpt_exists_perm
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_c2.hex_79.Thm_GlobalTheory_T_adjoin_inverse_element_form
import Theorems.hex_e5.hex_e5.Thm_GlobalTheory_T_chart_ideal_localization_map
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_T_kaehler_differentials_span_local
import Theorems.hex_78.hex_26.Thm_GlobalTheory_T_rational_relation_in_chart_ideal
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_cf.hex_f8.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_ptIdeal_eq_span
import Theorems.hex_7a.hex_1e.Thm_ReciprocityTheory_AnForm_R_conePts_of_chartIdeal
import Theorems.hex_8b.hex_3d.Thm_ReciprocityTheory_AnForm_R_maximalIdeal_locRing
import Theorems.hex_c1.hex_df.Thm_ReciprocityTheory_AnForm_R_mem_conePts_iff_chartIdeal
import Theorems.hex_99.hex_b5.Thm_ReciprocityTheory_AnForm_R_mem_map_renR_iff
import Theorems.hex_e5.hex_f3.Thm_ReciprocityTheory_AnForm_R_ptIdeal_eq_span
import Theorems.hex_9b.hex_d0.Thm_ReciprocityTheory_AnForm_R_renPt_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_90.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_iff_conePts_pC
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncCpt
open ReciprocityTheory.AnForm.R (locRing locPt ptIdeal renPt renC renR zeroSet)
namespace GlobalTheory.CompanionTheory.Ar.SncCpt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, J k) → Ω) (n : ℕ) (bd : Ideal (MRing J)),
    ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (pC (mCoordIdeal y)) → Cmp.IsSncModel y n bd →
    ∀ (c : (k : K) → J k) (w : (Σ k, J k) → ℂ), w ∈ mcPts (mCoordIdeal y) → (∀ k, w ⟨k, c k⟩ ≠ 0) →
    [IsLocalRing (locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c) (renPt (ReciprocityTheory.AnForm.R.affCoord c w)))] →
    [IsNoetherianRing (locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c) (renPt (ReciprocityTheory.AnForm.R.affCoord c w)))] →
    ∃ (a : ℕ) (r : Fin n → MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ)
      (h : MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ), a ≤ n ∧
      Ideal.span (Set.range fun i => algebraMap _ (locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c)
        (renPt (ReciprocityTheory.AnForm.R.affCoord c w))) (r i)) =
        Ideal.map (algebraMap _ (locRing (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c) (renPt (ReciprocityTheory.AnForm.R.affCoord c w))))
          (ptIdeal (renPt (ReciprocityTheory.AnForm.R.affCoord c w))) ∧
      (∀ i, eval (renPt (ReciprocityTheory.AnForm.R.affCoord c w)) (r i) = 0) ∧
      eval (renPt (ReciprocityTheory.AnForm.R.affCoord c w)) h ≠ 0 ∧
      ∀ v ∈ zeroSet (Cmp.SncRes.ideal (pC (mCoordIdeal y)) c), eval v h ≠ 0 →
        ((fun q => v (Fintype.equivFin (Σ k, J k) q)) ∈ mcPts (mCoordIdeal y) ∩ mcPts bd ↔
          ∃ i : Fin n, (i : ℕ) < a ∧ eval v (r i) = 0) := by
  intro K _ J _ Ω _ _ y n bd hPh hS c w hw hwc _ _
  classical
  obtain ⟨u, hu⟩ : ∃ u : (Σ k, J k) → Ω, u = fun p => y p / y ⟨p.1, c p.1⟩ := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Cmp.SncRes.ideal (pC (mCoordIdeal y)) c := ⟨_, rfl⟩
  obtain ⟨pt, hpt⟩ : ∃ pt, pt = renPt (ReciprocityTheory.AnForm.R.affCoord c w) := ⟨_, rfl⟩
  obtain ⟨CI, hCI⟩ : ∃ CI, CI = ReciprocityTheory.AnForm.R.chartIdeal (pC (mCoordIdeal y)) c := ⟨_, rfl⟩
  rw [← hI, ← hpt]
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
    intro k h0
    have hmem : (X ⟨k, c k⟩ : MRing J) ∈ mCoordIdeal y := by
      apply RingHom.mem_ker.2
      simp [mConeMap, h0]
    have := hw.2 _ hmem
    simp only [map_X, eval_X] at this
    exact hwc k this
  have hz0 : ∀ g ∈ CI, eval (ReciprocityTheory.AnForm.R.affCoord c w) g = 0 := by
    rw [hCI]
    exact (ReciprocityTheory.AnForm.R.mem_conePts_iff_chartIdeal hPh c w hwc).1 ((mem_mcPts_iff_conePts_pC _ _).1 hw)
  have hrenI : ∀ g ∈ CI, renC (Σ k, J k) g ∈ I := by
    intro g hg
    rw [hI, Cmp.SncRes.ideal]
    rw [hCI] at hg
    have := (ReciprocityTheory.AnForm.R.mem_map_renR_iff (ReciprocityTheory.AnForm.R.chartIdeal (pC (mCoordIdeal y)) c)
      (renR (Σ k, J k) g)).2 (by simpa using hg)
    exact this
  have hI0 : ∀ g ∈ I, eval pt g = 0 := by
    rw [hpt, hI]
    exact ReciprocityTheory.AnForm.R.renPt_zero _ _ (by rw [← hCI]; exact hz0)
  have hker : ∀ G : MvPolynomial (Σ k, J k) ℚ, aeval u G = (0 : Ω) → map (algebraMap ℚ ℂ) G ∈ CI := by
    rw [hu, hCI]
    exact GlobalTheory.T.rational_relation_in_chart_ideal K J Ω y c hc
  obtain ⟨m, f, aa, hf, ha, hsum, hl⟩ := hS c hc
  rw [← hu] at hf ha
  have hpoly : ∀ s ∈ Algebra.adjoin ℚ (Set.range u), ∃ G : MvPolynomial (Σ k, J k) ℚ, aeval u G = s := by
    intro s hs
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    exact hs
  choose F hF using fun l => hpoly (f l) (hf l)
  choose A hAa using fun l => hpoly (aa l) (ha l)
  obtain ⟨l, hl0⟩ : ∃ l, eval (ReciprocityTheory.AnForm.R.affCoord c w) (map (algebraMap ℚ ℂ) (F l)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 : aeval u (∑ l, A l * F l - 1) = (0 : Ω) := by
      simp only [map_sub, map_sum, map_mul, hF, hAa, hsum, map_one, sub_self]
    have h2 := hz0 _ (hker _ h1)
    simp [map_sub, map_sum, map_mul, hcon] at h2
  have hf0 : f l ≠ 0 := by
    intro h0
    exact hl0 (hz0 _ (hker (F l) (by rw [hF]; exact h0)))
  obtain ⟨S, hSdef⟩ : ∃ S : Subalgebra ℚ Ω, S = Algebra.adjoin ℚ (insert (f l)⁻¹ (Set.range u)) := ⟨_, rfl⟩
  obtain ⟨-, z, nn, hnn, -, hsp, hiff⟩ := hl l hf0 S (by rw [hSdef, hu])
  rw [← hu] at hiff

  have hmemS : ∀ G : MvPolynomial (Σ k, J k) ℚ, aeval u G ∈ S := by
    intro G
    rw [hSdef]
    have h1 : aeval u G ∈ Algebra.adjoin ℚ (Set.range u) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨G, rfl⟩
    exact Algebra.adjoin_mono (Set.subset_insert _ _) h1
  have hS' : S = Algebra.adjoin ℚ (insert (aeval (fun p : Σ k, J k => y p / y ⟨p.1, c p.1⟩) (F l) : Ω)⁻¹
      (Set.range fun p : Σ k, J k => y p / y ⟨p.1, c p.1⟩)) := by
    rw [← hu, hF, hSdef]
  have hnum := GlobalTheory.T.adjoin_inverse_element_form (Σ k, J k) Ω u (f l) S hSdef (F l) (hF l) hf0
  choose Z kk hZ using fun i => hnum (z i)
  let fS : S := ⟨f l, by rw [← hF l]; exact hmemS _⟩
  have hhom : ∀ (R : Type) [CommRing R] (θ : MvPolynomial (Σ k, J k) ℂ →+* R), (∀ g ∈ CI, θ g = 0) →
      IsUnit (θ (map (algebraMap ℚ ℂ) (F l))) → ∃ ψ : S →+* R, ∀ (G : MvPolynomial (Σ k, J k) ℚ) (s : S),
        (s : Ω) = aeval u G → ψ s = θ (map (algebraMap ℚ ℂ) G) := by
    intro R _ θ h1 h2
    have := GlobalTheory.T.chart_ideal_localization_map K J Ω y c hc R θ (by rw [← hCI]; exact h1) (F l) h2 S hS'
    rwa [← hu] at this
  have hval : ∀ (R : Type) [CommRing R] (θ : MvPolynomial (Σ k, J k) ℂ →+* R) (ψ : S →+* R),
      (∀ (G : MvPolynomial (Σ k, J k) ℚ) (s : S), (s : Ω) = aeval u G → ψ s = θ (map (algebraMap ℚ ℂ) G)) →
      ∀ i, ψ (z i) * θ (map (algebraMap ℚ ℂ) (F l)) ^ kk i = θ (map (algebraMap ℚ ℂ) (Z i)) := by
    intro R _ θ ψ h i
    have h1 : ψ fS = θ (map (algebraMap ℚ ℂ) (F l)) := h _ _ (hF l).symm
    rw [← h1, ← map_pow, ← map_mul]
    exact h _ _ (by simpa [fS] using hZ i)
  haveI : IsLocalRing (locRing I pt) := by subst hI hpt; assumption
  haveI : IsNoetherianRing (locRing I pt) := by subst hI hpt; assumption
  have hev : ∀ g, eval pt (renR (Σ k, J k) g) = eval (ReciprocityTheory.AnForm.R.affCoord c w) g := by
    intro g
    rw [hpt]
    exact ReciprocityTheory.AnForm.R.eval_renC _ g
  let θB : MvPolynomial (Σ k, J k) ℂ →+* locRing I pt :=
    (algebraMap _ (locRing I pt)).comp (renR (Σ k, J k)).toRingHom
  have hθB : ∀ g, θB g = algebraMap _ (locRing I pt) (renR (Σ k, J k) g) := fun _ => rfl
  have hkillB : ∀ g ∈ I, algebraMap _ (locRing I pt) g = 0 := by
    intro g hg
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hg)
  obtain ⟨ψ, hψ⟩ := hhom _ θB (fun g hg => hkillB _ (hrenI g hg)) (by
    rw [hθB]
    exact isUnit_loc _ _ _ (by rw [hev]; exact hl0))
  obtain ⟨π, hπ⟩ := exists_ev I pt hI0
  let φ0 : S →+* ℂ := π.comp ψ
  have hφ0 : ∀ (G : MvPolynomial (Σ k, J k) ℚ) (s : S), (s : Ω) = aeval u G →
      φ0 s = eval (ReciprocityTheory.AnForm.R.affCoord c w) (map (algebraMap ℚ ℂ) G) := by
    intro G s hs
    show π (ψ s) = _
    rw [hψ G s hs, hθB, hπ, hev]
  have hιC : ∀ a : ℂ, algebraMap ℂ (locRing I pt) a = algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ) (locRing I pt) (C a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ) (locRing I pt) a]
    rfl
  have hι : ∀ a : ℂ, π (algebraMap ℂ (locRing I pt) a) = a := by
    intro a
    rw [hιC, hπ, eval_C]
  have hmax : ∀ s, ψ s - algebraMap ℂ (locRing I pt) (φ0 s) ∈ IsLocalRing.maximalIdeal (locRing I pt) := by
    intro s
    by_contra hn
    have hu' : IsUnit (ψ s - algebraMap ℂ (locRing I pt) (φ0 s)) := by
      simpa using hn
    have := hu'.map π
    rw [map_sub, hι] at this
    simp [φ0] at this
  have hKp : I ≤ ptIdeal pt := fun g hg => RingHom.mem_ker.2 (hI0 g hg)
  have hm := ReciprocityTheory.AnForm.R.maximalIdeal_locRing hKp
  let sp : (Σ k, J k) → S := fun p => ⟨u p, by simpa using hmemS (X p)⟩
  have hsp1 : ∀ p, ψ (sp p) = algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ) (locRing I pt) (X (Fintype.equivFin (Σ k, J k) p)) := by
    intro p
    rw [hψ (X p) (sp p) (by simp [sp]), hθB]
    simp
  have hsp2 : ∀ p, φ0 (sp p) = pt (Fintype.equivFin (Σ k, J k) p) := by
    intro p
    rw [hφ0 (X p) (sp p) (by simp [sp]), hpt]
    simp
  have hT : IsLocalRing.maximalIdeal (locRing I pt) =
      Ideal.span ((fun s => ψ s - algebraMap ℂ (locRing I pt) (φ0 s)) '' Set.range sp) := by
    refine hm.trans ((congrArg (fun L => Ideal.map (algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ) (locRing I pt)) L) (ReciprocityTheory.AnForm.R.ptIdeal_eq_span pt)).trans ?_)
    simp only [Ideal.map_span]
    apply congrArg
    ext b
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(Fintype.equivFin (Σ k, J k)).symm i, ?_⟩
      rw [hsp1, hsp2, hιC]
      simp
    · rintro ⟨p, rfl⟩
      refine ⟨Fintype.equivFin (Σ k, J k) p, ?_⟩
      rw [hsp1, hsp2, hιC]
      simp
  have hgen := GlobalTheory.T.kaehler_differentials_span_local S (locRing I pt) ψ φ0 hmax (Set.range sp) hT n z hsp

  let Fr := renR (Σ k, J k) (map (algebraMap ℚ ℂ) (F l))
  let Zr : Fin n → MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ :=
    fun i => renR (Σ k, J k) (map (algebraMap ℚ ℂ) (Z i))
  let r0 : Fin n → MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ :=
    fun i => Zr i - C (φ0 (z i)) * Fr ^ kk i
  have hvB := hval _ θB ψ hψ
  have hFu : IsUnit (algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ) (locRing I pt) Fr) :=
    isUnit_loc _ _ _ (by show eval pt (renR (Σ k, J k) _) ≠ 0; rw [hev]; exact hl0)
  have hr0B : ∀ i, algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ) (locRing I pt) (r0 i) =
      (ψ (z i) - algebraMap ℂ (locRing I pt) (φ0 (z i))) *
        (algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ) (locRing I pt) Fr) ^ kk i := by
    intro i
    have h1 := hvB i
    rw [hθB, hθB] at h1
    simp only [r0, map_sub, map_mul, map_pow]
    rw [hιC, sub_mul, h1]
  have hspan0 : Ideal.span (Set.range fun i => algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ)
      (locRing I pt) (r0 i)) = IsLocalRing.maximalIdeal (locRing I pt) := by
    rw [hgen]
    exact span_eq_of_unit _ _ (fun i => (algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ)
      (locRing I pt) Fr) ^ kk i) (fun i => hFu.pow _) hr0B
  have hvpt : ∀ i, φ0 (z i) * eval pt Fr ^ kk i = eval pt (Zr i) := by
    intro i
    have h1 := hval ℂ (eval (ReciprocityTheory.AnForm.R.affCoord c w)) φ0 hφ0 i
    simpa only [Fr, Zr, hev] using h1
  have hptF : eval pt Fr ≠ 0 := by
    show eval pt (renR (Σ k, J k) _) ≠ 0
    rw [hev]
    exact hl0
  let Gd : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < nn ∧ φ0 (z i) = 0
  let Bad : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < nn ∧ φ0 (z i) ≠ 0
  obtain ⟨τ, hτ⟩ := exists_perm n Gd.card Gd rfl
  refine ⟨Gd.card, fun i => r0 (τ i), Fr * ∏ i ∈ Bad, Zr i, by simpa using Gd.card_le_univ, ?_, ?_, ?_, ?_⟩
  · rw [← hm, ← hspan0]
    apply congrArg
    exact τ.surjective.range_comp (fun i => algebraMap (MvPolynomial (Fin (Fintype.card (Σ k, J k))) ℂ)
      (locRing I pt) (r0 i))
  · intro i
    simp only [r0, map_sub, map_mul, map_pow, eval_C]
    rw [hvpt, sub_self]
  · rw [map_mul, map_prod]
    refine mul_ne_zero hptF (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    rw [← hvpt]
    have hi' : (i : ℕ) < nn ∧ φ0 (z i) ≠ 0 := by simpa [Bad] using hi
    exact mul_ne_zero hi'.2 (pow_ne_zero _ hptF)
  · intro v hv hvh
    rw [map_mul, map_prod] at hvh
    have hvF : eval v Fr ≠ 0 := left_ne_zero_of_mul hvh
    have hvZ : ∀ i ∈ Bad, eval v (Zr i) ≠ 0 := fun i hi =>
      Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hvh) i hi
    obtain ⟨v', hv'⟩ : ∃ v' : (Σ k, J k) → ℂ, v' = fun q => v (Fintype.equivFin (Σ k, J k) q) := ⟨_, rfl⟩
    rw [← hv']
    have hvv : renPt v' = v := by
      funext j
      simp [hv', renPt]
    have hev' : ∀ g, eval v (renR (Σ k, J k) g) = eval v' g := fun g => by
      have := ReciprocityTheory.AnForm.R.eval_renC v' g
      rw [hvv] at this
      exact this
    have hzc : ∀ g ∈ CI, eval v' g = 0 := fun g hg => by
      rw [← hev']
      exact hv _ (hrenI g hg)
    have hcone := ReciprocityTheory.AnForm.R.conePts_of_chartIdeal hPh c v' (by rw [← hCI]; exact hzc)
    have hvP : v' ∈ mcPts (mCoordIdeal y) := (mem_mcPts_iff_conePts_pC _ _).2 hcone.1
    obtain ⟨φ, hφ⟩ := hhom ℂ (eval v') hzc (isUnit_iff_ne_zero.2 (by rw [← hev']; exact hvF))
    have hvφ : ∀ i, φ (z i) * eval v Fr ^ kk i = eval v (Zr i) := by
      intro i
      have h1 := hval ℂ (eval v') φ hφ i
      simpa only [Fr, Zr, hev'] using h1
    have hq := hiff (RingHom.ker φ) (RingHom.ker_isPrime φ)
    have haev : ∀ g : MRing J, aeval u g = aeval u (map (algebraMap ℤ ℚ) g) := fun g =>
      (MvPolynomial.aeval_map_algebraMap ℚ u g).symm
    have hgbd : ∀ (g : MRing J) (s : S), (s : Ω) = aeval u g →
        φ s = eval v' (map (Int.castRingHom ℂ) g) := by
      intro g s hs
      rw [hφ (map (algebraMap ℤ ℚ) g) s (hs.trans (haev g)), map_map]
      congr 2
    have hL : (∀ g ∈ bd, ∀ s : S, (s : Ω) = aeval u g → s ∈ RingHom.ker φ) ↔ v' ∈ mcPts bd := by
      constructor
      · intro H
        refine ⟨hvP.1, fun g hg => ?_⟩
        have hs : aeval u g ∈ S := by
          rw [haev]
          exact hmemS _
        rw [← hgbd g ⟨_, hs⟩ rfl]
        exact H g hg _ rfl
      · rintro ⟨-, H⟩ g hg s hs
        exact RingHom.mem_ker.2 ((hgbd g s hs).trans (H g hg))
    constructor
    · rintro ⟨-, hb⟩
      obtain ⟨i, hi, hzi⟩ := hq.1 (hL.2 hb)
      have hφz : φ (z i) = 0 := hzi
      have hZ0 : eval v (Zr i) = 0 := by
        rw [← hvφ, hφz, zero_mul]
      have hg0 : φ0 (z i) = 0 := by
        by_contra hne
        exact hvZ i (by simp [Bad, hi, hne]) hZ0
      refine ⟨τ.symm i, (hτ _).2 (by simpa [Gd] using ⟨hi, hg0⟩), ?_⟩
      show eval v (r0 (τ (τ.symm i))) = 0
      rw [τ.apply_symm_apply]
      simp only [r0, map_sub, map_mul, map_pow, eval_C, hZ0, hg0, zero_mul, sub_zero]
    · rintro ⟨j, hj, hj0⟩
      have hG := (hτ j).1 hj
      obtain ⟨hi, hg0⟩ : ((τ j : Fin n) : ℕ) < nn ∧ φ0 (z (τ j)) = 0 := by simpa [Gd] using hG
      have h1 : eval v (Zr (τ j)) = 0 := by
        have h2 : eval v (r0 (τ j)) = 0 := hj0
        simpa only [r0, map_sub, map_mul, map_pow, eval_C, hg0, zero_mul, sub_zero] using h2
      have h2 : φ (z (τ j)) = 0 := by
        have h3 := hvφ (τ j)
        rw [h1] at h3
        exact (mul_eq_zero.1 h3).resolve_right (pow_ne_zero _ hvF)
      exact ⟨hvP, hL.1 (hq.2 ⟨τ j, hi, h2⟩)⟩
end GlobalTheory.CompanionTheory.Ar.SncCpt
