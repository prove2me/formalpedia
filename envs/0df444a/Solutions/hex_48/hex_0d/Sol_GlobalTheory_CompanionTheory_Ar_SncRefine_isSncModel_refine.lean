-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncRefine.isSncModel_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:31.087734+00:00
-- url     : https://prove2.me/submissions/4cf55d59-6922-4b34-b7ea-51a73ca8d2b1

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b2.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_smooth_coords_of_denominators
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_aeval_mem_subring
import Theorems.hex_2a.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_exists_denominator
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
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_13.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_aeval_mem_subring
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncRefine
namespace GlobalTheory.CompanionTheory.Ar.SncRefine
theorem _root_.solution : ∀ (X X' : Scheme.{0}) (Ω : Type) [Field Ω] [CharZero Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (g : X' ⟶ X) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (K' : Type) [Fintype K'] (J' : K' → Type) [∀ k, Fintype (J' k)] (y' : (Σ k, J' k) → Ω) (bk : K → K') (bx : ∀ k, J k ≃ J' (bk k)) (e : ℕ) (bd : Ideal (MRing J)), (∀ q : X, genPt ξ ⤳ q) → (∀ q : X', genPt ξ' ⤳ q) → CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → CoordTie ℤ ξ' (fun c' : (k : K') → J' k => ∏ k, y' ⟨k, c' k⟩) → ξ' ≫ g = ξ → (∀ k a, y' ⟨bk k, bx k a⟩ = y ⟨k, a⟩) → (∀ q' : Cpt ξ', (∀ r : ℕ, r.Prime → ¬ InFibre ξ' r q') → ∀ h : genPt ξ ⤳ g q'.1, regAt ξ' q' = regAt ξ ⟨g q'.1, h⟩) → (∀ q₁ q₂ : Cpt ξ', (∀ r : ℕ, r.Prime → ¬ InFibre ξ' r q₁) → g q₁.1 = g q₂.1 → q₁ = q₂) → Cmp.IsSncModel y e bd → Cmp.IsSncModel y' e (bd.map (MvPolynomial.rename fun p : (Σ k, J k) => (⟨bk p.1, bx p.1 p.2⟩ : Σ k, J' k))) := by
  intro X X' Ω _ _ ξ ξ' g K _ J _ y K' _ J' _ y' bk bx e bd hq₀ _ tie tie' _ hy hreg _ hsnc c' hc'
  let c : (k : K) → J k := fun k => (bx k).symm (c' (bk k))
  have hcc : ∀ k, bx k (c k) = c' (bk k) := fun k => (bx k).apply_symm_apply _
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => by
    rw [← hy, hcc]
    exact hc' _
  have hrat : ∀ p : Σ k, J k, bratio y c p = bratio y' c' ⟨bk p.1, bx p.1 p.2⟩ := fun p => by
    simp only [bratio]
    rw [hy p.1 p.2, ← hcc p.1, hy]
  have hrr : Set.range (bratio y c) ⊆ Set.range (bratio y' c') := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, (hrat p).symm⟩
  obtain ⟨m, f, a, hf, ha, hsum, H⟩ := hsnc c hc
  refine ⟨m, f, a, fun l => Algebra.adjoin_mono hrr (hf l), fun l => Algebra.adjoin_mono hrr (ha l), hsum,
    fun l hfl S' hS' => ?_⟩
  obtain ⟨hsm, z, n, hn, hli, hspan, hbd⟩ := H l hfl _ rfl
  have hle : Algebra.adjoin ℚ (insert (f l)⁻¹ (Set.range (bratio y c))) ≤ S' := by
    rw [hS']
    exact Algebra.adjoin_mono (Set.insert_subset_insert hrr)
  have hfg : S'.FG := by
    rw [hS']
    have hfin : (insert (f l)⁻¹ (Set.range (bratio y' c'))).Finite := (Set.finite_range _).insert _
    exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  obtain ⟨hsm', hli', hspan'⟩ := smooth_coords_of_denominators hle hfg hsm
    (fun q hq t => exists_denominator g bk bx hq₀ tie tie' hy hreg c' hc' c hcc (hf l) hfl rfl hS' hle q hq t)
    z hli hspan
  refine ⟨hsm', ⟨fun i => Subalgebra.inclusion hle (z i), n, hn, hli', hspan', fun q hq => ?_⟩⟩
  haveI := hq
  have key := hbd (q.comap (Subalgebra.inclusion hle : _ →+* S')) inferInstance
  have hv : ∀ w : MRing J, MvPolynomial.aeval (bratio y' c')
      (MvPolynomial.rename (fun p : (Σ k, J k) => (⟨bk p.1, bx p.1 p.2⟩ : Σ k, J' k)) w) =
      MvPolynomial.aeval (bratio y c) w := fun w => by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext p
    exact (hrat p).symm
  constructor
  · intro h
    obtain ⟨i, hi, hz⟩ := key.1 fun w hw s hs =>
      h _ (Ideal.mem_map_of_mem _ hw) (Subalgebra.inclusion hle s) (hs.trans (hv w).symm)
    exact ⟨i, hi, hz⟩
  · rintro ⟨i, hi, hz⟩
    have h0 := key.2 ⟨i, hi, hz⟩
    have hall : ∀ w ∈ bd.map (MvPolynomial.rename fun p : (Σ k, J k) => (⟨bk p.1, bx p.1 p.2⟩ : Σ k, J' k)),
        ∃ s : S', s ∈ q ∧ (s : Ω) = MvPolynomial.aeval (bratio y' c') w := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => ∃ s : S', s ∈ q ∧
        (s : Ω) = MvPolynomial.aeval (bratio y' c') w) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨w, hw, rfl⟩
        have hwS : MvPolynomial.aeval (bratio y c) w ∈
            Algebra.adjoin ℚ (insert (f l)⁻¹ (Set.range (bratio y c))) :=
          aeval_mem_subring (Algebra.adjoin ℚ (insert (f l)⁻¹ (Set.range (bratio y c)))).toSubring _
            (fun p => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨p, rfl⟩)) w
        exact ⟨Subalgebra.inclusion hle ⟨_, hwS⟩, h0 w hw ⟨_, hwS⟩ rfl, (hv w).symm⟩
      · exact ⟨0, q.zero_mem, by simp⟩
      · rintro u v _ _ ⟨s₁, h₁, e₁⟩ ⟨s₂, h₂, e₂⟩
        exact ⟨s₁ + s₂, q.add_mem h₁ h₂, by simp [e₁, e₂]⟩
      · rintro u v _ ⟨s₁, h₁, e₁⟩
        have hu : MvPolynomial.aeval (bratio y' c') u ∈ S' := by
          refine aeval_mem_subring S'.toSubring _ (fun p => ?_) u
          rw [hS']
          exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨p, rfl⟩)
        exact ⟨⟨_, hu⟩ * s₁, q.mul_mem_left _ h₁, by simp [e₁]⟩
    intro w hw s hs
    obtain ⟨s', h₁, h₂⟩ := hall w hw
    have : s = s' := Subtype.ext (hs.trans h₂.symm)
    rwa [this]
end GlobalTheory.CompanionTheory.Ar.SncRefine
