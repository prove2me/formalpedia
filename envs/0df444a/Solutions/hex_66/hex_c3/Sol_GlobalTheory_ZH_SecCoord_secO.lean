-- Prove2me | solution 1 for GlobalTheory.ZH.SecCoord.secO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:02.936821+00:00
-- url     : https://prove2.me/submissions/1bcd1817-0edf-4035-ab62-97c44c150c61

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_59.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEqStatement
import Definitions.hex_81.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleSectionsOfUnimodularTuplesStatement
import Definitions.hex_cd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAffineOpenOfLocalSectionCombinationLocusStatement
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelCoordinatesLocalBasis
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ZH_SecCoord_exists_lift
import Theorems.hex_47.hex_89.Thm_GlobalTheory_ZH_SecCoord_crd_chart
import Theorems.hex_10.hex_63.Thm_GlobalTheory_ZH_SecCoord_crd_secPull
import Theorems.hex_4d.hex_bd.Thm_GlobalTheory_ZH_SecCoord_isUnit_map_valR
import Theorems.hex_d3.hex_75.Thm_GlobalTheory_ZH_SecCoord_exists_unit_generic
import Theorems.hex_ca.hex_5e.Thm_GlobalTheory_ZH_SecCoord_exists_bundle
import Theorems.hex_62.hex_24.Thm_GlobalTheory_ZH_SecCoord_cover_affine
import Theorems.hex_82.hex_d9.Thm_GlobalTheory_ZH_SecCoord_exists_transport
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_1b.hex_de.Thm_GlobalTheory_IsAmpleLB_pull_of_isOpenImmersion
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_62.Thm_GlobalTheory_T_exists_invertible_matrix_change_of_span_eq
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_fc.hex_19.Thm_GlobalTheory_ZH_CrdCalc_crd_unique
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_ZH_CrdCalc_valR_spMap
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_isGenerated_of_finite
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SecCoord
open GlobalTheory.Points Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.SecCoord
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (Q : Clos ρ M U₀ EE) (ex : Q.Ext) (Z : ZHPre ρ M U₀), (∃ e : Z.G.left ≅ Q.G.toScheme, e.hom ≫ Q.G.ι ≫ Q.P.hom = Z.G.hom ∧ Z.u₀ = Q.u₀ ∧ HEq (Z.φ ≫ e.hom) ex.a) → BaseFacts S M U₀ EE → Z.Ab → (∀ l, ∀ z ∈ Q.W l, IsClosed ({z} : Set M.Z) → ∃ (K : Type) (_ : Field K) (x : Sp K ⟶ M.Z), Set.range x = {z} ∧ ∀ c : S.J → K, (∀ (g : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) (j), Set.range (g ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) ⊆ Q.G → g ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = x → ∑ i, c i * valF g _ ((Q.σ l i).f j) = 0) → c = 0) → Z.SecO EE := by
  rintro o Ω _ _ _ _ S ρ M U₀ EE Q ex Z ⟨e, he, hu₀, hφ⟩ - hAb hind W b hW hb
  have hs : Function.Surjective Q.P.hom := fun z =>
    ⟨(ex.e ≫ Q.G.ι) z, by rw [← Scheme.Hom.comp_apply, Category.assoc, ex.e_sec]; rfl⟩
  choose m m' hu hm using fun l => GlobalTheory.T.exists_invertible_matrix_change_of_span_eq o Ω M S.J W (Q.W l) b (Q.B l) (Q.c l)
    (fun z hz => (hb z hz.1).symm.trans (Q.basis l z hz.2)) (Q.c_inv l)
  obtain ⟨L, T, hle, hT⟩ := exists_bundle Q hs W b m (fun l => ⟨_, hu l⟩) hm
  obtain ⟨hcov, haff⟩ := cover_affine Q hW m (fun l => ⟨_, hu l⟩) hle hT
  let F : (Z.G.hom ⁻¹ᵁ W).toScheme ⟶ Q.P.left := (Z.G.hom ⁻¹ᵁ W).ι ≫ e.hom ≫ Q.G.ι
  have hF : F ≫ Q.P.hom = (Z.G.hom ⁻¹ᵁ W).ι ≫ Z.G.hom := by simp only [F, Category.assoc, he]
  obtain ⟨F', hF'⟩ : ∃ F' : (Z.G.hom ⁻¹ᵁ W).toScheme ⟶ (Q.P.hom ⁻¹ᵁ W).toScheme, F' ≫ (Q.P.hom ⁻¹ᵁ W).ι = F :=
    ⟨IsOpenImmersion.lift _ F (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (congrArg (fun q => q x ∈ W) hF).mpr x.2), IsOpenImmersion.lift_fac _ _ _⟩
  let T' : S.J → (L.pull (Q.P.hom ⁻¹ᵁ W).ι).Sec := fun i => GlobalTheory.secPull (T i) _
  have hT' : ⨆ i, nonzeroLocus (T' i) = ⊤ := by
    simp only [T', nonzeroLocus_secPull, ← Scheme.Hom.preimage_iSup]
    exact top_le_iff.1 fun x _ => hcov x.2
  have hL' := (isGenerated_of_finite T' hT').isLB
  have hcrd : ∀ (K : Type) [Field K] (x : Sp K ⟶ (Z.G.hom ⁻¹ᵁ W).toScheme) (v : S.J → K),
      Crd ((L.pull (Q.P.hom ⁻¹ᵁ W).ι).pull F') (fun i => GlobalTheory.secPull (T' i) F') x v ↔ Crd L T (x ≫ F) v :=
    fun K _ x v => (crd_secPull T' F' x v).trans ((crd_secPull T _ _ v).trans (by rw [Category.assoc, hF']))
  refine ⟨(L.pull (Q.P.hom ⁻¹ᵁ W).ι).pull F', fun i => GlobalTheory.secPull (T' i) F', LB.isLB_pull hL' _, ?_, ?_, ?_, ?_⟩
  · simp only [nonzeroLocus_secPull (T' _), ← Scheme.Hom.preimage_iSup, hT', Scheme.Hom.preimage_top]
  · intro K _ β g g' r jP jO h1 h2 h3 h4 h5
    obtain ⟨g₀, e1, e2⟩ := exists_transport Q ex hu₀ _ hφ g
    have hr : ⊤ ≤ r ⁻¹ᵁ (LPow ρ.P.A ρ.P.L S.N (baseOver (Sp S.R))).U (fun _ => jP) := fun z _ =>
      Set.mem_iInter.2 fun _ => h4 ⟨z, (congrArg (fun q => q z) h3).symm⟩
    have hv := Q.crd K g₀ _ ⟨r, h3.trans e1.symm, crd_chart ρ.s r _ hr⟩
    have e3 : g₀ ≫ Q.a₀ = g' ≫ F := by
      rw [e2]
      simp only [F, Category.assoc, reassoc_of% h2]
    have e4 : (g' ≫ F) ≫ Q.P.hom = spMap β ≫ M.pt := by
      rw [Category.assoc, hF, reassoc_of% h2, ← h1]
      exact congrArg (g ≫ ·) Z.cart.1.w
    have hW' : ⊤ ≤ ((g' ≫ F) ≫ Q.P.hom) ⁻¹ᵁ W := by
      rw [Category.assoc, hF]
      exact fun z _ => (g' z).2
    have hO := (hcrd K g' _).1 (crd_chart _ g' jO ((top_le_preimage_iff _ _).2 h5))
    rw [e3] at hv
    obtain ⟨l, hl⟩ := exists_le_preimage_of_iSup_eq_top ((g' ≫ F) ≫ Q.P.hom) Q.cover
    obtain ⟨y, hy⟩ := exists_lift (g' ≫ F) (Q.P.hom ⁻¹ᵁ Q.W l) hl
    have hne : ((W ⊓ Q.W l : M.Z.Opens) : Set M.Z).Nonempty :=
      ⟨_, hW' (x := IsLocalRing.closedPoint K) trivial, hl (x := IsLocalRing.closedPoint K) trivial⟩
    rw [← hy] at hv hO e4 hW'
    rw [Category.assoc] at e4 hW'
    obtain ⟨w, hw⟩ := CrdCalc.crd_exists (LB.isLB_pull Q.isLB _) (Q.σ l) y
    obtain ⟨u, hu⟩ := exists_unit_generic Q l hne (hm l hne) y β (fun U hU f => by
      rw [e4]
      exact (CrdCalc.valR_spMap β M.pt U (M.top_le_preimage_pt hU)).2 f) hw hv
    obtain ⟨c, hc⟩ := CrdCalc.crd_unique hO (hT l K y w hW' hw)
    refine ⟨((u⁻¹ * c : Kˣ) : K), Units.ne_zero _, fun i => ?_⟩
    rw [Units.val_mul, _root_.mul_assoc, Units.eq_inv_mul_iff_mul_eq]
    exact (congrFun hu i).symm.trans (hc i)
  · intro z hz hcl
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 (Q.cover.ge (Set.mem_univ z))
    obtain ⟨K, _, x, hx, hc⟩ := hind l z hl hcl
    refine ⟨K, _, x, hx, fun c h => ?_⟩
    have hxW : ⊤ ≤ x ⁻¹ᵁ (W ⊓ Q.W l) := (top_le_preimage_iff _ _).2 (by rw [hx]; exact Set.singleton_subset_iff.2 ⟨hz, hl⟩)
    have h1 := isUnit_map_valR x hxW (hu l)
    refine Matrix.vecMul_injective_of_isUnit h1 ((hc _ fun g j hg hgx => ?_).trans (Matrix.zero_vecMul _).symm)
    by_cases hj : ⊤ ≤ g ⁻¹ᵁ (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι).U j
    · have h2 := hT l K g _ (by rw [hgx]; exact le_preimage_mono x inf_le_left hxW) (crd_chart (Q.σ l) g j hj)
      rw [hgx] at h2
      obtain ⟨y₁, hy₁⟩ := exists_lift (g ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) Q.G ((top_le_preimage_iff _ _).2 hg)
      have e1 : (y₁ ≫ e.inv) ≫ Z.G.hom = x := by
        rw [← he, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hy₁, hgx]
      obtain ⟨g', hg'⟩ := exists_lift (y₁ ≫ e.inv) (Z.G.hom ⁻¹ᵁ W) (by
        rw [← Scheme.Hom.comp_preimage, e1]
        exact le_preimage_mono x inf_le_left hxW)
      have e2 : g' ≫ F = g ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι := by
        simp only [F, reassoc_of% hg', Iso.inv_hom_id_assoc, hy₁]
      rw [← e2] at h2
      obtain ⟨jO, u, -, hv⟩ := (hcrd K g' _).2 h2
      have h3 := h g' jO (by rw [reassoc_of% hg', ← e1, Category.assoc])
      change (c ᵥ* _) ⬝ᵥ (fun k => valR g _ ((Q.σ l k).f j)) = 0
      rw [← Matrix.dotProduct_mulVec]
      calc _ = ∑ i, (u : K) * (c i * valR g' _ ((GlobalTheory.secPull (T' i) F').f jO)) :=
          Finset.sum_congr rfl fun i _ => by rw [hv i, mul_left_comm]
        _ = 0 := by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ h3
    · exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (dif_neg hj)
  · intro hab
    have := hAb.2 W hab
    have hp : IsProper (Z.G.hom ∣_ W) := by
      delta morphismRestrict
      infer_instance
    have : IsAffine W := hW
    have : CompactSpace (Z.G.hom ⁻¹ᵁ W).toScheme := QuasiCompact.compactSpace_of_compactSpace (Z.G.hom ∣_ W)
    have : IsOpenImmersion (F' ≫ (Q.P.hom ⁻¹ᵁ W).ι) := by rw [hF']; infer_instance
    have : IsOpenImmersion F' := IsOpenImmersion.of_comp F' (Q.P.hom ⁻¹ᵁ W).ι
    have ha : IsAmpleLB (L.pull (Q.P.hom ⁻¹ᵁ W).ι) :=
      isAmpleLB_of_cover hL' le_rfl (fun i => secToPow (T' i) 1)
        (by simp only [nonzeroLocus_secToPow _ le_rfl, hT']) fun i => by
          rw [nonzeroLocus_secToPow _ le_rfl, nonzeroLocus_secPull]
          exact (haff i).preimage_of_isOpenImmersion _ (by rw [Scheme.Opens.opensRange_ι]; exact hle i)
    have : IsProper (Over.mk (Z.G.hom ∣_ W)).hom := hp
    exact (relAmple_iff_isAmpleLB_of_isAffine (Over.mk (Z.G.hom ∣_ W)) (LB.isLB_pull hL' _)).2
      (ha.pull_of_isOpenImmersion F')
end GlobalTheory.ZH.SecCoord
