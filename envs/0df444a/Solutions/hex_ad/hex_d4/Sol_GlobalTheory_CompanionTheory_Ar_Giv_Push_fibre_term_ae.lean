-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Push.fibre_term_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:55.604235+00:00
-- url     : https://prove2.me/submissions/c7dfffbd-6062-4421-920e-5b4845ad7e1c

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
import Definitions.hex_c8.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreFinite
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Definitions.hex_be.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeI
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Definitions.hex_8e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensDivJacN
import Definitions.hex_f8.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartIntegralPotentialLocallyFinite
import Theorems.hex_ae.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_trivLine_smooth
import Theorems.hex_da.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_sheet_density_eq
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_78.hex_12.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_exists_sheet_3593ffbf3cde
import Theorems.hex_24.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_image_bad_null_14ddcc839a1a
import Theorems.hex_40.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_mem_fibre_data_23de762adfbc
import Theorems.hex_56.hex_95.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_modelW_injOn_1f2cae1c87fe
import Theorems.hex_0c.hex_49.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_modelW_mem_fibre_f881c9d821a0
import Theorems.hex_a6.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_notMem_of_notMem_bad_4e595abb28d9
import Theorems.hex_25.hex_92.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_proj_eq_of_segre_5e731bf6115c
import Theorems.hex_4a.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_psi_zero_ne_of_not_mem_bad_4a4c61b8eccd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv.Push
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (n : ℕ) (M : CxModel P n) (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (Y Z : Set M.Xc) (N : Set ((Σ k, ι k) → ℂ)) (c : Fin n → ℝ) (B : Fin n → HermLine ι) (Φ : Fin n → LocPot M.Xc) (g : ((Σ k, ι k) → ℂ) → ℝ) (G₀ : M.Xc → ℝ), IsArithVar P (n + 1) → IsGoodProj P Q → IsOpen Y → (∀ j, volume ((M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' (Yᶜ ∪ Z)) = 0) → IsPtsNull P n N → (∀ i x, M.atlas.SmoothOn ((Φ i).U x ∩ Y) ((Φ i).φ x)) → (∀ i, ∀ x, ∀ y₀ ∈ (Φ i).U x ∩ Y, ∃ U : Set M.Xc, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ (Φ i).U x ∩ Y ∧ ∃ s : M.Xc → (Σ k, ι k) → ℂ, (∀ y' ∈ U, s y' ∈ mcPts (P) ∧ M.proj (s y') = y') ∧ (∀ p, M.atlas.HoloOn U fun y' => s y' p) ∧ ∃ G : M.Xc → ℂ, M.atlas.HoloOn U G ∧ ∀ y' ∈ U, (Φ i).φ x y' - (fun z => c i * Real.log ((B i).h z)) (s y') = (G y').re) → (∀ z ∈ mcPts P, z ∉ N → M.proj z ∈ Y → M.proj z ∉ Z → g z = G₀ (M.proj z)) → ∀ᵐ y, ∃ W : M.Xc → (((k : K) → ι k) → ℂ), Set.InjOn W (modelQ M Q ⁻¹' {y} \ modelBad M Q (Yᶜ ∪ Z)) ∧ fibre P Q y = W '' (modelQ M Q ⁻¹' {y} \ modelBad M Q (Yᶜ ∪ Z)) ∧ ∀ x ∈ modelQ M Q ⁻¹' {y} \ modelBad M Q (Yᶜ ∪ Z), sheetDensity P Q (fun i z => c i * Real.log ((B i).h z)) g y (W x) = G₀ x * pushDens M.atlas Φ (modelQ M Q) x := by
  intro K _ ι _ P n M Q Y Z N c B Φ g G₀ hP hQ hY hnull hN hΦs hΦt hg
  have hnull' : volume ({y : Fin n → ℂ | ∃ z ∈ mcPts P, z ∈ N ∧ Q (segre z) = Fin.cons 1 y} ∪
      modelQ M Q '' (modelBad M Q (Yᶜ ∪ Z) ∩ {x | Q (segre (modelLift M x x)) 0 ≠ 0})) = 0 :=
    measure_union_null (hN Q hQ) (image_bad_null M Q hnull)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull'] with y hy
  have hyN : ¬ ∃ z ∈ mcPts P, z ∈ N ∧ Q (segre z) = Fin.cons 1 y := fun h => hy (Or.inl h)
  have hfib : fibre P Q y = modelW M Q '' (modelQ M Q ⁻¹' {y} \ modelBad M Q (Yᶜ ∪ Z)) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl, hΨz⟩
      obtain ⟨h0, hq, hw⟩ := mem_fibre_data M Q hz hΨz
      exact ⟨M.proj z, ⟨hq, fun hb => hy (Or.inr ⟨M.proj z, ⟨hb, h0⟩, hq⟩)⟩, hw⟩
    · rintro ⟨x, hx, rfl⟩
      have := modelW_mem_fibre M Q hP.1 hP.2.1.2.1 (psi_zero_ne_of_not_mem_bad M Q hx.2)
      rwa [show modelQ M Q x = y from hx.1] at this
  refine ⟨modelW M Q, (modelW_injOn M Q).mono fun x hx => psi_zero_ne_of_not_mem_bad M Q hx.2, hfib,
    fun x hx => ?_⟩
  have hxy : modelQ M Q x = y := hx.1
  have hxb : x ∉ modelBad M Q (Yᶜ ∪ Z) := hx.2
  subst hxy
  have hxE := notMem_of_notMem_bad M Q hxb
  have hxY : x ∈ Y := by
    by_contra h
    exact hxE (Or.inl h)
  have hxZ : x ∉ Z := fun h => hxE (Or.inr h)
  obtain ⟨γ, hγ, -⟩ := exists_sheet M Q (trivLine ι) 0 (Yᶜ ∪ Z) hP trivLine_smooth x hxb
  have hex : ∃ γ, IsSheet P Q (modelQ M Q x) (modelW M Q x) γ := ⟨γ, hγ⟩
  have hγ' : IsSheet P Q (modelQ M Q x) (modelW M Q x) hex.choose := hex.choose_spec
  have hz' : hex.choose (modelQ M Q x) ∈ mcPts P := hγ'.2.self_of_nhds.2.1
  have hproj : M.proj (hex.choose (modelQ M Q x)) = x :=
    proj_eq_of_segre M hz' _ (inv_ne_zero (psi_zero_ne_of_not_mem_bad M Q hxb)) hγ'.1
  have hgv : g (hex.choose (modelQ M Q x)) = G₀ x :=
    (hg _ hz' (fun hzN => hyN ⟨_, hz', hzN, hγ'.2.self_of_nhds.2.2⟩)
      (by rw [hproj]; exact hxY) (by rw [hproj]; exact hxZ)).trans (by rw [hproj])
  have hsm : ∀ i, ContDiffAt ℝ 2 ((Φ i).φ x ∘ (M.atlas.chart (chartIdx M.atlas x)).symm)
      (M.atlas.chart (chartIdx M.atlas x) x) := by
    intro i
    have hk : x ∈ (M.atlas.chart (chartIdx M.atlas x)).source :=
      Classical.choose_spec (M.atlas.cover x)
    have hxk := (M.atlas.chart (chartIdx M.atlas x)).left_inv hk
    have hmem : M.atlas.chart (chartIdx M.atlas x) x ∈ (M.atlas.chart (chartIdx M.atlas x)).target ∩
        (M.atlas.chart (chartIdx M.atlas x)).symm ⁻¹' ((Φ i).U x ∩ Y) :=
      ⟨(M.atlas.chart _).map_source hk, by
        rw [Set.mem_preimage, hxk]; exact ⟨(Φ i).mem_U x, hxY⟩⟩
    have hop := (M.atlas.chart (chartIdx M.atlas x)).isOpen_inter_preimage_symm
      (((Φ i).isOpen_U x).inter hY)
    exact ((hΦs i x _).contDiffAt (hop.mem_nhds hmem)).of_le (WithTop.coe_le_coe.2 le_top)
  have hsec : ∀ i, ∃ U : Set M.Xc, IsOpen U ∧ x ∈ U ∧ ∃ s : M.Xc → (Σ k, ι k) → ℂ,
      (∀ y' ∈ U, s y' ∈ mcPts P ∧ M.proj (s y') = y') ∧ (∀ p, M.atlas.HoloOn U fun y' => s y' p) ∧
      ∃ G : M.Xc → ℂ, M.atlas.HoloOn U G ∧
        ∀ y' ∈ U, (Φ i).φ x y' - c i * Real.log ((B i).h (s y')) = (G y').re := by
    intro i
    obtain ⟨U, hU, hxU, -, s, hs, hsa, G, hG, hpot⟩ := hΦt i x x ⟨(Φ i).mem_U x, hxY⟩
    exact ⟨U, hU, hxU, s, hs, hsa, G, hG, hpot⟩
  unfold sheetDensity
  rw [dif_pos hex]
  beta_reduce
  rw [hgv, sheet_density_eq M Q (Yᶜ ∪ Z) x hxb hγ' c B Φ hsm hsec]
end GlobalTheory.CompanionTheory.Ar.Giv.Push
