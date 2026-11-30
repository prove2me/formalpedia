-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.MetricOrth.exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:38:51.989237+00:00
-- url     : https://prove2.me/submissions/a25b5a65-b96c-4098-8737-b1f92a95e467

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_9f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieMetricStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_80.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsOrthogonalLieMetric
import Theorems.hex_4b.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_MetricOrth_exists_coeff
import Theorems.hex_46.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_MetricOrth_core_sum
import Theorems.hex_30.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_MetricOrth_core_zero_left
import Theorems.hex_9a.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_MetricOrth_core_zero_right
import Theorems.hex_4e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_MetricOrth_core_expand
import Theorems.hex_cd.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_MetricOrth_valAt_act
import Theorems.hex_c3.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_MetricOrth_eig_act
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_act
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.MetricOrth
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Sp Ω ⟶ X}
  {Li : Type} [AddCommGroup Li] [Module Ω Li]
namespace GlobalTheory.CompanionTheory.Ar.MetricOrth
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCommMonObj G] {K : Type} {J : K → Type}
    {y : (Σ k, J k) → Ω} (M : LieModel G ξ Li) (act : OAct (𝓞 E) G) (ρ : 𝓞 E →+* Module.End Ω Li)
    (hρ : M.IsActOf act.act ρ) (h₀ : LieMetric M y) : ∃ h : LieMetric M y, h.Orth act := by
  obtain ⟨Ix, _, α, d, m, hd1, hd0, hdc, hm1, hm2⟩ := exists_coeff E
  let c : Ix → Ix → ℂ := fun a b => ∑ τ, starRingEnd ℂ (d τ a) * d τ b
  have hcc : ∀ τ : 𝓞 E →+* ℂ, (starRingEnd ℂ).comp ((starRingEnd ℂ).comp τ) = τ := fun τ => by
    ext x; simp
  let cj : (𝓞 E →+* ℂ) ≃ (𝓞 E →+* ℂ) := ⟨fun τ => (starRingEnd ℂ).comp τ, fun τ => (starRingEnd ℂ).comp τ, hcc, hcc⟩
  have hc : ∀ a b, starRingEnd ℂ (c a b) = c a b := by
    intro a b
    simp only [c, map_sum, map_mul, Complex.conj_conj]
    refine Fintype.sum_equiv cj _ _ fun τ => ?_
    show d τ a * starRingEnd ℂ (d τ b) = starRingEnd ℂ (d (cj τ) a) * d (cj τ) b
    have h1 : d (cj τ) a = starRingEnd ℂ (d τ a) := (hdc τ a).symm
    have h2 : d (cj τ) b = starRingEnd ℂ (d τ b) := (hdc τ b).symm
    rw [h1, h2, Complex.conj_conj]
  let ip' : ∀ z : Sp ℂ ⟶ X, (epsAt z ⟶ G) → (epsAt z ⟶ G) → ℂ := fun z v w =>
    ∑ a, ∑ b, c a b * h₀.ip z (v ≫ act.act (α a)) (w ≫ act.act (α b))
  have hsum : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρz : 𝓞 E →+* Module.End ℂ V),
      ∑ τ, ∑ a, d τ a • ρz (α a) = 1 := by
    intro V _ _ ρz
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hm2, Int.cast_smul_eq_zsmul]
    rw [← map_one ρz, ← hm1, map_sum]
    simp only [map_zsmul]
  have key : ∀ (z : Sp ℂ ⟶ X) (V : Type) [AddCommGroup V] [Module ℂ V] (Mz : LieModel G z V)
      (ρz : 𝓞 E →+* Module.End ℂ V), Mz.IsActOf act.act ρz → ∀ core : InnerProductSpace.Core ℂ V,
      (∀ a b, core.inner a b = h₀.ip z (Mz.pt a) (Mz.pt b)) → ∀ x x',
      ip' z (Mz.pt x) (Mz.pt x') =
        ∑ τ, core.inner ((∑ a, d τ a • ρz (α a)) x) ((∑ a, d τ a • ρz (α a)) x') := by
    intro z V _ _ Mz ρz hρz core hcore x x'
    have h1 : ∀ τ, core.inner ((∑ a, d τ a • ρz (α a)) x) ((∑ a, d τ a • ρz (α a)) x') =
        ∑ a, ∑ b, starRingEnd ℂ (d τ a) * d τ b * core.inner (ρz (α a) x) (ρz (α b) x') := by
      intro τ
      rw [← core_expand]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcore, hρz (α a) x, hρz (α b) x', ← Finset.sum_mul]
  refine ⟨{ ip := ip', herm := ?_, conj := ?_, cont := ?_ }, ?_⟩
  · intro z V _ _ Mz
    obtain ⟨ρz, hρz, -⟩ := lieModel_exists_unique_act X G ℂ z V Mz (𝓞 E) act.act act.hom act.one act.mul act.add
    obtain ⟨core, hcore⟩ := h₀.herm z V Mz
    obtain ⟨core', h'⟩ := core_sum core (fun τ => ∑ a, d τ a • ρz (α a)) (hsum ρz)
    exact ⟨core', fun a b => (h' a b).trans (key z V Mz ρz hρz core hcore a b).symm⟩
  · intro z v w v' w' hv hw
    show ip' _ v' w' = starRingEnd ℂ (ip' z v w)
    simp only [ip', map_sum, map_mul, hc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact h₀.conj z _ _ _ _ (by rw [Over.comp_left, hv, Over.comp_left, Category.assoc])
      (by rw [Over.comp_left, hw, Over.comp_left, Category.assoc])
  · intro a b
    choose F hF1 hF2 using fun i j => h₀.cont (ρ (α i) a) (ρ (α j) b)
    refine ⟨fun w => ∑ i, ∑ j, c i j * F i j w, ?_, ?_⟩
    · refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
        continuousOn_const.mul ((hF1 i j).mono ?_)
      rintro w ⟨z, va, vb, hw, ha, hb⟩
      exact ⟨z, va ≫ act.act (α i), vb ≫ act.act (α j), hw, valAt_act M act ρ hρ z _ ha,
        valAt_act M act ρ hρ z _ hb⟩
    · intro z w va vb hw ha hb
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hF2 i j z w _ _ hw (valAt_act M act ρ hρ z _ ha) (valAt_act M act ρ hρ z _ hb)]
  · intro z τ τ' v w hne hv hw
    obtain ⟨V, _, _, ⟨Mz⟩⟩ := lieModel_exists X G ℂ z
    obtain ⟨ρz, hρz, -⟩ := lieModel_exists_unique_act X G ℂ z V Mz (𝓞 E) act.act act.hom act.one act.mul act.add
    obtain ⟨core, hcore⟩ := h₀.herm z V Mz
    obtain ⟨x, rfl⟩ := Mz.onto v hv.1
    obtain ⟨x', rfl⟩ := Mz.onto w hw.1
    have hP : ∀ (σ υ : 𝓞 E →+* ℂ) (u : V), IsLieEigen act z υ (Mz.pt u) → σ ≠ υ →
        (∑ a, d σ a • ρz (α a)) u = 0 := by
      intro σ υ u hu hne'
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, eig_act Mz act ρz hρz hu, smul_smul]
      rw [← Finset.sum_smul, hd0 υ σ hne'.symm, zero_smul]
    show ip' z _ _ = 0
    rw [key z V Mz ρz hρz core hcore x x']
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hσ : σ = τ
    · rw [hP σ τ' x' hw (hσ ▸ hne), core_zero_right]
    · rw [hP σ τ x hv hσ, core_zero_left]
end GlobalTheory.CompanionTheory.Ar.MetricOrth
