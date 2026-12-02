-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.phi_isPsh_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:33:00.385718+00:00
-- url     : https://prove2.me/submissions/2e1ac878-8441-410e-8b81-f317276caefe

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_ad.hex_19.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFamilySmoothEntriesStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_b9.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentPolynomialInActionStatement
import Definitions.hex_8c.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicQuotientStructureStatement
import Definitions.hex_14.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicLocalQuotientMapStatement
import Definitions.hex_88.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrameStatement
import Definitions.hex_42.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicSpanCoefficientsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
import Definitions.hex_69.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosIffLinearIndependentStatement
import Definitions.hex_e3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetCuspFramePlurisubharmonic
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_isPsh_add
import Theorems.hex_76.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_isPsh_zero
import Theorems.hex_e2.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_isPsh_sum
import Theorems.hex_23.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_hol_eig
import Theorems.hex_d7.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_perEmb
import Theorems.hex_9a.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_localQuot
import Theorems.hex_6f.hex_84.Thm_GlobalTheory_CompanionTheory_AnForm_PshLocal_isPsh_mono
import Theorems.hex_40.hex_9d.Thm_GlobalTheory_CompanionTheory_AnForm_PshLocal_isPsh_of_locally
import Theorems.hex_8c.hex_40.Thm_GlobalTheory_CompanionTheory_Relay_holomorphic_family_smooth_entries
import Theorems.hex_8f.hex_87.Thm_GlobalTheory_CompanionTheory_Relay_isotropic_eigencomponent_conjugate_form
import Theorems.hex_6a.hex_a1.Thm_GlobalTheory_CompanionTheory_Relay_isotropic_sublattice_covolume_positive
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_8a.hex_c5.Thm_GlobalTheory_T_gram_det_pos_iff_linearIndependent
import Theorems.hex_b5.hex_f1.Thm_GlobalTheory_T_holomorphic_family_smooth_entries
import Theorems.hex_58.hex_57.Thm_GlobalTheory_T_isotropic_eigencomponent_conjugate_form
import Theorems.hex_ee.hex_c5.Thm_GlobalTheory_T_isotropic_sublattice_covolume_positive
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_5e.hex_34.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_congr__d6607dc0811a
import Theorems.hex_ce.hex_92.Thm_P2M_GroundTheory_Heights__Heights_Regular_isPsh_mono_158b3583c42f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
open ReciprocityTheory.AnForm.A (IsPsh)
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (n : ℕ) (U : Set (Fin n → ℂ)) (R : (Fin n → ℂ) → RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (m : ℕ) (b : Ψ → Fin m → (Fin n → ℂ) → Fin g → ℂ) (I : Submodule (𝓞 E) Λ), IsOpen U → IsHolFam U R → IsCMFam σ → IsEigFrames U (fun t => (R t).B) σ b → (∀ t ∈ U, (R t).IsCusp I) → ReciprocityTheory.AnForm.A.IsPsh U (fun t => (R t).logDet (fun τ i => b τ i t) - Real.log ((R t).nz σ I)) ∧ ContinuousOn (fun t => (R t).nz σ I) U := by
  intro E _ _ _ g Λ _ _ Ψ _ n U R σ m b I hU hHol hCM hB hC
  have hcusp : ∀ t ∈ U, I ≠ ⊥ ∧ IsIsoSub (R t).form I := fun t ht => ⟨(hC t ht).1, (hC t ht).2.2⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨t₁, ht₁⟩
  · refine ⟨GlobalTheory.CompanionTheory.AnForm.PshLocal.isPsh_of_locally n _ _ isOpen_empty (fun z hz => absurd hz (Set.notMem_empty z)),
      continuousOn_empty _⟩
  obtain ⟨⟨r, v, hv⟩, -⟩ := GlobalTheory.T.isotropic_sublattice_covolume_positive E g Λ Ψ (R t₁) σ I hCM (hcusp t₁ ht₁).2 (hcusp t₁ ht₁).1
  have hnz : ∀ t ∈ U, (R t).nz σ I = (R t).nzOf σ I v ∧ 0 < (R t).nz σ I := fun t ht => by
    have := ((GlobalTheory.T.isotropic_sublattice_covolume_positive E g Λ Ψ (R t) σ I hCM (hcusp t ht).2 (hcusp t ht).1).2 r v hv)
    exact ⟨this.1, this.2.1⟩
  set w : Ψ → Fin r → (Fin n → ℂ) → Fin g → ℂ := fun τ a t => eigComp (R t).B (σ τ) ((R t).P (v a)) with hw
  set idx : ℝ := ((Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) with hidx
  have hidx0 : idx ≠ 0 := by
    rw [hidx]; exact_mod_cast hv.2.2.2
  have hwpos : ∀ t ∈ U, ∀ τ, 0 < ((R t).gram fun a => w τ a t).det.re := fun t ht τ =>
    ((GlobalTheory.T.gram_det_pos_iff_linearIndependent E g Λ (R t) _ _).1
      ((GlobalTheory.T.isotropic_eigencomponent_conjugate_form E g Λ Unit (R t) I (hcusp t ht).2 (σ τ)).2 r v hv.2.1 hv.2.2.1)).1
  have hlog : ∀ t ∈ U, (R t).logDet (fun τ i => b τ i t) - Real.log ((R t).nz σ I) =
      (∑ τ, (Real.log ((R t).gram fun i => b τ i t).det.re - Real.log ((R t).gram fun a => w τ a t).det.re)) +
        Real.log idx := by
    intro t ht
    rw [(hnz t ht).1]
    unfold RiemLat.nzOf RiemLat.logDet
    rw [Real.log_div (Finset.prod_ne_zero_iff.2 fun τ _ => (hwpos t ht τ).ne') hidx0,
      Real.log_prod (fun τ _ => (hwpos t ht τ).ne'), Finset.sum_sub_distrib]
    ring
  refine ⟨GlobalTheory.CompanionTheory.AnForm.PshLocal.isPsh_of_locally n U _ hU fun t₀ ht₀ => ?_, ?_⟩
  · obtain ⟨W, hWo, ht₀W, hWU, g', Λ', i1, i2, R', q, hR', hq, hker, hcomp⟩ :=
      localQuot hU hHol ht₀ (hC t₀ ht₀).2.1 (hcusp t₀ ht₀).2
    have hloc : ∀ τ, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ t₀ ∈ V ∧ V ⊆ W ∧
        IsPsh V (fun t => Real.log ((R t).gram fun i => b τ i t).det.re -
          Real.log ((R t).gram fun a => w τ a t).det.re) := fun τ =>
      perEmb hHol hWo hWU ht₀W hR' hq hker hcomp (fun t ht => (hcusp t ht).2) (σ τ) hv (hB.1 τ)
        (fun t ht => (hB.2 t ht τ).1) (fun t ht => (hB.2 t ht τ).2)
    choose V hVo ht₀V hVW hVp using hloc
    classical
    let V₀ : Set (Fin n → ℂ) := W ∩ ⋂ τ, V τ
    have hV₀o : IsOpen V₀ := hWo.inter (isOpen_iInter_of_finite hVo)
    have hV₀ : ∀ τ, V₀ ⊆ V τ := fun τ x hx => Set.mem_iInter.1 hx.2 τ
    refine ⟨V₀, hV₀o, ⟨ht₀W, Set.mem_iInter.2 ht₀V⟩, ?_⟩
    have hs := isPsh_add (isPsh_sum Finset.univ fun τ _ => GlobalTheory.CompanionTheory.AnForm.PshLocal.isPsh_mono (hV₀ τ) (hVp τ))
      (isPsh_zero V₀ (Real.log idx))
    exact GroundTheory.Heights₂.Heights.NineStatements.isPsh_congr' (fun t ht => (hlog t (hWU ht.1)).symm) hs
  · have hHm : ∀ i j, ContinuousOn (fun t => (R t).Hm i j) U := by
      intro i j
      obtain ⟨h1, h2⟩ := (GlobalTheory.T.holomorphic_family_smooth_entries E g Λ Ψ n U R hU hHol).1 i j
      have e : (fun t => (R t).Hm i j) = fun t => (((R t).Hm i j).re : ℂ) + (((R t).Hm i j).im : ℂ) * Complex.I := by
        funext t; exact (Complex.re_add_im _).symm
      rw [e]
      exact (Complex.continuous_ofReal.comp_continuousOn h1.continuousOn).add
        ((Complex.continuous_ofReal.comp_continuousOn h2.continuousOn).mul continuousOn_const)
    have hwc : ∀ τ a, ContinuousOn (w τ a) U := fun τ a => (hol_eig hHol.2 (σ τ) (v a)).continuousOn
    have hip : ∀ τ a c, ContinuousOn (fun t => (R t).ip (w τ a t) (w τ c t)) U := by
      intro τ a c
      unfold RiemLat.ip
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      refine continuousOn_finset_sum _ fun i _ => ((continuousOn_pi.1 (hwc τ c) i)).mul ?_
      refine continuousOn_finset_sum _ fun j _ => (hHm i j).mul ?_
      exact (continuous_star.comp_continuousOn (continuousOn_pi.1 (hwc τ a) j))
    have hdet : ∀ τ, ContinuousOn (fun t => ((R t).gram fun a => w τ a t).det.re) U := by
      intro τ
      have hm : ContinuousOn (fun t => (R t).gram fun a => w τ a t) U :=
        continuousOn_pi.2 fun a => continuousOn_pi.2 fun c => hip τ a c
      exact Complex.continuous_re.comp_continuousOn ((continuous_id.matrix_det).comp_continuousOn hm)
    have hc : ContinuousOn (fun t => (∏ τ, ((R t).gram fun a => w τ a t).det.re) / idx) U :=
      (continuousOn_finset_prod _ fun τ _ => hdet τ).div_const _
    refine hc.congr fun t ht => ?_
    rw [(hnz t ht).1]
    rfl
end GlobalTheory.CompanionTheory.Ar.Cusp
