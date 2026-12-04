-- Prove2me | solution 1 for GlobalTheory.AlgChart.exists_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:34:38.893745+00:00
-- url     : https://prove2.me/submissions/2fa6622d-b263-4bb1-879a-fe56c0105b83

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_96.hex_07.Thm_GlobalTheory_CxPts_continuousOn_ev
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_c3.hex_a7.Thm_GlobalTheory_CxPts_ev_algX
import Theorems.hex_37.hex_77.Thm_GlobalTheory_CxPts_ofHom_mem
import Theorems.hex_8a.hex_ac.Thm_GlobalTheory_CxPts_ev_ofHom
import Theorems.hex_d0.hex_ed.Thm_GlobalTheory_CxPts_holo_of_affine
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_59.hex_92.Thm_GlobalTheory_EtaleFamily_exists_holomorphic_sections
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


attribute [local simp] GlobalTheory.AlgChart.restr_source

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open CxPts
open GlobalTheory.AlgChart
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ} (c c' : AlgChart p σ D)
namespace GlobalTheory.AlgChart
theorem _root_.solution {U : Y.Opens} (hU : IsAffineOpen U) (x : Fin D → Γ(Y, U))
    (hx : (MvPolynomial.eval₂Hom (algX p U) x).Etale) {y : CxPts p σ} (hy : y ∈ ptsIn p σ U) :
    ∃ c : AlgChart p σ D, y ∈ c.e.source ∧ ∃ h : c.U = U, c.x = h ▸ x := by
  classical
  obtain ⟨N, τ, n, f, O, hN, hO, hO₀, hd, hτ, hrec⟩ :=
    EtaleFamily.exists_holomorphic_sections 0 D k Γ(Y, U) _ univ (fun _ => σ) 0 (evHom hy) hx
      isOpen_univ trivial (fun a => differentiableOn_const _)
      (fun a => by rw [MvPolynomial.eval₂Hom_C, ← ev_eq, ev_algX hy])
  simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X'] at hτ hrec
  let j (v : V D) : (Fin 0 → ℂ) × (Fin D → ℂ) := (0, v.ofLp)
  have hj : Differentiable ℂ j :=
    (differentiable_const _).prodMk (EuclideanSpace.equiv (Fin D) ℂ).differentiable
  let s (v : V D) : CxPts p σ := if h : j v ∈ N then ofHom hU (τ (j v)) (hτ _ h).2.1 else y
  have hsU (v) (h : j v ∈ N) : s v ∈ ptsIn p σ U := by
    simp only [s, dif_pos h]; exact ofHom_mem _ _ _
  have hsv (v) (h : j v ∈ N) (a) : ev p σ U a (s v) = τ (j v) a := by
    simp only [s, dif_pos h]; exact ev_ofHom _ _ _ a
  obtain ⟨hc, hh⟩ := holo_of_affine hU (hN.preimage hj.continuous) hsU fun a =>
    ((hd a).comp hj.differentiableOn fun _ h => h).congr fun v hv => hsv v hv a
  let S : Set (CxPts p σ) :=
    ptsIn p σ U ∩ (fun z => ((0 : Fin 0 → ℂ), fun i => ev p σ U (f i) z)) ⁻¹' O
  have hS : IsOpen S := (continuousOn_const.prodMk
    (continuousOn_pi.2 fun i => continuousOn_ev (f i))).isOpen_inter_preimage (isOpen_ptsIn U) hO
  let t (z : CxPts p σ) : V D := WithLp.toLp 2 fun a => ev p σ U (x a) z
  have hts (z) (hz : z ∈ S) : j (t z) ∈ N ∧ s (t z) = z := by
    obtain ⟨h₁, h₂⟩ := hrec 0 (evHom hz.1) (fun a => by rw [← ev_eq, ev_algX hz.1])
      (by simp only [← ev_eq hz.1]; exact hz.2)
    simp only [← ev_eq hz.1] at h₁ h₂
    refine ⟨h₁, Subtype.ext (ext_of_valR hU (hsU _ h₁) hz.1 fun a => ?_)⟩
    exact (hsv _ h₁ a).trans ((congrArg (· a) h₂).trans (ev_eq hz.1 a).symm)
  let e : OpenPartialHomeomorph (CxPts p σ) (V D) :=
    { toFun := t
      invFun := s
      source := S
      target := j ⁻¹' N ∩ s ⁻¹' S
      map_source' := fun z hz => ⟨(hts z hz).1, by rw [mem_preimage, (hts z hz).2]; exact hz⟩
      map_target' := fun v hv => hv.2
      left_inv' := fun z hz => (hts z hz).2
      right_inv' := fun v hv => by
        ext a
        exact (hsv v hv.1 _).trans ((hτ _ hv.1).2.2 a)
      open_source := hS
      open_target := hc.isOpen_inter_preimage (hN.preimage hj.continuous) hS
      continuousOn_toFun := (PiLp.continuous_toLp 2 _).comp_continuousOn
        ((continuousOn_pi.2 fun a => continuousOn_ev (x a)).mono inter_subset_left)
      continuousOn_invFun := hc.mono inter_subset_left }
  refine ⟨⟨e, U, hU, x, hx, inter_subset_left, fun _ _ _ => rfl,
    fun W g => (hh W g).mono fun v hv => ⟨hv.1.1, hv.2⟩⟩, ⟨hy, ?_⟩, rfl, rfl⟩
  simp only [← ev_eq hy] at hO₀
  exact hO₀
end GlobalTheory.AlgChart
