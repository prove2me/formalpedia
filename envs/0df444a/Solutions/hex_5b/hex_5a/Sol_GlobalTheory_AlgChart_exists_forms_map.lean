-- Prove2me | solution 1 for GlobalTheory.AlgChart.exists_forms_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:29:42.098459+00:00
-- url     : https://prove2.me/submissions/a2b243b5-90e3-4546-85ea-4ee855dc690c

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_CxPts_ev_mul
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_CxPts_ev_add
import Theorems.hex_c3.hex_a7.Thm_GlobalTheory_CxPts_ev_algX
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_ec.hex_07.Thm_GlobalTheory_AlgChart_differentiableAt_ev
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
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
theorem _root_.solution {W : Y.Opens} {y : CxPts p σ} (hy : y ∈ c.e.source)
    (hW : y ∈ ptsIn p σ W) : ∃ Λ : FormsOn p D W →ₛₗ[evHom hW] ℂ,
      ∀ f, Λ (dOn p f) = (c.jacMat f y).det := by
  let := (algX p W).toAlgebra
  let := (evHom hW).toAlgebra
  let := σ.toAlgebra
  have : IsScalarTower k Γ(Y, W) ℂ := IsScalarTower.of_algebraMap_eq fun a =>
    (ev_algX hW a).symm.trans (ev_eq hW _)
  have hn : ∀ᶠ v in 𝓝 (c.e y), c.e.symm v ∈ ptsIn p σ W :=
    eventually_of_mem ((isOpen_over c.e (isOpen_ptsIn W)).mem_nhds (mem_over c.e hy hW)) fun _ h => h.2
  let δ (f : Γ(Y, W)) : Fin D → ℂ := fun b =>
    fderiv ℂ (ev p σ W f ∘ c.e.symm) (c.e y) (EuclideanSpace.single b 1)
  have hd := fun f : Γ(Y, W) => c.differentiableAt_ev f hy hW
  have hmul (f g : Γ(Y, W)) : δ (f * g) = f • δ g + g • δ f := by
    funext b
    have e : ev p σ W (f * g) ∘ c.e.symm = (ev p σ W f ∘ c.e.symm) * (ev p σ W g ∘ c.e.symm) :=
      funext fun v => ev_mul _ _ _
    simp only [δ, e, fderiv_mul (hd f) (hd g), Function.comp_apply, c.e.left_inv hy, ev_eq hW]
    rfl
  have hc (a : k) : δ (algebraMap k _ a) = 0 := by
    funext b
    have e : ev p σ W (algX p W a) ∘ c.e.symm =ᶠ[𝓝 (c.e y)] fun _ => σ a :=
      hn.mono fun v hv => ev_algX hv a
    change fderiv ℂ (ev p σ W (algX p W a) ∘ c.e.symm) _ _ = 0
    rw [e.fderiv_eq]
    simp
  let d : Derivation k Γ(Y, W) (Fin D → ℂ) := Derivation.mk'
    { toFun := δ
      map_add' := fun f g => by
        funext b
        have e : ev p σ W (f + g) ∘ c.e.symm = (ev p σ W f ∘ c.e.symm) + (ev p σ W g ∘ c.e.symm) :=
          funext fun v => ev_add _ _ _
        simp only [δ, e, fderiv_add (hd f) (hd g)]
        rfl
      map_smul' := fun a f => by
        rw [Algebra.smul_def, hmul, hc, smul_zero, add_zero, algebraMap_smul]
        rfl } hmul
  let det : (Fin D → ℂ) [⋀^Fin D]→ₗ[Γ(Y, W)] ℂ :=
    { (Matrix.detRowAlternating (n := Fin D) (R := ℂ)).toMultilinearMap.restrictScalars Γ(Y, W) with
      map_eq_zero_of_eq' := (Matrix.detRowAlternating (n := Fin D) (R := ℂ)).map_eq_zero_of_eq }
  let Λ := exteriorPower.alternatingMapLinearEquiv (det.compLinearMap d.liftKaehlerDifferential)
  refine ⟨⟨Λ.toAddHom, Λ.map_smul⟩, fun f => ?_⟩
  refine (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _).trans ?_
  simp only [AlternatingMap.compLinearMap_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl
end GlobalTheory.AlgChart
