-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue.comp_coeff_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:51.575851+00:00
-- url     : https://prove2.me/submissions/daca90a9-12af-43f9-a5f0-7997e7c1cfca

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_bc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangentsStatement
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalkStatement
import Definitions.hex_8f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentComplexPointTangents
import Theorems.hex_de.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_gen_over
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spec_cancel
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_39.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_spec_comp__612e66254efe
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFrames GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.Flat.EigVb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
namespace GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
theorem _root_.solution (Z : CptOver Y U) (hfr : ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a)
    (p : Cpt (Z.ξ₀ ≫ Y.j)) (κ : c.F →+* Y.X.presheaf.stalk p.1) (hκ : (genMap (Z.ξ₀ ≫ Y.j) p).comp κ = Z.inc)
    (θ : Y.X.presheaf.stalk p.1 →+* ℂ) (σ : c.F →+* ℂ) (hy : (spMap θ ≫ Y.X.fromSpecStalk p.1) ≫ Y.s = spMap (σ.comp β)) :
    θ.comp κ = σ := by
  let t : Spec (Y.X.presheaf.stalk p.1) ⟶ Spec (CommRingCat.of O) := Y.X.fromSpecStalk p.1 ≫ Y.s
  let θ₀ : O →+* Y.X.presheaf.stalk p.1 := (Spec.preimage t).hom
  have ht : Spec.map (CommRingCat.ofHom θ₀) = t := by
    simp only [θ₀, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hg : (genMap (Z.ξ₀ ≫ Y.j) p).comp θ₀ = Z.inc.comp β := by
    refine LieVB.spec_cancel (𝟙 _) ?_
    rw [Category.comp_id, Category.comp_id, ← LieVB.spec_comp', ht]
    refine Eq.trans ?_ (gen_over Z)
    show _ ≫ Y.X.fromSpecStalk p.1 ≫ Y.s = _
    rw [← Category.assoc, LieCarrier.genMap_fromSpecStalk p]
  have hκβ : ∀ o, κ (β o) = θ₀ o := fun o => Z.gen.inj p (by
    have h1 := congrArg (fun f : c.F →+* Z.Ω => f (β o)) hκ
    have h2 := congrArg (fun f : O →+* Z.Ω => f o) hg
    exact h1.trans h2.symm)
  have hθ : θ.comp θ₀ = σ.comp β := by
    have h1 : Spec.map (CommRingCat.ofHom (θ.comp θ₀)) = Spec.map (CommRingCat.ofHom (σ.comp β)) := by
      rw [← spec_comp, ht]
      exact (Category.assoc _ _ _).symm.trans hy
    exact congrArg (fun f => f.hom) (Spec.map_injective h1)
  have hv : ∀ o, θ (κ (β o)) = σ (β o) := fun o => by
    rw [hκβ]
    exact congrArg (fun f : O →+* ℂ => f o) hθ
  refine RingHom.ext fun x => ?_
  obtain ⟨a, b, hb, hx⟩ := hfr x
  have hne : σ (β b) ≠ 0 := (map_ne_zero σ).2 hb
  refine mul_right_cancel₀ hne ?_
  show θ (κ x) * σ (β b) = σ x * σ (β b)
  rw [← hv b, ← map_mul, ← map_mul, hx, hv a, hv b, ← map_mul, hx]
end GlobalTheory.CompanionTheory.Ar.LocFrames.EigValue
