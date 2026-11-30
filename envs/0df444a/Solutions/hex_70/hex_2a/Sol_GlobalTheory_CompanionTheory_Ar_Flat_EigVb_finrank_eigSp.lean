-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.EigVb.finrank_eigSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:28.912351+00:00
-- url     : https://prove2.me/submissions/5d72eb80-7735-4726-b931-372cc9e64c17

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Theorems.hex_1e.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_exists_equiv
import Theorems.hex_47.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_eig_transfer
import Theorems.hex_8d.hex_84.Thm_Formalism_L2_Pj_gfp_eig_iff
import Theorems.hex_29.hex_15.Thm_Formalism_L2_Pj_gfp_finrank
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_LieMove_models_correspond
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.EigVb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.EigVb
theorem _root_.solution (Z : CptOver Y U) (τ : E →+* ℂ) :
    Module.finrank Z.Ω (eigSp Z.ρ (Z.inc.comp (tauIn c τ))) = D.mult τ := by
  classical
  letI : Algebra c.F Z.Ω := Z.inc.toAlgebra
  let x : Sp Z.Ω ⟶ Xo.X := Z.ξ₀ ≫ pullback.fst _ _
  have hx0 : x ≫ Xo.s = Formalism.L2.Pj.sOf c Z.Ω := by
    show (Z.ξ₀ ≫ pullback.fst _ _) ≫ Xo.s = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, Z.over_inc]
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  haveI hs : Smooth ((Over.pullback x).obj Xo.univ.t.G).hom := by
    have := Xo.univ.t.semi.smooth
    show Smooth (pullback.snd Xo.univ.t.G.hom x)
    infer_instance
  obtain ⟨n, xc, hx⟩ := Chart.univChartLoc ((Over.pullback x).obj Xo.univ.t.G)
  obtain ⟨M₂, e₂⟩ := (LieMove.models_correspond (x := Z.ξ₀) Y.m.cart Z.V).1 Z.M
  obtain ⟨M₃, e₃⟩ := (LieMove.models_correspond (x := Z.ξ₀) Y.m0.toSABMap.cart Z.V).2 M₂
  obtain ⟨ψ, hψ⟩ := exists_equiv M₃ (gfpModel hx)
  have hmem : ∀ e, e ∈ eigSp Z.ρ (Z.inc.comp (tauIn c τ)) ↔ ψ e ∈ Formalism.L2.Pj.gfpEig (c := c) hx τ := by
    intro e
    have hv : Formalism.L2.Pj.gfpVec x xc (ψ e) = (M₃.pt e).left := congrArg (fun k => k.left) (hψ e)
    have h0 := Formalism.L2.Pj.gfp_eig_iff (c := c) hx τ (ψ e)
    rw [hv] at h0
    refine Iff.trans ?_ h0
    show _ ↔ ∀ a : 𝓞 E, (M₃.pt e).left ≫ (Xo.univ.t.act.act a).left =
      spMap (Geo.Tor.epsMul (Z.inc (tauIn c τ a))) ≫ (M₃.pt e).left
    simp only [eigSp, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    refine forall_congr' fun a => ?_
    have hAw : (M₂.pt e).left ≫ Y.oF.t.G.hom = spMap (algebraMap _ _) ≫ Z.ξ₀ := Over.w (M₂.pt e)
    have hAB : (M₂.pt e).left ≫ Y.oF.t.G.hom =
        (Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul (Z.inc (tauIn c τ a)))) ≫ (M₂.pt e).left) ≫ Y.oF.t.G.hom := by
      rw [Category.assoc, hAw, ← Category.assoc, LieMove.epsMul_comp_alg]
    have T1 := eig_transfer Y.m.cart.1 (Y.oF.t.act.act a) (Y.t.act.act a) (Y.m.act a) _ _ hAB
    have T2 := eig_transfer Y.m0.cart.1 (Y.oF.t.act.act a) (Xo.univ.t.act.act a) (Y.m0.act a) _ _ hAB
    have L1 : Z.ρ a e = (Z.inc.comp (tauIn c τ)) a • e ↔ (Z.M.pt e).left ≫ (Y.t.act.act a).left =
        Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul (Z.inc (tauIn c τ a)))) ≫ (Z.M.pt e).left := by
      constructor
      · intro h
        have h1 := Z.M.smul (Z.inc (tauIn c τ a)) e
        have h2 : Z.M.pt (Z.inc (tauIn c τ a) • e) = Z.M.pt e ≫ Y.t.act.act a := by
          rw [← Z.act a e]
          exact congrArg Z.M.pt h.symm
        rw [h2, Over.comp_left] at h1
        exact h1
      · intro h
        refine Z.M.inj (Over.OverMorphism.ext ?_)
        rw [Z.act a e, Over.comp_left]
        refine h.trans ?_
        exact (Z.M.smul (Z.inc (tauIn c τ a)) e).symm
    refine L1.trans ?_
    rw [← e₂ e, ← e₃ e]
    simp only [Category.assoc] at T1 T2 ⊢
    exact T1.symm.trans T2
  have hmap : (eigSp Z.ρ (Z.inc.comp (tauIn c τ))).map ψ.toLinearMap = Formalism.L2.Pj.gfpEig (c := c) hx τ := by
    ext y
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (hmem e).1 he
    · intro hy
      exact ⟨ψ.symm y, (hmem _).2 (by simpa using hy), by simp⟩
  rw [← Formalism.L2.Pj.gfp_finrank hx0 hx τ, ← hmap, LinearEquiv.finrank_map_eq]
end GlobalTheory.CompanionTheory.Ar.Flat.EigVb
