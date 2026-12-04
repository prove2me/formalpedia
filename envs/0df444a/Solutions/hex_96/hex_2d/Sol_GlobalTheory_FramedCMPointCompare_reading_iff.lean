-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.reading_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:37:01.584495+00:00
-- url     : https://prove2.me/submissions/41eabec9-d4a1-413c-bbb5-eff8edfc9fdc

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_Algebraise_gm_pull_g
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_FourthSide_gm_pull_g
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_46.hex_c7.Thm_GlobalTheory_SecTieEx_isoMaps_iff
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory.SecTransport GlobalTheory.SecTieEx
open GlobalTheory GlobalTheory.FramedCMPointCompare
variable {X X' Y : Scheme.{0}}
namespace GlobalTheory.FramedCMPointCompare
theorem _root_.solution {L : LB X} (hL : L.IsLB) {L' : LB X'} (g : X' ⟶ Y) (φ : Y ⟶ X)
    (wP : LB.Iso L' (L.pull (g ≫ φ))) (hw : wP.IsGen) (hL' : L'.IsLB) (th : LB.Sec L')
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1))) :
    (∃ (w : LB.Iso L' ((LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).pull g))
      (s' : LB.Sec ((LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).pull g)),
      w.IsGen ∧ PullSec g s s' ∧ IsoMaps w th s' ∧
      ∀ (a : (L.pull (g ≫ φ)).ι) (b : ((LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).pull g).ι)
        (i : L'.ι) (pt : X'), pt ∈ (L.pull (g ≫ φ)).U a →
        pt ∈ ((LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).pull g).U b → pt ∈ L'.U i →
        gm (𝟙 _) pt _ (wP.s (a, i)) = gm (g ≫ φ) pt _ (L.g (a ⟨⟩) (b ⟨⟩ 0)) * gm (𝟙 _) pt _ (w.s (b, i))) ↔
    ∃ s₁ : LB.Sec (L.pull (g ≫ φ)), IsoMaps wP th s₁ ∧
      ∀ j, ∃ h : (L.pull (g ≫ φ)).U j ≤
          g ⁻¹ᵁ (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).U (fun _ => j PUnit.unit),
        s₁.f j = (g.appLE _ _ h).hom (s.f (fun _ => j PUnit.unit)) := by
  let M : LB Y := LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)
  have mem : ∀ (j : Fin 1 → L.ι) (y : X'), g y ∈ M.U j → (g ≫ φ) y ∈ L.U (j 0) := fun j y hy =>
    LB.wchart_le L _ j 0 hy
  have le' : ∀ J : PUnit → Fin 1 → L.ι, (M.pull g).U J ≤ g ⁻¹ᵁ M.U (J PUnit.unit) := fun J y hy => mem_pull.1 hy
  constructor
  · rintro ⟨w, s', -, hp, hi, hc⟩
    refine ⟨secPullBack L g rfl s, fun J k => fn_ext fun y hy => ?_, fun j => ⟨chart_le_preimage' L g rfl j, rfl⟩⟩
    have hb : y ∈ (M.pull g).U (fun _ _ => J PUnit.unit) := mem_pull.2 (chart_le_preimage' L g rfl J hy.1)
    have e₁ := (isoMaps_iff _ _ _).1 hi _ (𝟙 X') y (fun _ _ => J PUnit.unit) k hb hy.2
    rw [hp _ (le' _)] at e₁
    replace e₁ := (gs_appLE g _ _ _ (𝟙 X') y hb _).symm.trans e₁
    have e₂ := hc J (fun _ _ => J PUnit.unit) k y hy.1 hb hy.2
    replace e₂ := e₂.trans ((congrArg (· * _) (gm_self hL (g ≫ φ) y (mem_pull.1 hy.1))).trans (_root_.one_mul _))
    refine (gs_res _ y inf_le_left hy _).trans ((gs_appLE g _ _ _ (𝟙 X') y hy.1 _).trans (e₁.trans (Eq.symm ?_)))
    exact (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans (congrArg Units.val e₂))
      (gs_res _ y _ hy _))
  · rintro ⟨s₁, hi, hs⟩
    have le : ∀ p : (PUnit → Fin 1 → L.ι) × L'.ι, (M.pull g).U p.1 ⊓ L'.U p.2 ≤
        (L.pull (g ≫ φ)).U (fun _ => p.1 PUnit.unit 0) ⊓ L'.U p.2 := fun p y hy =>
      ⟨mem_pull.2 (mem _ y (mem_pull.1 hy.1)), hy.2⟩
    let w' : LB.Iso L' (M.pull g) := ⟨fun p => res (le p) (wP.s (fun _ => p.1 PUnit.unit 0, p.2))⟩
    have hw' : ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (j : Fin 1 → L.ι) (k : L'.ι), g (r z) ∈ M.U j →
        r z ∈ L'.U k → gw w' r z j k = gw wP r z (j 0) k := fun Z r z j k hj hk =>
      gm_res r z (le (fun _ => j, k)) ⟨mem_pull.2 hj, hk⟩ _
    let s' : LB.Sec (M.pull g) :=
      ⟨fun J => (g.appLE _ _ (le' J)).hom (s.f (J PUnit.unit)), fun J J' => fn_ext fun y hy =>
        (gs_res _ y _ hy _).trans ((gs_appLE g _ _ _ (𝟙 _) y hy.1 _).trans
          ((gs_compat s (𝟙 X' ≫ g) y (le' J hy.1) (le' J' hy.2)).trans
            (Eq.symm ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·)
              ((gs_unit _ y _ hy _).trans (congrArg Units.val (gm_pull_g M g (𝟙 X') y J J' hy.1 hy.2)))
              ((gs_res _ y _ hy _).trans (gs_appLE g _ _ _ (𝟙 _) y hy.2 _)))))))⟩
    refine ⟨w', s', (isGen_iff w').2 fun Z r z j j' k k' hj hj' hk hk' => ?_, fun _ _ => rfl,
      (isoMaps_iff _ _ _).2 fun Z r z J k hJ hk => ?_, fun a b i pt ha hb hk => ?_⟩
    · have e : gm (r ≫ g) z _ (M.g j j') = gm (r ≫ g ≫ φ) z (L.U (j 0) ⊓ L.U (j' 0)) (L.g (j 0) (j' 0)) :=
        (gm_linComb L (K := Fin 1) (fun _ => φ) (fun _ => 1) (r ≫ g) z j j' hj hj').trans
          (by rw [Fin.prod_univ_one, zpow_one, Category.assoc])
      rw [hw' Z r z j k hj hk, hw' Z r z j' k' hj' hk', e]
      exact (isGen_iff wP).1 hw Z r z _ _ k k' (mem j _ hj) (mem j' _ hj') hk hk'
    · have hj := le' J hJ
      have h₁ : r z ∈ (L.pull (g ≫ φ)).U (fun _ => J PUnit.unit 0) := mem_pull.2 (mem _ _ hj)
      have e := (isoMaps_iff _ _ _).1 hi Z r z (fun _ => J PUnit.unit 0) k h₁ hk
      obtain ⟨h, hs⟩ := hs (fun _ => J PUnit.unit 0)
      rw [hs] at e
      replace e := (gs_appLE g _ _ _ r z h₁ _).symm.trans e
      rw [hw' Z r z _ k hj hk]
      refine (gs_appLE g _ _ _ r z hJ _).trans (Eq.trans ?_ e)
      obtain ⟨j, hj⟩ : ∃ j, J PUnit.unit = fun _ => j :=
        ⟨J PUnit.unit 0, funext fun a => congrArg (J PUnit.unit) (Subsingleton.elim _ _)⟩
      rw [hj]
    · have e := (isGen_iff wP).1 hw _ (𝟙 X') pt (a ⟨⟩) (b ⟨⟩ 0) i i (mem_pull.1 ha) (mem _ _ (le' b hb)) hk hk
      rw [gm_self hL' (𝟙 X') pt hk, inv_one, _root_.mul_one, ← hw' _ (𝟙 X') pt (b ⟨⟩) i (le' b hb) hk] at e
      exact e
end GlobalTheory.FramedCMPointCompare
