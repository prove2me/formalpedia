-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FibGr.ev_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:05:40.774972+00:00
-- url     : https://prove2.me/submissions/914b92be-2c41-4334-88d0-1f2a6cc62828

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
import Definitions.hex_44.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfLift
import Definitions.hex_23.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCechCohomologyFinite
import Definitions.hex_51.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverCupActionBasis
import Definitions.hex_15.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableCoverCechVanishing
import Definitions.hex_34.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherian
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_90.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobSerre
import Definitions.hex_55.hex_d8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
import Definitions.hex_cc.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PreimageMono
import Theorems.hex_6c.hex_3f.Thm_GlobalTheory_CompanionTheory_FibGr_bar_mk
import Theorems.hex_8b.hex_3b.Thm_GlobalTheory_CompanionTheory_FibGr_aff_pre
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_f2.hex_d1.Thm_CrystallineSemistableComparison_B_P_fib
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_CompanionTheory_ChartAlg_eq_specMap
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_specMap
import Theorems.hex_d1.hex_68.Thm_GlobalTheory_CompanionTheory_ChartAlg_fromSpec_comp
import Theorems.hex_fd.hex_7a.Thm_GlobalTheory_CompanionTheory_ChartAlg_top_le_fromSpec
import Theorems.hex_18.hex_01.Thm_GlobalTheory_CompanionTheory_CosieveBC_hom_ext
import Theorems.hex_f5.hex_ce.Thm_GlobalTheory_CompanionTheory_FibGr_ev_str
import Theorems.hex_aa.hex_b4.Thm_GlobalTheory_CompanionTheory_FibGr_fib_fst
import Theorems.hex_31.hex_76.Thm_GlobalTheory_CompanionTheory_GrForm_ev_str
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_33.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_hom_ext
import Theorems.hex_ce.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_hom_ext
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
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
attribute [local simp] GlobalTheory.SheafLES.map_id



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FibGr
open GlobalTheory.CompanionTheory.ChartAlg (fromSpec_comp top_le_fromSpec eq_specMap evalAt_specMap)
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (hI : I = ⊥) {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {γ : DividedPowers I} {p : ℕ}
namespace GlobalTheory.CompanionTheory.FibGr
theorem _root_.solution {V : X.Opens} {d : ℕ} (c : Chart γ p q κ V d) (hV : IsAffineOpen V) :
    Function.Bijective (ev (fib hI q κ γ p) c.D (inY_of_inU hI c.inV)) := by
  have hW := aff_pre (q := q) (κ := κ) hI hV
  let qY := qF hI q κ
  let j := jF hI q κ
  let W := j ⁻¹ᵁ V
  let ψ : R ⧸ I →+* Γ(XF hI q κ, W) := (strV qY W).comp (bar hI).toRingHom
  have hy2 : (hW.fromSpec ≫ j) ≫ q = Spec.map (CommRingCat.ofHom (ψ.comp κ)) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, fromSpec_comp, ← Spec.map_comp]
    rfl
  let y : PtOver X q κ Γ(XF hI q κ, W) := ⟨(ψ, hW.fromSpec ≫ j), hy2⟩
  have hyV : ⊤ ≤ y.1.2 ⁻¹ᵁ V := top_le_fromSpec hW
  obtain ⟨φ, hφ, -⟩ := c.rep Γ(XF hI q κ, W) y hyV
  set e := ev (fib hI q κ γ p) c.D (inY_of_inU hI c.inV) with he
  have c1 : Spec.map (CommRingCat.ofHom e) ≫ hW.fromSpec = (fib hI q κ γ p).pt c.D :=
    eq_specMap hW _ (inY_of_inU hI c.inV)
  have hφ1 : φ.comp (show PtOver X q κ (c.D.B ⧸ c.D.J) from c.D.y).1.1 = ψ := congrArg (fun z => z.1.1) hφ
  have hφ2 : Spec.map (CommRingCat.ofHom φ) ≫ pt c.D = hW.fromSpec ≫ j := congrArg (fun z => z.1.2) hφ

  have hA : e.comp φ = RingHom.id _ := by
    obtain ⟨φ₀, -, hu⟩ := c.rep (CommRingCat.of (c.D.B ⧸ c.D.J)) c.D.y c.inV
    have h1 : (ptFun X q κ).map (CommRingCat.ofHom (e.comp φ)) c.D.y = c.D.y := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change (e.comp φ).comp (show PtOver X q κ (c.D.B ⧸ c.D.J) from c.D.y).1.1 = _
        rw [RingHom.comp_assoc, hφ1]
        refine RingHom.ext fun x => ?_
        have e1 : e (strV qY W (bar hI x)) = Ideal.Quotient.mk c.D.J (c.D.i (bar hI x)) := ev_str _ _ _ _
        have e2 := c.D.w (bar hI x)
        rw [mk_bar] at e2
        exact e1.trans e2.symm
      · change Spec.map (CommRingCat.ofHom (e.comp φ)) ≫ pt c.D = pt c.D
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hφ2, ← Category.assoc, c1]
        exact fib_fst hI c.D
    have h2 : (ptFun X q κ).map (CommRingCat.ofHom (RingHom.id _)) c.D.y = c.D.y := by
      refine Subtype.ext (Prod.ext (RingHom.ext fun _ => rfl) ?_)
      change Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ pt c.D = pt c.D
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    exact (hu _ h1).trans (hu _ h2).symm
  have hB : φ.comp e = RingHom.id _ := by
    have hm : φ.comp ((Ideal.Quotient.mk c.D.J).comp c.D.i) = strV qY W := by
      refine RingHom.ext fun r => ?_
      have e2 := c.D.w r
      have e3 := RingHom.congr_fun hφ1 (Ideal.Quotient.mk I r)
      change φ (Ideal.Quotient.mk c.D.J (c.D.i r)) = _
      rw [← e2]
      refine e3.trans ?_
      change strV qY W (bar hI _) = _
      rw [bar_mk]
    have key : Spec.map (CommRingCat.ofHom (φ.comp e)) ≫ hW.fromSpec = hW.fromSpec := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, c1]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, fib_fst]
        exact hφ2
      · rw [Category.assoc, (fib hI q κ γ p).str, ← Spec.map_comp, fromSpec_comp, ← CommRingCat.ofHom_comp, hm]
    have k2 : hW.fromSpec = Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ hW.fromSpec := by
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    exact (evalAt_specMap hW (φ.comp e) hW.fromSpec key.symm (top_le_fromSpec hW)).symm.trans
      (evalAt_specMap hW (RingHom.id _) hW.fromSpec k2 (top_le_fromSpec hW))
  exact Function.bijective_iff_has_inverse.2 ⟨φ, fun x => RingHom.congr_fun hB x, fun x => RingHom.congr_fun hA x⟩
end GlobalTheory.CompanionTheory.FibGr
