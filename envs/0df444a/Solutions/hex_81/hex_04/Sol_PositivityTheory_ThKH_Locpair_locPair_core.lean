-- Prove2me | solution 1 for PositivityTheory.ThKH.Locpair.locPair_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:14:50.263314+00:00
-- url     : https://prove2.me/submissions/a77578e5-a33f-47a9-a504-b9b8fa616984

import Definitions.hex_fb.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairRep
import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Theorems.hex_65.hex_cc.Thm_PositivityTheory_ThKH_Locpair_acts_rho
import Theorems.hex_9a.hex_dd.Thm_PositivityTheory_ThKH_Locpair_mul_lift_away
import Theorems.hex_e8.hex_6f.Thm_PositivityTheory_ThKH_Locpair_lift_mul_away
import Theorems.hex_84.hex_ed.Thm_P2M_PositivityTheory_ThKH_Locpair_exists_locOm__91640f8bd2ed
import Theorems.hex_14.hex_da.Thm_PositivityTheory_ThKH_Locpair_weilB_loc
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_b7.hex_00.Thm_GlobalTheory_WeilM_IsUWeilPair_isWeilPair
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fc.hex_c0.Thm_PositivityTheory_ThKH_Locpair_at_liftM
import Theorems.hex_48.hex_49.Thm_PositivityTheory_ThKH_Locpair_exists_liftU
import Theorems.hex_54.hex_92.Thm_PositivityTheory_ThKH_Locpair_exists_locD
import Theorems.hex_ff.hex_d1.Thm_PositivityTheory_ThKH_Locpair_isLocChar
import Theorems.hex_e3.hex_aa.Thm_PositivityTheory_ThKH_Locrep_eq_of_acts
import Theorems.hex_97.hex_1e.Thm_PositivityTheory_ThKH_Locrep_exists_base
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {α β κ ν : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] [Fintype ν] [DecidableEq ν]
  {ψ : AddChar (AF F) ℂ} {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {JAv : Matrix α α (Ev E v)}
  {JBv : Matrix β β (Ev E v)} {co : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ}
  {dv : Darboux (symp (R := Fv F v) (cV σ v) (-1) JAv JBv) κ}
variable [LocallyCompactSpace (Fv F v)] {om : UG (cA σ) JB →* Module.End ℂ ((κ → AF F) → ℂ)}
  {omv : UG (cV σ v) JBv →* Module.End ℂ ((κ → Fv F v) → ℂ)}
namespace PositivityTheory.ThKH.Locpair
theorem _root_.solution {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {om : Rep σ X W} {χX χW : Chr F E}
    (hψ : IsStd ψ) (hw : M.IsWeil ψ χX χW om) :
    ∃ dv omv, IsLocD M.co dv ∧ IsLocOm v (om.comp ((liftU (comp_incM X.J)).prodMap (liftU (comp_incM W.J)))) omv ∧
      IsLocOm v ((om.comp (MonoidHom.inr _ _)).comp (liftU (comp_incM W.J))) (omv.comp (MonoidHom.inr _ _)) ∧
      IsLocOm v ((om.comp (MonoidHom.inl _ _)).comp (liftU (comp_incM X.J))) (omv.comp (MonoidHom.inl _ _)) ∧
      IsLocPair M ψ χX χW om v (GlobalTheory.VacAny.psiV ψ v) dv (locChr v χX) (locChr v χW) omv := by
  have hA := comp_incM (F := F) (v := v) X.J
  have hB := comp_incM (F := F) (v := v) W.J
  obtain ⟨dv, hd⟩ := exists_locD hA hB M.co
  obtain ⟨omv, ho⟩ := exists_locOm' (v := v) hψ (IsUWeilPair.isUSplitting hw).toIsSplitting
    ((liftU hA).prodMap (liftU hB)) fun g u hu => by
      change liftM E v _ _ * u * (liftM E v _ _)ᵀ = u
      rw [lift_mul_away hu, mul_lift_away hu]
  obtain ⟨w1, d', hd', w2⟩ := IsUWeilPair.isWeilPair hw
  obtain ⟨dv', hdv'⟩ := exists_locD hB hA d'
  have o1 : IsLocOm v ((om.comp (MonoidHom.inr _ _)).comp (liftU hB)) (omv.comp (MonoidHom.inr _ _)) :=
    ho.comp _ fun g => congrArg om (Prod.ext (map_one (liftU hA)).symm rfl)
  have o2 : IsLocOm v ((om.comp (MonoidHom.inl _ _)).comp (liftU hA)) (omv.comp (MonoidHom.inl _ _)) :=
    ho.comp _ fun g => congrArg om (Prod.ext rfl (map_one (liftU hB)).symm)
  refine ⟨dv, omv, hd, ho, o1, o2, fun _ => rfl, isLocChar v _, isLocChar v _,
    ⟨weilB_loc hψ hA hB hd o1 w1, dv', fun x => ?_, weilB_loc hψ hB hA hdv' o2 w2⟩,
    fun u hu φ _ => acts_rho hd _ hu φ, fun g => ⟨liftU hA g, at_liftM v _, comp_liftM v _⟩,
    fun g => ⟨liftU hB g, at_liftM v _, comp_liftM v _⟩, fun g hg h hh => ?_⟩
  · rw [← comp_up v x, ← Matrix.transpose_map, hdv', hd, hd']
  · obtain ⟨gv, rfl⟩ := exists_liftU hA g hg
    obtain ⟨hv, rfl⟩ := exists_liftU hB h hh
    obtain ⟨r₀, x₀, h₀, h₁⟩ := exists_base (Fin n × Fin d) v
    refine ⟨gv, hv, comp_liftM v _, comp_liftM v _, fun φ hφ φ₁ => ⟨fun A => ?_, fun e => e ▸ (ho (gv, hv) φ hφ).2⟩⟩
    exact (eq_of_acts v h₁ (h₀ φ hφ) A).trans (eq_of_acts v h₁ (h₀ φ hφ) (ho (gv, hv) φ hφ).2).symm
end PositivityTheory.ThKH.Locpair
