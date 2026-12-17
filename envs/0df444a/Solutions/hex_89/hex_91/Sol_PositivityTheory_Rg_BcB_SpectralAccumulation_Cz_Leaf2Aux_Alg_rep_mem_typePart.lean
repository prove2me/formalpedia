-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.rep_mem_typePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:25:14.514648+00:00
-- url     : https://prove2.me/submissions/df00a485-f231-49be-90ea-c1c6d42530d5

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_f5.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_CptRepMemTypePart
import Theorems.hex_37.hex_ab.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_rep_unique
import Theorems.hex_fb.hex_eb.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_exists_rep
import Theorems.hex_04.hex_cf.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Alg_rep_rt
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_94.hex_09.Thm_GlobalTheory_FockEmbExp_smul_mem
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a1.hex_b5.Thm_GlobalTheory_InducedPBW_exists_rep
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ed.hex_2e.Thm_GlobalTheory_LevelTypeProj_span_eval_eq_top
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_f1.hex_a0.Thm_GlobalTheory_OscGauss_exists_rep
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7e.hex_c4.Thm_GlobalTheory_TotalFamilyRep_exists_rep
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_5f.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_proj
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
open NumberField MeasureTheory ComplexConjugate
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth GlobalTheory.LevelTypeProj GlobalTheory.PRep
  GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable [(Measure.haar : Measure (GA E N)).IsMulRightInvariant] {W : Submodule ℂ (Sm E N)}
  (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) (Measure.haar : Measure (GA E N)) φ.1)
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
theorem _root_.solution (h1 : PairLin) (h2 : PairRt) (hinj : ∀ x ∈ W, cls h x = 0 → x = 0) (hW : IsStable W)
    (hWQ : ∀ s ∈ W, GrowQ s.1) {U : Submodule ℂ (Sm E N)} (hU : IsStable U) (hUP : ∀ χ ∈ U, GrowP χ.1)
    {χ : Sm E N} (hχ : χ ∈ U) [FiniteDimensional ℂ (orbSpan χ)] {L : Subgroup (GL (Fin N) (Af E))} {Y : Type}
    [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ (Kinf E N) Y} (hχT : χ ∈ typePart L ρ)
    (S : Submodule ℂ (Sm E N)) [FiniteDimensional ℂ S] (hSW : S ≤ W)
    (hSL : ∀ l ∈ L, ∀ s ∈ S, finRep E N l s ∈ S) (hSK : ∀ k, ∀ s ∈ S, cptRep E N k s ∈ S) {p : Sm E N}
    (hp : p ∈ S) (hrep : ∀ s ∈ S, pr χ.1 s.1 = inner ℂ (cls h s) (cls h p)) : p ∈ typePart L ρ := by
  have hSl : ∀ s ∈ S, ∀ γ ∈ latticeGL E N, ∀ y, s.1 (γ * y) = s.1 y := fun s hs => (hWQ s (hSW hs)).2.1
  have hex : ∀ χ' ∈ U, ∃ a ∈ S, ∀ s ∈ S, pr χ'.1 s.1 = inner ℂ (cls h s) (cls h a) := fun χ' hχ' =>
    exists_rep h hinj S hSW (fun s => pr χ'.1 s.1)
      (fun x hx y hy => ((h1 E N).2 χ'.1 x.1 y.1 1 (hUP χ' hχ') (hWQ x (hSW hx)) (hWQ y (hSW hy))).1)
      (fun c x hx => ((h1 E N).2 χ'.1 x.1 x.1 c (hUP χ' hχ') (hWQ x (hSW hx)) (hWQ x (hSW hx))).2)
  refine ⟨fun l hl => ?_, fun x => ?_⟩
  · have hg : ∀ φ ∈ W, rt E N (finGL E N l) φ ∈ W := fun φ hφ => hW (.fin l) φ hφ
    have hg' : ∀ φ ∈ W, rt E N (finGL E N l)⁻¹ φ ∈ W := fun φ hφ => by
      rw [← map_inv]; exact hW (.fin l⁻¹) φ hφ
    have hS' : ∀ s ∈ S, rt E N (finGL E N l)⁻¹ s ∈ S := fun s hs => by
      rw [← map_inv]; exact hSL l⁻¹ (L.inv_mem hl) s hs
    have ht := rep_rt h h2 hg hg' hSW hS' (hUP χ hχ).2.1 hSl (hSW hp) hrep
    refine rep_unique h hinj hSW (hSL l hl p hp) hp fun s hs => ?_
    have e : rt E N (finGL E N l) χ = χ := hχT.1 l hl
    have e2 := ht s hs
    rw [e] at e2
    rw [← hrep s hs, e2]
    rfl
  · let O := orbSpan χ
    have hOU : O ≤ U := Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hU (.cpt k) χ hχ)
    choose! Q hQS hQ using hex
    let Φ : O →ₗ[ℂ] Sm E N :=
      { toFun := fun χ' => Q χ'.1
        map_add' := fun a b => by
          refine rep_unique h hinj hSW (hQS _ (hOU (a + b).2))
            (S.add_mem (hQS _ (hOU a.2)) (hQS _ (hOU b.2))) fun s hs => ?_
          rw [← hQ (a + b : O).1 (hOU (a + b).2) s hs, cls_add h (hSW (hQS _ (hOU a.2))) (hSW (hQS _ (hOU b.2))),
            inner_add_right, ← hQ _ (hOU a.2) s hs, ← hQ _ (hOU b.2) s hs]
          exact ((h1 E N).1 a.1.1 b.1.1 s.1 1 (hUP _ (hOU a.2)) (hUP _ (hOU b.2)) (hWQ s (hSW hs))).1
        map_smul' := fun c a => by
          refine rep_unique h hinj hSW (hQS _ (hOU (c • a).2)) (S.smul_mem c (hQS _ (hOU a.2)))
            fun s hs => ?_
          rw [← hQ (c • a : O).1 (hOU (c • a).2) s hs, RingHom.id_apply, cls_smul h c (hSW (hQS _ (hOU a.2))),
            inner_smul_right, ← hQ _ (hOU a.2) s hs]
          exact ((h1 E N).1 a.1.1 a.1.1 s.1 c (hUP _ (hOU a.2)) (hUP _ (hOU a.2)) (hWQ s (hSW hs))).2 }
    have hΦ : ∀ k, cptRep E N k p = Φ ⟨cptRep E N k χ, Submodule.subset_span ⟨k, rfl⟩⟩ := fun k => by
      have hg : ∀ φ ∈ W, rt E N (infGL E N (Unitary.toUnits k)) φ ∈ W := fun φ hφ => hW (.cpt k) φ hφ
      have hg' : ∀ φ ∈ W, rt E N (infGL E N (Unitary.toUnits k))⁻¹ φ ∈ W := fun φ hφ => by
        rw [← map_inv, ← map_inv]; exact hW (.cpt k⁻¹) φ hφ
      have hS' : ∀ s ∈ S, rt E N (infGL E N (Unitary.toUnits k))⁻¹ s ∈ S := fun s hs => by
        rw [← map_inv, ← map_inv]; exact hSK k⁻¹ s hs
      have ht := rep_rt h h2 hg hg' hSW hS' (hUP χ hχ).2.1 hSl (hSW hp) hrep
      have hkU : cptRep E N k χ ∈ U := hU (.cpt k) χ hχ
      refine rep_unique h hinj hSW (hSK k p hp) (hQS _ hkU) fun s hs => ?_
      show _ = inner ℂ (cls h s) (cls h (Q (cptRep E N k χ)))
      rw [← hQ _ hkU s hs]
      exact (ht s hs).symm
    let Λ : Module.Dual ℂ O →ₗ[ℂ] (Kinf E N → ℂ) :=
      { toFun := fun ℓ k => ℓ ⟨cptRep E N k χ, Submodule.subset_span ⟨k, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ev : GA E N → Module.Dual ℂ O := fun y => (LinearMap.proj y).comp ((Sm E N).subtype.comp O.subtype)
    have htop := span_eval_eq_top ev fun w hw => Subtype.ext (Subtype.ext (funext hw))
    have hle : Submodule.span ℂ (Set.range ev) ≤ (GlobalTheory.Published.AutFin.coeffSpan ρ).comap Λ :=
      Submodule.span_le.2 (by rintro _ ⟨y, rfl⟩; exact hχT.2 y)
    let ℓ : Module.Dual ℂ O := (LinearMap.proj x).comp ((Sm E N).subtype.comp Φ)
    have hℓ : Λ ℓ ∈ GlobalTheory.Published.AutFin.coeffSpan ρ := hle (htop ▸ Submodule.mem_top)
    convert hℓ using 1
    funext k
    rw [hΦ k]
    rfl
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
