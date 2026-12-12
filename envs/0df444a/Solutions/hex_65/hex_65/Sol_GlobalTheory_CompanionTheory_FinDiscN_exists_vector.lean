-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDiscN.exists_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:25:53.86105+00:00
-- url     : https://prove2.me/submissions/0b980dcc-c74b-4cec-ad48-faab275e4892

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_2d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscreteSpectrum
import Theorems.hex_5f.hex_01.Thm_GlobalTheory_CompanionTheory_FinDiscN_exists_finset_of_isOpen
import Theorems.hex_6a.hex_fb.Thm_GlobalTheory_CompanionTheory_FinDiscN_exists_fixed_step
import Theorems.hex_14.hex_07.Thm_GlobalTheory_CompanionTheory_FinDiscN_mem_adLevel
import Theorems.hex_6d.hex_c8.Thm_GlobalTheory_CompanionTheory_FinDiscN_isCompact_locLevel
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_4a.hex_56.Thm_GlobalTheory_CNorm_mem_fix
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_71.hex_63.Thm_GlobalTheory_CuspRep_LocEx_map_pLoc_inv_mul
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_CuspRep_LocEx_mem_fix
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_CuspRep_pLoc_locGL_of_ne
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_2d.hex_b0.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_isIrreducible_iff
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_aa.hex_96.Thm_GroundTheory_Automorphic_UnitaryRep_isIrreducible_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs
open GlobalTheory.CuspRep.LocEx GlobalTheory.DiscLocEx GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GlobalTheory.CompanionTheory.FinDiscN
theorem _root_.solution {Kf : ∀ w : HeightOneSpectrum (𝓞 E), Subgroup (GL (Fin N) (w.adicCompletion E))}
    (hK : PositivityTheory.Rg.BcB.F.F5.IsLevel Kf) {W : Submodule ℂ (Kinf E N → ℂ)} {V : Submodule ℂ (Sm E N)}
    (hV : IsDiscrete V) {σ' : ∀ w : HeightOneSpectrum (𝓞 E), SmIrr (GL (Fin N) (w.adicCompletion E))}
    (hloc : ∀ w, IsLocCompGL V w (σ' w)) (hsph : ∀ w, GlobalTheory.LGrp.IsSpherical (σ' w).ρ (Kf w))
    (hty : PositivityTheory.Rg.BcB.F.F5.HasKType W V) :
    ∃ ψ ∈ V, ψ ≠ 0 ∧ TypeW W ψ ∧ ∀ k ∈ adLevel Kf, finRep E N k ψ = ψ := by
  classical

  have hloc0 : ∀ w, ∃ x : V, x ≠ 0 ∧ x ∈ fixed (locRepD hV.stable w) (locLevel Kf w) := by
    intro w
    obtain ⟨f, hf0, hf1, hf⟩ := hloc w
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (hsph w)
    have hinj : Function.Injective f := by
      have hker : LinearMap.ker f = ⊥ := by
        rcases ((isIrreducible_iff (σ' w).ρ).1 (σ' w).irred).2 (LinearMap.ker f) (fun g u hu => by
          rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.1 hu, map_zero]) with h | h
        · exact h
        · exact absurd (LinearMap.ker_eq_top.1 h) hf0
      exact LinearMap.ker_eq_bot.1 hker
    refine ⟨⟨f v, hf1 v⟩, fun e => hv0 (hinj ((congrArg Subtype.val e).trans (map_zero f).symm)), mem_fix.2 fun k hk => ?_⟩
    exact Subtype.ext ((hf k v).symm.trans (congrArg f (mem_fix.1 hv k hk.2)))
  obtain ⟨φ, hφV, hφ0, hφt⟩ := hty

  let L : Subgroup (GL (Fin N) (Af E)) := stab (finRep E N) φ
  have hLo : IsOpen (L : Set (GL (Fin N) (Af E))) := (hV.aut φ hφV).level
  obtain ⟨T, hT⟩ := exists_finset_of_isOpen (L : Set (GL (Fin N) (Af E))) hLo L.one_mem

  have key : ∀ S : Finset (HeightOneSpectrum (𝓞 E)), ∃ ψ ∈ V, ψ ≠ 0 ∧ TypeW W ψ ∧
      (∀ k ∈ L, (∀ u ∈ S, GeneralLinearGroup.map (pLoc E u) k = 1) → finRep E N k ψ = ψ) ∧
      ∀ u ∈ S, ∀ g ∈ locLevel Kf u, finRep E N (locGL E N u g) ψ = ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨φ, hφV, hφ0, hφt, fun k hk _ => hk, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    | insert w S hw ih =>
      obtain ⟨ψ, hψV, hψ0, hψt, hψ1, hψ2⟩ := ih
      obtain ⟨x, hx0, hx⟩ := hloc0 w
      obtain ⟨ψ', h1, h2, h3, h4, h5⟩ := exists_fixed_step hV W w (isCompact_locLevel hK w) hx0 hx
        ({k | k ∈ L ∧ ∀ u ∈ insert w S, GeneralLinearGroup.map (pLoc E u) k = 1} ∪
          {c | ∃ u ∈ S, ∃ g ∈ locLevel Kf u, c = locGL E N u g}) (by
          rintro c (⟨-, hc⟩ | ⟨u, hu, g, -, rfl⟩)
          · exact hc w (Finset.mem_insert_self w S)
          · exact pLoc_locGL_of_ne (by rintro rfl; exact hw hu) g) hψV hψ0 hψt (by
          rintro c (⟨hc1, hc2⟩ | ⟨u, hu, g, hg, rfl⟩)
          · exact hψ1 c hc1 fun u hu => hc2 u (Finset.mem_insert_of_mem hu)
          · exact hψ2 u hu g hg)
      refine ⟨ψ', h1, h2, h3, fun k hk hk' => h4 k (Or.inl ⟨hk, hk'⟩), fun u hu g hg => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact h5 g hg
      · exact h4 _ (Or.inr ⟨u, hu, g, hg, rfl⟩)
  obtain ⟨ψ, hψV, hψ0, hψt, hψ1, hψ2⟩ := key T
  refine ⟨ψ, hψV, hψ0, hψt, ?_⟩
  have hall : ∀ S : Finset (HeightOneSpectrum (𝓞 E)), S ⊆ T → ∀ k ∈ adLevel Kf,
      (∀ u ∈ T, u ∉ S → GeneralLinearGroup.map (pLoc E u) k = 1) → finRep E N k ψ = ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ k hk h1
      have h2 : ∀ u ∈ T, GeneralLinearGroup.map (pLoc E u) k = 1 := fun u hu => h1 u hu (Finset.notMem_empty u)
      exact hψ1 k (hT k (fun v => (mem_adLevel.1 hk v).1) h2) h2
    | insert w S hw ih =>
      intro hS k hk h1
      obtain ⟨g, hg⟩ : ∃ g, g = GeneralLinearGroup.map (pLoc E w) k := ⟨_, rfl⟩
      have hgl : g ∈ locLevel Kf w := hg ▸ mem_adLevel.1 hk w
      have hk1 : (locGL E N w g)⁻¹ * k ∈ adLevel Kf := mem_adLevel.2 fun v => by
        by_cases hv : v = w
        · subst hv
          rw [hg, map_pLoc_inv_mul]
          exact one_mem _
        · rw [map_mul, map_inv, pLoc_locGL_of_ne hv, inv_one, one_mul]
          exact mem_adLevel.1 hk v
      have h2 := ih (fun u hu => hS (Finset.mem_insert_of_mem hu)) _ hk1 fun u hu huS => by
        by_cases huw : u = w
        · subst huw
          rw [hg, map_pLoc_inv_mul]
        · rw [map_mul, map_inv, pLoc_locGL_of_ne huw, inv_one, one_mul]
          exact h1 u hu fun h => huS ((Finset.mem_insert.1 h).resolve_left huw)
      have h3 : k = locGL E N w g * ((locGL E N w g)⁻¹ * k) := (mul_inv_cancel_left _ _).symm
      rw [h3, map_mul, Module.End.mul_apply, h2]
      exact hψ2 w (hS (Finset.mem_insert_self w S)) g hgl
  exact fun k hk => hall T subset_rfl k hk fun u hu hu' => absurd hu hu'
end GlobalTheory.CompanionTheory.FinDiscN
