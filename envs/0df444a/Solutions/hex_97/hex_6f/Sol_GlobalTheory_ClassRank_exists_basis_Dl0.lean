-- Prove2me | solution 1 for GlobalTheory.ClassRank.exists_basis_Dl0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:15.91849+00:00
-- url     : https://prove2.me/submissions/da13c8df-52de-436c-ac32-8175e9b2541d

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Theorems.hex_ce.hex_a7.Thm_GlobalTheory_ClassRank_span_map_weyl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_cf.hex_5c.Thm_Formalism_L2_G_Cmp_dw_eq
import Theorems.hex_cb.hex_2e.Thm_Formalism_L2_G_Model_rowAct_inv_left
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_G_Model_rowAct_inv_right
import Theorems.hex_d6.hex_b3.Thm_Formalism_L2_G_Model_toNat_antitone
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_fe.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_LemB_finrank_weylZ
import Theorems.hex_1b.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_basis_lin_indep_field
import Theorems.hex_48.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_homogeneous_basis
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
noncomputable section
open GlobalTheory GlobalTheory.ClassRank
namespace GlobalTheory.ClassRank
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] [CharZero Kf]
    (hinj : Function.Injective (algebraMap O Kf)) (m : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (Λ : Submodule O (Fin (m + 1) → Kf)) (hΛ : IsLattice O Λ) :
    ∃ B : Fin (Nat.card (ssIdx (m + 1) (m + 1) (nuOf lam))) → MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf,
      LinearIndependent Kf B ∧ Submodule.span O (Set.range B) = Dl0 O m lam Λ := by
  obtain ⟨g, hg, rfl⟩ := hΛ
  have hν : Antitone (nuOf lam) := toNat_antitone lam hlam
  obtain ⟨ι, hι, b0, -⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_homogeneous_basis (le_refl (m + 1)) (nuOf lam) hν
  have hcard : Fintype.card ι = Nat.card (ssIdx (m + 1) (m + 1) (nuOf lam)) := by
    rw [← Module.finrank_eq_card_basis b0, Formalism.L2.GlobalTheoryTheory.LemB.finrank_weylZ _ hν]
  let b := b0.reindex (Fintype.equivFinOfCardEq hcard)
  have hli := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_basis_lin_indep_field (le_refl (m + 1)) (nuOf lam) hν Kf b
  have hd : g.det ^ (-(lam (Fin.last m))) ≠ 0 := zpow_ne_zero _ hg.ne_zero
  let φ : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf →ₗ[Kf] MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf :=
    (g.det ^ (-(lam (Fin.last m)))) • (rowAct Kf (n := m + 1) g⁻¹).toLinearMap
  have hφ : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : rowAct Kf g⁻¹ x = 0 := (smul_eq_zero.1 hx).resolve_left hd
    rw [← rowAct_inv_right Kf _ _ g hg x, h1, map_zero]
  refine ⟨_, hli.map' φ hφ, ?_⟩
  rw [Formalism.L2.G.Cmp.dw_eq hinj m lam hlam g hg]
  have e1 : deltaL O Kf (m + 1) (nuOf lam) g =
      ((weyl O (m + 1) (m + 1) le_rfl (nuOf lam)).map (mapAlgHom (Algebra.ofId O Kf)).toLinearMap).map
        ((rowAct Kf (n := m + 1) g⁻¹).toLinearMap.restrictScalars O) := by
    ext x
    constructor
    · intro hx
      exact ⟨_, Submodule.mem_comap.1 hx, rowAct_inv_left Kf _ _ g hg x⟩
    · rintro ⟨y, hy, hyx⟩
      have h1 : rowAct Kf g⁻¹ y = x := hyx
      have h2 : rowAct Kf g x = y := by rw [← h1, rowAct_inv_right Kf _ _ g hg]
      refine Submodule.mem_comap.2 ?_
      rw [LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, h2]
      exact hy
  rw [deltaLTw, e1, ← span_map_weyl O (m + 1) (nuOf lam) b, Submodule.map_span, Submodule.map_span, Submodule.map_span,
    ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
  congr 2
  funext i
  show (g.det ^ (-(lam (Fin.last m)))) • rowAct Kf (n := m + 1) g⁻¹ (map (Int.castRingHom Kf) (b i).1) =
    (g.det ^ (-(lam (Fin.last m)))) • rowAct Kf (n := m + 1) g⁻¹
      (map (algebraMap O Kf) (map (Int.castRingHom O) (b i).1))
  rw [map_map, Subsingleton.elim ((algebraMap O Kf).comp (Int.castRingHom O)) (Int.castRingHom Kf)]
end GlobalTheory.ClassRank
