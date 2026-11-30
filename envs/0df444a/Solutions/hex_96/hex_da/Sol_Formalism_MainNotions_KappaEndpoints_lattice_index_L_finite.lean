-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.lattice_index_L_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:37:04.112215+00:00
-- url     : https://prove2.me/submissions/92469cb3-d09b-458f-abdb-ef62d7cd8051

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_81.hex_ba.Thm_Formalism_MainNotions_KappaEndpoints_I_le_Q
import Theorems.hex_c8.hex_b8.Thm_Formalism_MainNotions_KappaEndpoints_Q_le_orth_X
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_c8.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_inf
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le
import Theorems.hex_7a.hex_99.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_pos
import Theorems.hex_69.hex_a4.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_idx_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) (F : LFlag S r T) (F' : LFlag S r T')
    (hQX : t3Q F F' ⊓ Xsp F ≤ Isp F.fl F'.fl) (hXQ : orth S (Xsp F) ≤ t3Q F F' ⊔ Xsp F) :
    idx S (t3L Λ F F') (lamOneLattice Λ F F') ≠ 0 := by
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl (Isp F.fl F'.fl)
  set C : Submodule E S.V := C0 ⊓ t3Q F F' with hC
  have hIQ := I_le_Q F F'
  have hCQ : t3Q F F' ≤ C ⊔ Isp F.fl F'.fl := by
    intro q hq
    have hq' : q ∈ Isp F.fl F'.fl ⊔ C0 := by rw [hC0.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨i, hi, c0, hc0, rfl⟩ := Submodule.mem_sup.1 hq'
    have hc0Q : c0 ∈ t3Q F F' := by
      have e : c0 = (i + c0) - i := by abel
      rw [e]; exact Submodule.sub_mem _ hq (hIQ hi)
    rw [add_comm]
    exact Submodule.add_mem_sup ⟨hc0, hc0Q⟩ hi
  have hCX : C ⊓ Xsp F = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨h1, h2⟩, h3⟩
    exact (Submodule.disjoint_def.1 hC0.disjoint x (hQX ⟨h2, h3⟩) h1) ▸ Submodule.zero_mem _
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl (C ⊔ Xsp F)
  have hCK : IsCompl C (Xsp F ⊔ N) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx2
      obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 hx2
      have hn0 : n = 0 := by
        refine Submodule.disjoint_def.1 hN.disjoint n ?_ hn
        have e : n = (a + n) - a := by abel
        rw [e]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right ha)
      rw [hn0, add_zero] at hx ⊢
      have : a ∈ C ⊓ Xsp F := ⟨hx, ha⟩
      rw [hCX] at this
      exact (Submodule.mem_bot E).1 this
    · rw [codisjoint_iff, ← sup_assoc, hN.sup_eq_top]
  let p : S.V →ₗ[E] S.V := C.subtype ∘ₗ C.projectionOnto (Xsp F ⊔ N) hCK
  have hp1 : ∀ c ∈ C, p c = c := fun c hc =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hCK ⟨c, hc⟩)
  have hp2 : ∀ x ∈ Xsp F, p x = 0 := fun x hx =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_right hCK (Submodule.mem_sup_left hx))
  have key : ∀ l ∈ orth S (Xsp F), p l ∈ C ∧ l - p l ∈ Xsp F := by
    intro l hl
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.1 (hXQ hl)
    obtain ⟨c, hc, i, hi, rfl⟩ := Submodule.mem_sup.1 (hCQ hq)
    have e : p (c + i + x) = c := by rw [map_add, map_add, hp1 c hc, hp2 i hi.1, hp2 x hx, add_zero, add_zero]
    rw [e]
    refine ⟨hc, ?_⟩
    have e2 : c + i + x - c = i + x := by abel
    rw [e2]
    exact Submodule.add_mem _ hi.1 hx
  set A : Submodule (𝓞 E) S.V := (Lrep Λ F).map (p.restrictScalars (𝓞 E)) with hA
  have hAfg : A.FG := (g_fg_le hΛ.fg inf_le_left).map _
  have hAQ : A ≤ toO S (t3Q F F') := by
    rintro _ ⟨l, hl, rfl⟩
    exact (key l hl.2).1.2
  have hAL : A ≤ t3L Λ F F' := by
    rintro _ ⟨l, hl, rfl⟩
    have hk := key l hl.2
    refine ⟨⟨?_, Q_le_orth_X F F' hk.1.2⟩, hk.1.2⟩
    have e : (p.restrictScalars (𝓞 E)) l = l + -(l - p l) := by
      show p l = _
      abel
    rw [e]
    exact Submodule.add_mem_sup hl (Submodule.neg_mem _ hk.2)
  have hsurj : t3L Λ F F' ≤ A ⊔ lamOneLattice Λ F F' := by
    rintro y ⟨⟨h1, -⟩, hyQ⟩
    obtain ⟨l, hl, x, hx, rfl⟩ := Submodule.mem_sup.1 h1
    have hk := key l hl.2
    have hx1 : x ∈ Xsp F := hx
    have hd : l + x - p l ∈ Isp F.fl F'.fl := by
      refine hQX ⟨Submodule.sub_mem _ hyQ hk.1.2, ?_⟩
      have e : l + x - p l = (l - p l) + x := by abel
      rw [e]
      exact Submodule.add_mem _ hk.2 hx1
    have e : l + x = p l + (l + x - p l) := by abel
    rw [e]
    exact Submodule.add_mem_sup ⟨l, hl, rfl⟩ (Submodule.mem_sup_right hd)
  have hcong := h_idx_congr (A := A) (B := A ⊓ lamOneLattice Λ F F') (A' := t3L Λ F F') (B' := lamOneLattice Λ F F') hAL inf_le_right
    hsurj le_rfl
  have hspan : spanE S A ≤ spanE S (lamOneLattice Λ F F') := by
    have h1 : spanE S A ≤ t3Q F F' := Submodule.span_le.2 hAQ
    have h2 : t3Q F F' ≤ spanE S (lamOneLattice Λ F F') := by
      have h3 := a_span_inf Λ hΛ (t3Q F F')
      calc t3Q F F' = Submodule.span E ((Λ ⊓ toO S (t3Q F F') : Submodule (𝓞 E) S.V) : Set S.V) := h3.symm
        _ ≤ spanE S (lamOneLattice Λ F F') := Submodule.span_mono (by
            intro x hx
            exact (le_sup_left : Λ ⊓ toO S (t3Q F F') ≤ lamOneLattice Λ F F') hx)
    exact h1.trans h2
  have hpos := g_idx_pos hAfg (g_Comm_inf (A := A) (B := A) ⟨1, one_ne_zero, fun x hx => by simpa using hx⟩
    (g_Comm_of_span hAfg hspan))
  rw [hcong] at hpos
  exact hpos.ne'
end Formalism.MainNotions.KappaEndpoints
