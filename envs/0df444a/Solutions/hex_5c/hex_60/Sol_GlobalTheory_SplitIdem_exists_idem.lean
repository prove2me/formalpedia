-- Prove2me | solution 1 for GlobalTheory.SplitIdem.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:05.253734+00:00
-- url     : https://prove2.me/submissions/e1f0e8d2-059a-4de4-8cc6-835645960540

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles
import Theorems.hex_16.hex_61.Thm_GlobalTheory_SplitIdem_singleAt_self
import Theorems.hex_30.hex_2f.Thm_GlobalTheory_SplitIdem_singleAt_ne
import Theorems.hex_ab.hex_1a.Thm_GlobalTheory_SplitIdem_singleAt_int
import Theorems.hex_fe.hex_21.Thm_GlobalTheory_SplitIdem_one_tmul_algebraMap
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_3c.hex_80.Thm_GlobalTheory_SplitSep_exists_sep
import Theorems.hex_fd.hex_b1.Thm_GlobalTheory_TSetFin_exists_sep
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitIdem
namespace GlobalTheory.SplitIdem
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (s : ReciprocityTheory.Aut.SplitPlace L),
    ∃ ε : ReciprocityTheory.Aut.AL L, ε * ε = ε ∧ ε * ReciprocityTheory.Aut.conjAL L ε = 0 ∧ ε ∈ ReciprocityTheory.Aut.ALint L ∧
      s.proj ε = 1 ∧ ReciprocityTheory.Aut.compAt L s.v (ε + ReciprocityTheory.Aut.conjAL L ε) = 1 ∧
      ∀ v, v ≠ s.v → ReciprocityTheory.Aut.compAt L v ε = 0 ∧ ReciprocityTheory.Aut.compAt L v (ReciprocityTheory.Aut.conjAL L ε) = 0 := by
  intro L _ _ _ s
  obtain ⟨e, he, he'⟩ := GlobalTheory.SplitSep.exists_sep (L := L) s
  set cc := IsCMField.complexConj L with hcc
  set α := s.i (e : L) with hα
  set β := s.i (cc (e : L)) with hβ
  have hαβ : Valued.v (α - β) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_left _ (he'.trans_eq he.symm)]; exact he
  have hne : α - β ≠ 0 := by
    intro h; rw [h, map_zero] at hαβ; exact zero_ne_one hαβ
  set a := (α - β)⁻¹ with ha
  set b := -β * a with hb
  have hva : Valued.v a = 1 := by rw [ha, map_inv₀, hαβ, inv_one]
  have hvb : Valued.v b ≤ 1 := by
    rw [hb, map_mul, Valuation.map_neg, hva, mul_one]; exact he'.le
  have hT : cc ((e : L) + cc (e : L)) = (e : L) + cc (e : L) := by
    rw [map_add, IsCMField.complexConj_apply_apply, add_comm]
  have hN : cc ((e : L) * cc (e : L)) = (e : L) * cc (e : L) := by
    rw [map_mul, IsCMField.complexConj_apply_apply, mul_comm]
  let T : maximalRealSubfield L := ⟨(e : L) + cc (e : L), (IsCMField.complexConj_eq_self_iff L _).1 hT⟩
  let N : maximalRealSubfield L := ⟨(e : L) * cc (e : L), (IsCMField.complexConj_eq_self_iff L _).1 hN⟩
  have hTL : algebraMap (maximalRealSubfield L) L T = (e : L) + cc (e : L) := rfl
  have hNL : algebraMap (maximalRealSubfield L) L N = (e : L) * cc (e : L) := rfl
  have hTv : algebraMap (maximalRealSubfield L) (s.v.adicCompletion (maximalRealSubfield L)) T = α + β := by
    rw [hα, hβ, ← map_add, ← hTL, AlgHom.commutes]
  have hNv : algebraMap (maximalRealSubfield L) (s.v.adicCompletion (maximalRealSubfield L)) N = α * β := by
    rw [hα, hβ, ← map_mul, ← hNL, AlgHom.commutes]
  set A : AFplus L := singleAt s.v a with hA
  set B : AFplus L := singleAt s.v b with hB
  let ι := (Algebra.TensorProduct.includeRight : AFplus L →ₐ[maximalRealSubfield L] AL L)
  have hι : ∀ x : AFplus L, ι x = (1 : L) ⊗ₜ x := fun x => rfl
  set E : AL L := (e : L) ⊗ₜ[maximalRealSubfield L] (1 : AFplus L) with hEdef
  have hinv : (α - β) * a = 1 := mul_inv_cancel₀ hne
  have hE : E * E = ι (algebraMap _ _ T) * E - ι (algebraMap _ _ N) := by
    rw [hι, hι, one_tmul_algebraMap, one_tmul_algebraMap, hEdef, hTL, hNL,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.sub_tmul]
    congr 1; ring
  have hcE : conjAL L E = ι (algebraMap _ _ T) - E := by
    rw [hι, one_tmul_algebraMap, hTL, hEdef, ← TensorProduct.sub_tmul, add_sub_cancel_left]
    simp [conjAL, Algebra.TensorProduct.map_tmul, hcc]
  have hcι : ∀ x : AFplus L, conjAL L (ι x) = ι x := by
    intro x; rw [hι]; simp [conjAL, Algebra.TensorProduct.map_tmul]

  have ext' : ∀ x y : AFplus L, (∀ w, x w = y w) → x = y := fun x y h => RestrictedProduct.ext _ _ h
  have comp : ∀ w, (A w = 0 ∧ B w = 0) ∨ (w = s.v) := by
    intro w; by_cases h : w = s.v
    · exact Or.inr h
    · exact Or.inl ⟨singleAt_ne a h, singleAt_ne b h⟩
  have hAv : A s.v = a := singleAt_self _ _
  have hBv : B s.v = b := singleAt_self _ _
  have hTw : (algebraMap (maximalRealSubfield L) (AFplus L) T) s.v = α + β := hTv
  have hNw : (algebraMap (maximalRealSubfield L) (AFplus L) N) s.v = α * β := hNv
  have hP : algebraMap _ _ T * A * A + (A * B + A * B) = A := by
    apply ext'; intro w
    rcases comp w with ⟨h1, h2⟩ | rfl
    · show _ * A w * A w + (A w * B w + A w * B w) = A w
      rw [h1, h2]; ring
    · show _ * A s.v * A s.v + (A s.v * B s.v + A s.v * B s.v) = A s.v
      rw [hAv, hBv, hb]; erw [hTw]
      linear_combination a * hinv
  have hQ : B * B - algebraMap _ _ N * A * A = B := by
    apply ext'; intro w
    rcases comp w with ⟨h1, h2⟩ | rfl
    · show B w * B w - _ * A w * A w = B w
      rw [h1, h2]; ring
    · show B s.v * B s.v - _ * A s.v * A s.v = B s.v
      rw [hAv, hBv, hb]; erw [hNw]
      linear_combination (-β * a) * hinv
  have hR : algebraMap _ _ N * A * A + algebraMap _ _ T * A * B + B * B = 0 := by
    apply ext'; intro w
    rcases comp w with ⟨h1, h2⟩ | rfl
    · show _ * A w * A w + _ * A w * B w + B w * B w = 0
      rw [h1, h2]; ring
    · show _ * A s.v * A s.v + _ * A s.v * B s.v + B s.v * B s.v = 0
      rw [hAv, hBv, hb]; erw [hNw, hTw]
      ring
  have hS : (algebraMap _ _ T * A + (B + B) : AFplus L) s.v = 1 := by
    show _ * A s.v + (B s.v + B s.v) = 1
    rw [hAv, hBv, hb]; erw [hTw]
    linear_combination hinv
  have hP' := congrArg ι hP
  have hQ' := congrArg ι hQ
  have hR' := congrArg ι hR
  simp only [map_add, map_mul, map_sub, map_zero] at hP' hQ' hR'
  have hpE : s.proj E = α := by
    rw [hEdef]; unfold SplitPlace.proj
    erw [Algebra.TensorProduct.lift_tmul]
    rw [map_one, mul_one]
  have hpι : ∀ x : AFplus L, s.proj (ι x) = x s.v := by
    intro x; rw [hι]; unfold SplitPlace.proj
    erw [Algebra.TensorProduct.lift_tmul]
    rw [map_one, one_mul]; rfl
  have hcomp : ∀ w (x : AFplus L), compAt L w (ι x) = (1 : L) ⊗ₜ (x w) := by
    intro w x; rw [hι]; unfold compAt
    erw [Algebra.TensorProduct.map_tmul]
    rfl
  have hconjε : conjAL L (E * ι A + ι B) = (ι (algebraMap _ _ T) - E) * ι A + ι B := by
    rw [map_add, map_mul, hcE, hcι, hcι]
  refine ⟨E * ι A + ι B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (ι A) ^ 2 * hE + E * hP' + hQ'
  · rw [hconjε]
    linear_combination (-(ι A) ^ 2) * hE + hR'
  · refine Subring.add_mem _ (Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨e, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨A, singleAt_int _ _ hva.le, rfl⟩)))
      (Subring.subset_closure (Or.inr ⟨B, singleAt_int _ _ hvb, rfl⟩))
  · rw [map_add, map_mul, hpE, hpι, hpι, hAv, hBv, hb]
    linear_combination hinv
  · have h : E * ι A + ι B + conjAL L (E * ι A + ι B) = ι (algebraMap _ _ T * A + (B + B)) := by
      rw [hconjε]; simp only [map_add, map_mul]; ring
    rw [h, hcomp, hS]; rfl
  · intro w hw
    rcases comp w with ⟨h1, h2⟩ | h
    · refine ⟨?_, ?_⟩
      · rw [map_add, map_mul, hcomp, hcomp, h1, h2]; simp
      · rw [hconjε, map_add, map_mul, hcomp, hcomp, h1, h2]; simp
    · exact absurd h hw
end GlobalTheory.SplitIdem
