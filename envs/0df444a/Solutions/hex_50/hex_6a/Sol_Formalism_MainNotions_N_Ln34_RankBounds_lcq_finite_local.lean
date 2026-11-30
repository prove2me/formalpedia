-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankBounds.lcq_finite_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:42:51.207131+00:00
-- url     : https://prove2.me/submissions/94657fda-b99a-4253-b7a2-50ea6e88d930

import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_41.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankBounds
import Theorems.hex_ea.hex_6d.Thm_P2M_Formalism_MainNotions_N_Ln34_RankBounds__A_letE_e1f17d2a092f
import Theorems.hex_17.hex_5c.Thm_Formalism_MainNotions_N_Ln34_RankBounds_mem_letS
import Theorems.hex_7a.hex_21.Thm_Formalism_MainNotions_N_Ln34_RankBounds_mem_DelS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e1.hex_42.Thm_Formalism_MainNotions_N_Ln34_mem_DelS
import Theorems.hex_6c.hex_66.Thm_Formalism_MainNotions_N_Ln34_mem_letS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_b3.hex_cc.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf__D_smul_fd9c134e926d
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankBounds
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open scoped Classical
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n)
variable {W T π' c}
variable (S : Submodule O (LcQ W T π' c))
variable [IsDomain O]
omit [IsDomain O]
namespace Formalism.MainNotions.N.Ln34.RankBounds
theorem _root_.solution (hπ0 : ∀ i, PowerSeries.constantCoeff (π' i) = 0)
    (hexp : ∀ a ∈ W.AΔ, ∃ F : ZMod n → PowerSeries O, ∀ i, a i = PowerSeries.subst (π' i) (F i))
    (r : ℕ) (b : Fin r → W.DD T) (hb : ∀ j, b j ∈ W.NΔ T)
    (hspan : ∀ x ∈ W.NΔ T, ∃ a : Fin r → LetA O n, (∀ j, a j ∈ W.AΔ) ∧ x = ∑ j, a j • b j) :
    Module.Finite O (LcQ W T π' c) := by
  classical
  set e : LetA O n := letE (c - 1) with he
  have hee : e * e = e := by
    funext j; simp only [he, letE, Pi.mul_apply, Pi.single_apply]; split_ifs <;> simp
  have hΔe : ∀ δ ∈ W.DelF, W.γA δ e = e := fun δ _ => γA_letE δ (c - 1)
  have hbN : ∀ j, b j ∈ W.N T := fun j => (hb j).1
  have hbΔ : ∀ j, ∀ δ ∈ W.DelF, W.γD T δ (b j) = b j := fun j => (hb j).2
  have hDel : ∀ y : W.DD T, (∀ δ ∈ W.DelF, W.γD T δ y = y) → y ∈ DelS W T :=
    fun y hy => (mem_DelS y).mpr hy
  have hgen : ∀ j, e • b j ∈ NcS W T (c - 1) := by
    intro j
    refine ⟨⟨(W.N T).smul_mem e (hbN j), hDel _ fun δ hδ => ?_⟩, ?_⟩
    · rw [gradNPf_γD_smul, hΔe δ hδ, hbΔ j δ hδ]
    · exact (mem_letS (c - 1) (e • b j)).mpr (by rw [smul_smul, hee])
  let g : Fin r → LcQ W T π' c := fun j => Submodule.Quotient.mk ⟨e • b j, hgen j⟩
  have htop : Submodule.span O (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with | H x => ?_
    obtain ⟨⟨hxN, hxD⟩, hxL⟩ := x.2
    have hxΔ : (x : W.DD T) ∈ W.NΔ T := ⟨hxN, (mem_DelS _).mp hxD⟩
    have hxe : e • (x : W.DD T) = x := (mem_letS _ _).mp hxL
    obtain ⟨a, haΔ, hxa⟩ := hspan x hxΔ
    choose F hF using fun j => hexp (a j) (haΔ j)
    set κ : Fin r → O := fun j => PowerSeries.constantCoeff (F j (c - 1)) with hκ
    set t : Fin r → LetA O n := fun j => Pi.single (c - 1)
      (PowerSeries.subst (π' (c - 1)) (PowerSeries.mk fun p => PowerSeries.coeff (p + 1) (F j (c - 1))))
      with ht
    have hS : PowerSeries.HasSubst (π' (c - 1)) := PowerSeries.HasSubst.of_constantCoeff_zero' (hπ0 _)
    have hat : ∀ j, e * a j - algebraMap O (LetA O n) (κ j) * e = π' * t j := by
      intro j
      funext i
      simp only [he, letE, ht, Pi.mul_apply, Pi.sub_apply, Pi.single_apply, Pi.algebraMap_apply]
      split_ifs with hi
      · subst hi
        have e1 : a j (c - 1) = π' (c - 1) * PowerSeries.subst (π' (c - 1))
            (PowerSeries.mk fun p => PowerSeries.coeff (p + 1) (F j (c - 1))) +
            PowerSeries.C (PowerSeries.constantCoeff (F j (c - 1))) := by
          conv_lhs => rw [hF j (c - 1), PowerSeries.eq_X_mul_shift_add_const (F j (c - 1))]
          rw [PowerSeries.subst_add hS, PowerSeries.subst_mul hS, PowerSeries.subst_X hS,
            PowerSeries.subst_C]
          rfl
        rw [e1, hκ, PowerSeries.algebraMap_apply]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        ring
      · simp
    have hdiff : (x : W.DD T) - ∑ j, κ j • (e • b j) = π' • ∑ j, t j • b j := by
      have : (x : W.DD T) = ∑ j, (e * a j) • b j := by
        conv_lhs => rw [← hxe, hxa]
        rw [Finset.smul_sum]; simp only [smul_smul]
      rw [this, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (e * a j) • b j - κ j • (e • b j) =
          (e * a j - algebraMap O (LetA O n) (κ j) * e) • b j by
        rw [sub_smul, mul_smul (algebraMap O (LetA O n) (κ j)) e, algebraMap_smul], hat j, mul_smul]
    have hmem : (x : W.DD T) - ∑ j, κ j • (e • b j) ∈ PiNS W T π' 1 := by
      refine ⟨?_, ?_⟩
      · rw [hdiff]
        exact ⟨∑ j, t j • b j, Submodule.sum_mem _ fun j _ => (W.N T).smul_mem _ (hbN j),
          by simp only [Formalism.MainNotions.DeltaInvariantLattices.smulA, pow_one, LinearMap.smul_apply, LinearMap.id_apply]⟩
      · refine (DelS W T).sub_mem x.2.1.2 (Submodule.sum_mem _ fun j _ => (DelS W T).smul_mem _ ?_)
        exact (hgen j).1.2
    have : Submodule.Quotient.mk x = ∑ j, κ j • g j := by
      have hy : ∑ j, κ j • g j =
          Submodule.Quotient.mk (∑ j, κ j • (⟨e • b j, hgen j⟩ : ↥(NcS W T (c - 1)))) := by
        rw [← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, g]
      rw [hy, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
        Submodule.coe_sum]
      simpa only [Submodule.coe_smul] using hmem
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨⟨Finset.univ.image g, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩⟩
end Formalism.MainNotions.N.Ln34.RankBounds
