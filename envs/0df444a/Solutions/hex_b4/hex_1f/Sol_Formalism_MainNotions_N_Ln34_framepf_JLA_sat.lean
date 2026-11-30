-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_JLA_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:41:11.159136+00:00
-- url     : https://prove2.me/submissions/f2207390-86bc-41bd-9a85-ced22971ad4c

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Theorems.hex_aa.hex_69.Thm_Formalism_MainNotions_N_Ln34_framepf_smulLA_alg
import Theorems.hex_b6.hex_5d.Thm_Formalism_MainNotions_N_Ln34_framepf_mem_toLA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_07.hex_47.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_clear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_40.hex_cc.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_clear
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T : LocLat G Qp LL O} (π' : LetA O n) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {r : ℕ} (eL : LcQ W T π' c ≃ₗ[O] (Fin r → O)) (Eπ : LetA O n) (h' M : ℕ)
    (hu : IsUnit (algebraMap (LetA O n) W.EE π')) (huE : IsUnit (algebraMap (LetA O n) W.EE Eπ))
    (hℓ : ∀ o : O, ((PD.p : ℕ) : O) * o = 0 → o = 0) (j : ℕ) (x : LA W T π' c)
    (hx : x ∈ LamLA W T π' Eπ h' c ⊤) (hj : ((PD.p : ℕ) : O) ^ j • x ∈ JLA W T π' Eπ h' M c) :
    x ∈ JLA W T π' Eπ h' M c := by
  let bL : Module.Basis (Fin r) O (LcQ W T π' c) := Module.Basis.ofEquivFun eL
  set β := Algebra.TensorProduct.basis W.EE bL with hβ
  have hA : ∀ a : LetA O n, ((PD.p : ℕ) : LetA O n) ^ j * a = 0 → a = 0 := by
    have h1 : ∀ a : LetA O n, ((PD.p : ℕ) : LetA O n) * a = 0 → a = 0 := by
      intro a ha
      funext i
      ext d
      have := congrArg (PowerSeries.coeff d) (congrFun ha i)
      rw [Pi.mul_apply, Pi.natCast_apply, ← map_natCast (PowerSeries.C (R := O)),
        PowerSeries.coeff_C_mul] at this
      exact hℓ _ this
    clear hj
    induction j with
    | zero => intro a ha; simpa using ha
    | succ j ih => intro a ha; exact h1 a (ih _ (by rw [← ha]; ring))
  obtain ⟨t, ht, hte⟩ := hj
  have hxc := (framepf_mem_toLA π' c bL _).1 hx
  have htc := (framepf_mem_toLA π' c bL _).1 ht
  have hg : IsUnit (algebraMap (LetA O n) W.EE (π' ^ M * Eπ ^ (3 * h'))) := by
    rw [map_mul, map_pow, map_pow]
    exact (hu.pow _).mul (huE.pow _)
  have hΛ : IsUnit (algebraMap (LetA O n) W.EE (Eπ ^ h')) := by
    rw [map_pow]
    exact huE.pow _
  obtain ⟨g, hge⟩ := hg
  obtain ⟨Λ, hΛe⟩ := hΛ
  refine ⟨((g⁻¹ : W.EEˣ) : W.EE) • x, (framepf_mem_toLA π' c bL _).2 fun k => ?_, ?_⟩
  · obtain ⟨a, ha, hae⟩ := hxc k
    obtain ⟨b, hb, hbe⟩ := htc k
    rw [framepf_smulLA_alg, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hΛe, ← hβ] at hae
    rw [← hβ] at hbe
    have h1 : (g : W.EE) * β.repr t k = ((PD.p : ℕ) : W.EE) ^ j * β.repr x k := by
      have := congrArg (fun z => β.repr z k) hte
      rw [framepf_smulLA_alg, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hge,
        ← algebraMap_smul W.EE, map_smul, Finsupp.smul_apply, smul_eq_mul, map_pow, map_natCast] at this
      exact this
    obtain ⟨b', hb'⟩ := W.EE_sat ((letE c : LetA O n) * b) j (by
      rw [← hbe, Ideal.mem_span_singleton]
      refine ⟨((g⁻¹ : W.EEˣ) : W.EE) * β.repr x k, ?_⟩
      rw [mul_left_comm, ← h1, Units.inv_mul_cancel_left])
    have hb'Δ : b' ∈ W.AΔ := by
      intro δ hδ
      rw [← sub_eq_zero]
      apply hA
      have h2 := congrArg (W.γA δ) hb'
      rw [map_mul, map_mul, map_pow, map_natCast, hb δ hδ, Formalism.MainNotions.LiftingTheory.wmap_γA_letE] at h2
      rw [mul_sub, ← h2, hb', sub_self]
    refine ⟨b', hb'Δ, ?_⟩
    have h3 : ((PD.p : ℕ) : LetA O n) ^ j *
        ((letE c : LetA O n) * a - Eπ ^ h' * (π' ^ M * Eπ ^ (3 * h')) * ((letE c : LetA O n) * b')) = 0 := by
      apply W.EE_inj
      have h4 : ((PD.p : ℕ) : LetA O n) ^ j * ((letE c : LetA O n) * b') = (letE c : LetA O n) * b := by
        rw [mul_left_comm, ← hb', ← mul_assoc, Formalism.MainNotions.LiftingTheory.wmap_letE_idem]
      rw [mul_sub, mul_left_comm _ (Eπ ^ h' * _), h4, map_sub, map_mul, ← hae,
        map_mul (algebraMap (LetA O n) W.EE) (Eπ ^ h' * _), map_mul (algebraMap (LetA O n) W.EE) (Eπ ^ h'),
        ← hbe, ← hge, ← hΛe, map_pow, map_natCast, map_zero, mul_assoc, h1]
      ring
    have h5 := congrArg (algebraMap (LetA O n) W.EE) (sub_eq_zero.1 (hA _ h3))
    rw [← hae, map_mul (algebraMap (LetA O n) W.EE) (Eπ ^ h' * _),
      map_mul (algebraMap (LetA O n) W.EE) (Eπ ^ h'), ← hge, ← hΛe, mul_assoc, Units.mul_right_inj] at h5
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hβ, h5, Units.inv_mul_cancel_left]
  · rw [framepf_smulLA_alg, ← hge, smul_smul, Units.mul_inv, one_smul]
end Formalism.MainNotions.N.Ln34
