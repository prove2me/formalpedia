-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA.RepVV_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:50:29.191052+00:00
-- url     : https://prove2.me/submissions/e9b29806-9f9f-4603-b845-6e9b8247124f

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Theorems.hex_79.hex_4c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_lA_pow_smul
import Theorems.hex_b6.hex_ff.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_lA_pow_mem
import Theorems.hex_c8.hex_3c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_inMultiple_add
import Theorems.hex_58.hex_2e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_inMultiple_smul
import Theorems.hex_90.hex_21.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_IsHorTr_smul
import Theorems.hex_73.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_IsHorTr_unique
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
variable (W : LocWach PD LL O v n)
variable {T : LocLat G Qp LL O} {c' : ZMod n} {e M : ℕ} {Λ : LetA O n} {d : ℕ} {b : Fin d → W.DD T}
  {sol : Fin d → ℕ → Fin d → LL}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
theorem _root_.solution {x x' : W.DD T} {f f' : Fin d → W.EE} (h : RepVV W T c' e M Λ b sol x f)
    (h' : RepVV W T c' e M Λ b sol x' f') :
    RepVV W T c' e M Λ b sol (x + x') (fun k => f k + f' k) := by
  obtain ⟨κ₁, κ₁', H₁, a₁, hH₁, ha₁, hP₁⟩ := h
  obtain ⟨κ₂, κ₂', H₂, a₂, hH₂, ha₂, hP₂⟩ := h'
  have hHeq : ∀ k, lA W ^ κ₂ • H₁ k = lA W ^ κ₁ • H₂ k := fun k => by
    have e1 := IsHorTr_smul W κ₂ (hH₁ k)
    have e2 := IsHorTr_smul W κ₁ (hH₂ k)
    rw [add_comm κ₂ κ₁] at e2
    exact IsHorTr_unique W e1 e2
  refine ⟨κ₁ + κ₂, κ₁' + κ₂', fun k => lA W ^ κ₂ • H₁ k, fun k => a₁ k + a₂ k,
    fun k => IsHorTr_smul W κ₂ (hH₁ k),
    fun k => ⟨add_mem (ha₁ k).1 (ha₂ k).1, by rw [mul_add, map_add, (ha₁ k).2, (ha₂ k).2]⟩, ?_⟩
  have hφ : ∀ (j : ℕ) (z : W.DD T), ((W.φD T) ^ e) (lA W ^ j • z) = lA W ^ j • ((W.φD T) ^ e) z := by
    intro j z
    rw [lA_pow_smul, lA_pow_smul, map_nsmul]
  have hsum : ∑ k, (a₁ k + a₂ k) • ((W.φD T) ^ e) (lA W ^ κ₂ • H₁ k) =
      lA W ^ κ₂ • ∑ k, a₁ k • ((W.φD T) ^ e) (H₁ k) + lA W ^ κ₁ • ∑ k, a₂ k • ((W.φD T) ^ e) (H₂ k) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_smul]
    congr 1
    · rw [hφ, smul_comm]
    · rw [hHeq k, hφ, smul_comm]
  rw [hsum]
  have key : lA W ^ (κ₁' + κ₂') • (lA W ^ (κ₁ + κ₂) • Λ • (x + x') -
        (lA W ^ κ₂ • ∑ k, a₁ k • ((W.φD T) ^ e) (H₁ k) + lA W ^ κ₁ • ∑ k, a₂ k • ((W.φD T) ^ e) (H₂ k))) =
      lA W ^ (κ₂' + κ₂) • (lA W ^ κ₁' • (lA W ^ κ₁ • Λ • x - ∑ k, a₁ k • ((W.φD T) ^ e) (H₁ k))) +
      lA W ^ (κ₁' + κ₁) • (lA W ^ κ₂' • (lA W ^ κ₂ • Λ • x' - ∑ k, a₂ k • ((W.φD T) ^ e) (H₂ k))) := by
    simp only [smul_add, smul_sub, smul_neg, smul_smul, sub_neg_eq_add, neg_sub, neg_add_rev, neg_neg]
    ring_nf
    try abel
  rw [key]
  exact inMultiple_add W (inMultiple_smul W (lA_pow_mem W _) hP₁) (inMultiple_smul W (lA_pow_mem W _) hP₂)
end Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
