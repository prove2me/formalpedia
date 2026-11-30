-- Prove2me | solution 1 for GlobalTheory.WachRankOne.exists_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:56:01.562882+00:00
-- url     : https://prove2.me/submissions/e32568b8-d097-4c81-ac18-d6fb0ec99b79

import Mathlib
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
import Theorems.hex_f3.hex_8b.Thm_GlobalTheory_WachRankOne_associated_of_dvd
import Theorems.hex_6d.hex_8c.Thm_P2M_GlobalTheory_WachRankOne__D_smulA_78fbec2c8754
import Theorems.hex_88.hex_cc.Thm_P2M_GlobalTheory_WachRankOne__pull_eq_1a53a783e926
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_9a.Thm_P2M_GlobalTheory_WachTie_MatF__D_smulA_ce49ee7cff76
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
open PowerSeries GlobalTheory.WachUse Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.SenLines
open GlobalTheory GlobalTheory.WachRankOne
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable [IsDomain O]
namespace GlobalTheory.WachRankOne
theorem _root_.solution (hs : W.s = 1) {g : W.Gam} {J : O⟦X⟧ →ₐ[O] O⟦X⟧} (hJ : QFrame W g J) {β : W.DD T}
    (hβ : β ∈ W.NΔ T) (hN : W.N T = Submodule.span (LetA O n) {β})
    (hi : ∀ a b : LetA O n, a • β = b • β → a = b) :
    ∃ (k : ℕ) (f : LetA O n), W.q ^ k • W.φD T β = f • β ∧
      ∀ i, ∃ (m : ℕ) (u : (O⟦X⟧)ˣ), f i = W.q₀ ^ m * u := by
  obtain ⟨h1, h2, -, -, -, h6, -⟩ := hJ
  obtain ⟨k, hk⟩ := W.N_φ T β hβ.1
  obtain ⟨k', hk'⟩ := W.N_φinv T β hβ.1
  change _ ∈ W.φpull T at hk'
  rw [φpull_eq W T hN, Submodule.mem_span_singleton] at hk'
  rw [hN, Submodule.mem_span_singleton] at hk
  simp only [hs, Nat.sub_self, pow_zero, AlgHom.one_apply] at hk hk'
  obtain ⟨f, hf⟩ := hk
  obtain ⟨f', hf'⟩ := hk'
  change f • β = W.q ^ k • W.φD T β at hf
  change f' • W.φD T β = W.q ^ k' • β at hf'
  refine ⟨k, f, hf.symm, fun i => ?_⟩
  have e1 : f * f' = W.q ^ (k + k') := hi _ _ (by
    rw [mul_comm, mul_smul, hf, smul_comm, hf', smul_smul, pow_add])
  obtain ⟨w, hw⟩ := h6.symm
  let w' : LetA O n := fun _ => w
  let q' : LetA O n := fun _ => J X
  have hq' : q' = w' * W.q := funext fun _ => by
    change J X = w * W.q₀
    rw [← hw, mul_comm]
  have e2 : (w' ^ k * f) • β = q' ^ k • W.φD T β := by rw [mul_smul, hf, smul_smul, hq', mul_pow]
  have e3 : ∀ δ ∈ W.DelF, W.γ₀ δ ((w : O⟦X⟧) ^ k * f i) = (w : O⟦X⟧) ^ k * f i := fun δ hδ => by
    have h3 := congrArg (W.γD T δ) e2
    have h4 : W.γA δ q' = q' := funext fun _ => (h2 _).1 ⟨X, rfl⟩ δ hδ
    rw [γD_smulA, γD_smulA, ← W.φγ_comm, hβ.2 δ hδ, map_pow, h4, ← e2] at h3
    exact congrFun (hi _ _ h3) i
  have e4 : f i * f' i = W.q₀ ^ (k + k') := congrFun e1 i
  have hwf : Associated ((w : O⟦X⟧) ^ k * f i) (f i) := associated_unit_mul_left _ _ (w.isUnit.pow k)
  obtain ⟨m, hm⟩ := associated_of_dvd J h1 W.DelF (fun δ => W.γ₀ δ) h2 _ e3 (k + k')
    (hwf.dvd.trans ((Dvd.intro _ e4).trans h6.symm.pow_pow.dvd))
  obtain ⟨u, hu⟩ := ((hwf.symm.trans hm).trans h6.pow_pow).symm
  exact ⟨m, u, hu.symm⟩
end GlobalTheory.WachRankOne
