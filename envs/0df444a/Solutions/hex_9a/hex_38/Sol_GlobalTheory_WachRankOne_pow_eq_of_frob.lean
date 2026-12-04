-- Prove2me | solution 1 for GlobalTheory.WachRankOne.pow_eq_of_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:42:49.813025+00:00
-- url     : https://prove2.me/submissions/c71037e1-d0ec-4d54-bf52-bde41864c3bd

import Mathlib
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
import Theorems.hex_6f.hex_03.Thm_GlobalTheory_WachRankOne_dvd_of_comm
import Theorems.hex_67.hex_b5.Thm_GlobalTheory_WachRankOne_eq_zero_of_dvd_C
import Theorems.hex_86.hex_cc.Thm_P2M_GlobalTheory_WachRankOne__D_smulA_91f6f493ac54
import Theorems.hex_6d.hex_8c.Thm_P2M_GlobalTheory_WachRankOne__D_smulA_78fbec2c8754
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_36.Thm_P2M_GlobalTheory_WachTie_MatF__D_smulA_85e4617f0208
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
theorem _root_.solution [IsNoetherianRing O] {g : W.Gam} {J : O⟦X⟧ →ₐ[O] O⟦X⟧} (hJ : QFrame W g J)
    (hg : W.γ₀ g X = (1 + X) ^ (1 + PD.p) - 1) {β : W.DD T}
    (hN : W.N T = Submodule.span (LetA O n) {β})
    (hi : ∀ a b : LetA O n, a • β = b • β → a = b) {k : ℕ} {f : LetA O n} (hf : W.q ^ k • W.φD T β = f • β)
    {i : ZMod n} {m : ℕ} {u : (O⟦X⟧)ˣ} (hu : f i = W.q₀ ^ m * u) {y z : W.DD T} (hy : y ∈ W.N T)
    (hz : z ∈ W.N T) (hγ : W.γD T g β - β = W.π₀ • y) {c : O}
    (hc : (letE i : LetA O n) • (y - c • β) = (W.π₀ + (PD.p : LetA O n)) • z) :
    (1 + (PD.p : O)) ^ k = (1 + (PD.p : O)) ^ m * (1 - PD.p * c) := by
  obtain ⟨h1, h2, h3, -, -, h6, -⟩ := hJ
  obtain ⟨y', hy', hπ⟩ := W.N_π T g β (by rw [hN]; exact Submodule.mem_span_singleton_self _)
  rw [hN, Submodule.mem_span_singleton] at hy hz hy'
  obtain ⟨r, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hz
  obtain ⟨r', rfl⟩ := hy'
  have hq0 : W.q₀ ≠ 0 := h6.ne_zero_iff.1 fun h => X_ne_zero (h1 (h.trans (map_zero J).symm))
  have e1 : W.γD T g β = (1 + W.π₀ * r) • β := by
    rw [add_smul, one_smul, mul_smul, ← hγ, add_sub_cancel]
  have e2 : W.π₀ * r = letπ * r' := hi _ _ (by rw [mul_smul, mul_smul, ← hγ, hπ])
  have e3 : letE i * (r - algebraMap O (LetA O n) c) = (W.π₀ + (PD.p : LetA O n)) * z := hi _ _ (by
    rw [mul_smul, mul_smul, ← hc, sub_smul, algebraMap_smul])
  have e4 : r i - C c = J X * z i := by
    have := congrFun e3 i
    simp only [Pi.mul_apply, letE, Pi.single_eq_same, one_mul] at this
    rw [h3]; exact this
  have e5 : W.γA g W.q ^ k * W.φA (1 + W.π₀ * r) * f = W.q ^ k * W.γA g f * (1 + W.π₀ * r) := hi _ _ (by
    have := congrArg (W.γD T g) hf
    rw [γD_smulA, γD_smulA, ← W.φγ_comm, e1, φD_smulA, map_pow] at this
    rw [mul_smul, ← hf, mul_assoc (W.q ^ k), mul_smul (W.q ^ k), mul_smul (W.γA g f), ← this, smul_comm,
      mul_smul])
  have e6 : W.γ₀ g W.q₀ ^ k * W.φ₀ (1 + X * r' (i - 1)) * (W.q₀ ^ m * u) =
      W.q₀ ^ k * W.γ₀ g (W.q₀ ^ m * u) * (1 + W.π₀₁ * r i) := by
    have := congrFun e5 i
    rw [← hu]
    conv_lhs at this => rw [e2]
    exact this
  have e7 := dvd_of_comm PD.p W.q₀ hq0 W.q₀_def (W.γ₀ g) hg k m u _ _ (1 - PD.p * c)
    (h6.symm.dvd.trans ⟨W.π₀₁ * z i + C c, by
      rw [map_sub, map_mul, map_natCast, map_one]
      linear_combination W.π₀₁ * e4 - C c * h3⟩)
    ⟨X * W.φ₀ (r' (i - 1)), by rw [map_add, map_one, map_mul, W.φ₀_X]; ring⟩ e6
  exact sub_eq_zero.1 (eq_zero_of_dvd_C J h1 W.DelF (fun δ => W.γ₀ δ) h2 _ (h6.dvd.trans e7))
end GlobalTheory.WachRankOne
