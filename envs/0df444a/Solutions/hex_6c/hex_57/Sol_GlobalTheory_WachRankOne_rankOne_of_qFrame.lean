-- Prove2me | solution 1 for GlobalTheory.WachRankOne.rankOne_of_qFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:31.259284+00:00
-- url     : https://prove2.me/submissions/d2297ac6-d1b9-4fbc-a641-64db5230d2cf

import Mathlib
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
import Theorems.hex_95.hex_58.Thm_GlobalTheory_WachRankOne_exists_frob
import Theorems.hex_9a.hex_38.Thm_GlobalTheory_WachRankOne_pow_eq_of_frob
import Theorems.hex_87.hex_90.Thm_GlobalTheory_WachRankOne_lines_of_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
theorem _root_.solution [IsNoetherianRing O] [CharZero LL] (hs : W.s = 1) {g : W.Gam}
    {J : O⟦X⟧ →ₐ[O] O⟦X⟧} (hJ : QFrame W g J) (hχ : (W.χΓ g : O) = 1 + (PD.p : O))
    (hg : W.γ₀ g X = (1 + X) ^ (1 + PD.p) - 1) {c : ℤ → O} (hc : IsC PD LL c)
    (h1 : InvBasis W) (h2 : SenOp W) : RankOne W := by
  intro T a hT _ i
  have hQ : W.Q = W.q := by simp only [LocWach.Q, hs, Nat.sub_self, pow_zero, AlgHom.one_apply]
  obtain ⟨b, hb1, hb2, hb3⟩ := h1 T hT.1
  generalize Module.finrank O ↥T.L.T = r at b hb1 hb2 hb3
  obtain ⟨ν, hν, -, hA⟩ := h2 T _ hT g hχ c hc
  obtain ⟨A, hA1, hA2⟩ := hA r (fun j => ⟨b j, hb1 j⟩) hb2 hb3 i
  simp only [Multiset.map_singleton, Multiset.prod_singleton] at hA1
  obtain rfl : r = 1 := by
    have := congrArg Polynomial.natDegree hA1
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.natDegree_X_sub_C] at this
  have hA0 : A 0 0 = c (-a i) := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq] at hA1
    exact Polynomial.C_injective (sub_right_injective hA1)
  have hN : W.N T = Submodule.span (LetA O n) {b 0} := by
    rw [hb3, Set.range_unique]; rfl
  have hi : ∀ x y : LetA O n, x • b 0 = y • b 0 → x = y := fun x y h => by
    have := Fintype.linearIndependent_iff.1 hb2 (fun _ => x - y) (by simp [sub_smul, h]) 0
    exact sub_eq_zero.1 this
  obtain ⟨k, f, hf, hm⟩ := exists_frob W T hs hJ (hb1 0) hN hi
  obtain ⟨m, u, hu⟩ := hm i
  obtain ⟨z, hz, hz'⟩ := hA2 0
  rw [Fin.sum_univ_one, hA0] at hz'
  have e := pow_eq_of_frob W T hJ hg hN hi hf hu (ν ⟨b 0, hb1 0⟩).2.1 hz (hν ⟨b 0, hb1 0⟩) hz'
  have e1 := congrArg (algebraMap O LL) e
  simp only [map_pow, map_mul, map_add, map_sub, map_one, map_natCast] at e1
  rw [hc, sub_sub_cancel] at e1
  have e2 : (1 + (PD.p : ℚ)) ^ (k : ℤ) = (1 + (PD.p : ℚ)) ^ ((m : ℤ) + -a i) := by
    rw [zpow_add₀ (by positivity), zpow_natCast, zpow_natCast]
    apply (Rat.cast_injective (α := LL))
    push_cast
    exact e1
  have hp : (0 : ℚ) < PD.p := by exact_mod_cast PD.hp.pos
  have e3 := zpow_right_injective₀ (by positivity) (by linarith) e2
  rw [hQ]
  refine lines_of_frob W T ?_ hN hf hu (by omega)
  obtain ⟨-, -, h3, -, -, ⟨w, hw⟩, h7⟩ := hJ
  have : W.q = (W.π₀ + (PD.p : LetA O n)) * fun _ => (w : O⟦X⟧) := funext fun _ => by
    change W.q₀ = (W.π₀₁ + (PD.p : O⟦X⟧)) * w
    rw [← h3, hw]
  rw [this, map_mul]
  exact h7.mul (IsUnit.map _ (Pi.isUnit_iff.2 fun _ => w.isUnit))
end GlobalTheory.WachRankOne
