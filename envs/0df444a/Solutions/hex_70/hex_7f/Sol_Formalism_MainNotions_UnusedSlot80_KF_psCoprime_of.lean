-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KF.psCoprime_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:55:31.859993+00:00
-- url     : https://prove2.me/submissions/54cdf119-ab1d-4a9c-9bde-31111f6b69d2

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Theorems.hex_82.hex_fa.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KF__A__pow_0b385a741e99
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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


section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot80.KF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
private lemma phiA_apply_eq_phi0_pred (W : LocWach PD LL O v n) (a : LetA O n) (i : ZMod n) :
    W.φA a i = W.φ₀ (a (i - 1)) := rfl
private lemma mem_AΔ_iff_forall_gammaA_fixed (W : LocWach PD LL O v n) (a : LetA O n) :
    a ∈ W.AΔ ↔ ∀ δ ∈ W.DelF, W.γA δ a = a := Iff.rfl
private lemma phiA_pow_mem_AΔ (W : LocWach PD LL O v n) (t : ℕ) {a : LetA O n} (ha : a ∈ W.AΔ) :
    (W.φA ^ t) a ∈ W.AΔ := by
  rw [mem_AΔ_iff_forall_gammaA_fixed] at ha ⊢
  intro δ hδ
  rw [γA_φpow, ha δ hδ]
private lemma natCast_p_ne_zero_level_letter_cocycles (W : LocWach PD LL O v n) : ((PD.p : ℕ) : O) ≠ 0 := by
  intro h
  have e := W.v_l
  rw [← map_natCast (algebraMap O LL) PD.p, h, map_zero, AddValuation.map_zero] at e
  simp at e
private lemma constantCoeff_phi0_eq_zero_of_eq_zero (W : LocWach PD LL O v n) (f : PowerSeries O)
    (hf : PowerSeries.constantCoeff f = 0) : PowerSeries.constantCoeff (W.φ₀ f) = 0 := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.mpr hf
  rw [map_mul, W.φ₀_X, map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_mul]
private lemma constantCoeff_phiA_pow_eq_zero_of_eq_zero (W : LocWach PD LL O v n) (s : ℕ) (a : LetA O n)
    (ha : ∀ i, PowerSeries.constantCoeff (a i) = 0) (i : ZMod n) :
    PowerSeries.constantCoeff ((W.φA ^ s) a i) = 0 := by
  induction s generalizing i with
  | zero => simpa only [pow_zero, AlgHom.one_apply] using ha i
  | succ s ih =>
    rw [pow_succ', AlgHom.mul_apply, phiA_apply_eq_phi0_pred]
    exact constantCoeff_phi0_eq_zero_of_eq_zero W _ (ih _)
private lemma constantCoeff_pi0_eq_zero_of_RingP (W : LocWach PD LL O v n) (hR : RingP W) (i : ZMod n) :
    PowerSeries.constantCoeff (W.π₀ i) = 0 := by
  obtain ⟨-, -, ⟨w, hw⟩, -⟩ := hR
  have h2 := PD.hp.two_le
  rw [hw, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow]
  simp only [letπ, PowerSeries.constantCoeff_X]
  rw [zero_pow (by omega), mul_zero]
private lemma constantCoeff_ps_eq_p (W : LocWach PD LL O v n) (hR : RingP W) (s : ℕ) (i : ZMod n) :
    PowerSeries.constantCoeff (ps W s i) = ((PD.p : ℕ) : O) := by
  have e : ps W s = (W.φA ^ s) W.π₀ + ((PD.p : ℕ) : LetA O n) := by
    simp only [ps, qA, lA, map_add, map_natCast]
  rw [e, Pi.add_apply, map_add, constantCoeff_phiA_pow_eq_zero_of_eq_zero W s _ (constantCoeff_pi0_eq_zero_of_RingP W hR) i, zero_add,
    Pi.natCast_apply, map_natCast]
private lemma ps_apply_ne_zero (W : LocWach PD LL O v n) (hR : RingP W) (s : ℕ) (i : ZMod n) :
    ps W s i ≠ 0 := by
  intro h
  have e := constantCoeff_ps_eq_p W hR s i
  rw [h, map_zero] at e
  exact natCast_p_ne_zero_level_letter_cocycles W e.symm
private lemma pi0_mem_AΔ (W : LocWach PD LL O v n) (hR : RingP W) : W.π₀ ∈ W.AΔ := by
  obtain ⟨h1, -⟩ := hR
  exact h1
private lemma ps_mem_AΔ' (W : LocWach PD LL O v n) (hR : RingP W) (s : ℕ) : ps W s ∈ W.AΔ := by
  have hq : qA W ∈ W.AΔ := by
    show W.π₀ + ((PD.p : ℕ) : LetA O n) ∈ W.AΔ
    exact add_mem (pi0_mem_AΔ W hR) (natCast_mem _ _)
  exact phiA_pow_mem_AΔ W s hq
private lemma mem_AΔ_of_ps_mul_mem_AΔ [IsDomain O] (W : LocWach PD LL O v n) (hR : RingP W) (s : ℕ)
    {x : LetA O n} (hx : ps W s * x ∈ W.AΔ) : x ∈ W.AΔ := by
  have hz := ps_mem_AΔ' W hR s
  rw [mem_AΔ_iff_forall_gammaA_fixed] at hx hz ⊢
  intro δ hδ
  have e1 := hx δ hδ
  rw [map_mul, hz δ hδ] at e1
  funext i
  have e2 := congrFun e1 i
  simp only [Pi.mul_apply] at e2
  exact mul_left_cancel₀ (ps_apply_ne_zero W hR s i) e2
private lemma Eat_X_add_p_pi0_eq_qA (W : LocWach PD LL O v n) :
    Formalism.MainNotions.DeltaInvariantLattices.Eat (fun _ : ZMod n => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)) W.π₀ =
      qA W := by
  funext i
  simp [Formalism.MainNotions.DeltaInvariantLattices.Eat, qA, lA]
private lemma exists_phiA_pow_succ_pi0_eq_qA_mul (W : LocWach PD LL O v n) (hR : RingP W) (m : ℕ) :
    ∃ e : LetA O n, (W.φA ^ (m + 1)) W.π₀ = qA W * e := by
  obtain ⟨-, -, -, -, -, ⟨w, hw⟩, -⟩ := hR
  rw [Eat_X_add_p_pi0_eq_qA] at hw
  obtain ⟨k, hk⟩ : ∃ k, PD.p - 1 = k + 1 := ⟨PD.p - 2, by have := PD.hp.two_le; omega⟩
  have hA : ∀ j : ℕ, ∃ d : LetA O n, (W.φA ^ j) W.π₀ = W.π₀ * d := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨(w : LetA O n) * qA W ^ (PD.p - 1) * W.φA d, ?_⟩
      rw [pow_succ', AlgHom.mul_apply, hd, map_mul, hw]
      ring
  obtain ⟨d, hd⟩ := hA m
  refine ⟨(w : LetA O n) * W.π₀ * qA W ^ k * W.φA d, ?_⟩
  rw [pow_succ', AlgHom.mul_apply, hd, map_mul, hw, hk]
  ring
private lemma exists_lA_eq_mul_ps_add_mul_ps_of_lt [IsDomain O] (W : LocWach PD LL O v n) (hR : RingP W) {s t : ℕ}
    (hst : s < t) : ∃ x ∈ W.AΔ, ∃ y ∈ W.AΔ, lA W ^ 1 = x * ps W s + y * ps W t := by
  obtain ⟨m, rfl⟩ : ∃ m, t = s + (m + 1) := ⟨t - s - 1, by omega⟩
  obtain ⟨e, he⟩ := exists_phiA_pow_succ_pi0_eq_qA_mul W hR m
  have hφt : (W.φA ^ (s + (m + 1))) W.π₀ = ps W s * (W.φA ^ s) e := by
    show (W.φA ^ (s + (m + 1))) W.π₀ = (W.φA ^ s) (qA W) * (W.φA ^ s) e
    rw [pow_add, AlgHom.mul_apply, he, map_mul]
  have hc : (W.φA ^ s) e ∈ W.AΔ := by
    apply mem_AΔ_of_ps_mul_mem_AΔ W hR s
    rw [← hφt]
    exact phiA_pow_mem_AΔ W _ (pi0_mem_AΔ W hR)
  refine ⟨-(W.φA ^ s) e, neg_mem hc, 1, one_mem _, ?_⟩
  have hpt : ps W (s + (m + 1)) = (W.φA ^ (s + (m + 1))) W.π₀ + lA W := by
    simp only [ps, qA, lA, map_add, map_natCast]
  rw [hpt, hφt]
  ring
end Formalism.MainNotions.UnusedSlot80.KF
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
namespace Formalism.MainNotions.UnusedSlot80.KF
theorem _root_.solution [IsDomain O] [NeZero n] (W : LocWach PD LL O v n) (hR : RingP W) :
    PsCoprime W := by
  intro s t hst
  refine ⟨1, ?_⟩
  rcases Nat.lt_or_gt_of_ne hst with h | h
  · exact exists_lA_eq_mul_ps_add_mul_ps_of_lt W hR h
  · obtain ⟨x, hx, y, hy, e⟩ := exists_lA_eq_mul_ps_add_mul_ps_of_lt W hR h
    exact ⟨y, hy, x, hx, by rw [e, add_comm]⟩
end Formalism.MainNotions.UnusedSlot80.KF
