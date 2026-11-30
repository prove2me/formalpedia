-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.bound2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:07:17.55635+00:00
-- url     : https://prove2.me/submissions/a0419f23-4d19-482f-8c75-21cdb20f7c15

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_dd.hex_b4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_num2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_98.hex_81.Thm_Formalism_MainNotions_CrystallineLiftingInputs_rem_2
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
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



set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution (hπ : W.π₀ ∈ W.AΔ)
    (h1 : ∀ k : ℕ, ∃ a ∈ W.AΔ, ∃ b ∈ W.AΔ,
      Formalism.MainNotions.LiftingTheory.pk W k = ((PD.p : ℕ) : LetA O n) * a + W.π₀ ^ (PD.p ^ k) * b)
    (h2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (hl : 11 ≤ PD.p) {X σ : ℕ} (y : ℕ) (hσ : σ = ⌈(X : ℝ) / ((PD.p : ℝ) - 1) ^ 2 + 1⌉₊) :
    ∃ α ∈ W.AΔ, ∃ β ∈ W.AΔ, ((PD.p : ℕ) : LetA O n) ^ σ * ((W.φA ^ 2) W.π₀) ^ y =
      ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * α + Formalism.MainNotions.CrystallineLiftingInputs.fMX W 1 X * β := by
  have hφy : ((W.φA ^ 2) W.π₀) ^ y ∈ W.AΔ := W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W hπ 2) _
  have hL : ∀ k, ((PD.p : ℕ) : LetA O n) ^ k ∈ W.AΔ := fun k => W.AΔ.pow_mem (W.AΔ.natCast_mem _) _
  by_cases hle : Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y ≤ σ
  · refine ⟨((PD.p : ℕ) : LetA O n) ^ (σ - Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y) * ((W.φA ^ 2) W.π₀) ^ y,
      W.AΔ.mul_mem (hL _) hφy, 0, W.AΔ.zero_mem, ?_⟩
    rw [mul_zero, add_zero, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
  push Not at hle
  have hy : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with rfl | h
    · exfalso; simp [Formalism.MainNotions.CrystallineLiftingInputs.eY] at hle
    · exact h
  obtain ⟨u, hu, -, -, -, hφ⟩ := h2 2 y
  obtain ⟨a, ha, b, hb, hp1⟩ := h1 1
  have hq : Formalism.MainNotions.LiftingTheory.qp W ∈ W.AΔ := Formalism.MainNotions.LiftingTheory.lifta_qΔ W hπ

  set d0 : LetA O n := ∑ i ∈ Finset.range PD.p, W.π₀ ^ i * Formalism.MainNotions.LiftingTheory.qp W ^ (PD.p - 1 - i)
  have hd0 : d0 ∈ W.AΔ := W.AΔ.sum_mem fun i _ => W.AΔ.mul_mem (W.AΔ.pow_mem hπ _) (W.AΔ.pow_mem hq _)
  have hd : W.π₀ ^ PD.p = Formalism.MainNotions.LiftingTheory.qp W ^ PD.p - ((PD.p : ℕ) : LetA O n) * d0 := by
    have e := geom_sum₂_mul W.π₀ (Formalism.MainNotions.LiftingTheory.qp W) PD.p
    have : W.π₀ - Formalism.MainNotions.LiftingTheory.qp W = -((PD.p : ℕ) : LetA O n) := by simp [Formalism.MainNotions.LiftingTheory.qp]
    rw [this] at e
    linear_combination -e
  rw [pow_one] at hp1
  have hp1' : Formalism.MainNotions.LiftingTheory.pk W 1 = b * Formalism.MainNotions.LiftingTheory.qp W ^ PD.p + ((PD.p : ℕ) : LetA O n) * (a - d0 * b) := by
    rw [hp1, hd]; ring
  have hE : a - d0 * b ∈ W.AΔ := W.AΔ.sub_mem ha (W.AΔ.mul_mem hd0 hb)
  set c' := Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y - σ
  have hc : c' + (X - 1) / PD.p ≤ (PD.p - 1) * y := by
    have := num2 PD.p y X hl (by rw [← hσ]; exact hle)
    rw [← hσ] at this
    exact this
  have hmem := Formalism.MainNotions.CrystallineLiftingInputs.rem_2 (R := ↥W.AΔ) PD.p (by omega) ⟨W.π₀, hπ⟩ ⟨Formalism.MainNotions.LiftingTheory.qp W, hq⟩ ⟨b, hb⟩
    ⟨a - d0 * b, hE⟩ y X c' hy hc
  obtain ⟨a', b', hab⟩ := Ideal.mem_span_pair.1 hmem
  have hab' := congrArg (fun x : ↥W.AΔ => (x : LetA O n)) hab
  push_cast at hab'
  refine ⟨u * a', W.AΔ.mul_mem hu a'.2, ((PD.p : ℕ) : LetA O n) ^ σ * u * b',
    W.AΔ.mul_mem (W.AΔ.mul_mem (hL σ) hu) b'.2, ?_⟩
  have hprod : ∏ k ∈ Finset.range 2, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * y) =
      Formalism.MainNotions.LiftingTheory.pk W 0 ^ ((PD.p - 1) * y) * Formalism.MainNotions.LiftingTheory.pk W 1 ^ ((PD.p - 1) * y) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
  have hp0 : Formalism.MainNotions.LiftingTheory.pk W 0 = Formalism.MainNotions.LiftingTheory.qp W := by simp [Formalism.MainNotions.LiftingTheory.pk]
  have hpow : W.π₀ ^ y * (Formalism.MainNotions.LiftingTheory.pk W 0 ^ ((PD.p - 1) * y) * Formalism.MainNotions.LiftingTheory.pk W 1 ^ ((PD.p - 1) * y)) =
      (W.π₀ * Formalism.MainNotions.LiftingTheory.qp W ^ (PD.p - 1) *
        (b * Formalism.MainNotions.LiftingTheory.qp W ^ PD.p + ((PD.p : ℕ) : LetA O n) * (a - d0 * b)) ^ (PD.p - 1)) ^ y := by
    rw [hp0, hp1', mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
  have hexp : ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y =
      ((PD.p : ℕ) : LetA O n) ^ σ * ((PD.p : ℕ) : LetA O n) ^ c' := by
    rw [← pow_add]; congr 1; omega
  rw [hφ, hprod, mul_assoc u, hpow, ← hab', hexp, Formalism.MainNotions.CrystallineLiftingInputs.fMX, pow_one]
  ring
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
