-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.metric_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:07:15.163479+00:00
-- url     : https://prove2.me/submissions/0f7d3de6-fee5-4d1c-bb21-0d0dc2cbb782

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Definitions.hex_52.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirst
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_55.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagFrameAtGoodPointStatement
import Definitions.hex_ab.hex_c2.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCCovSelf
import Theorems.hex_aa.hex_59.Thm_PositivityTheory_Xgp_c_cov_self_trans_eq
import Theorems.hex_de.hex_4c.Thm_PositivityTheory_Xgp_c_cov_self_log_refNorm_congr
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_c4.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_detFac_ne_zero
import Theorems.hex_36.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_valAt_orbit
import Theorems.hex_16.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_trans_unit
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_37.hex_b0.Thm_PositivityTheory_Xgp_c_cov_self_rel0C
import Theorems.hex_c6.hex_5a.Thm_PositivityTheory_Xgp_c_cov_self_relC
import Theorems.hex_a4.hex_1a.Thm_PositivityTheory_Xgp_c_cov_self_rhoC_ne
import Theorems.hex_39.hex_bb.Thm_PositivityTheory_Xgp_c_cov_self_ups_ne
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_cov_self
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ}
namespace PositivityTheory.Xgp.c_cov_self
theorem _root_.solution [Fintype Ψ] [DecidableEq Ψ] (M : FlagModel y Ψ N j) (z : (Σ k, ι k) → ℂ)
    (hz : z ∈ mcPts (mCoordIdeal y)) (z₀ : (Σ k, ι k) → ℂ) (F' F : FrameData ι Ψ N M.Ω M.blk)
    (h' : M.IsFrame F') (h : M.IsFrame F) (g' : M.GoodAt F' (mCoordIdeal (basePart M.blk z)))
    (g : M.GoodAt F (mCoordIdeal (basePart M.blk z))) (ho : SameOrbit (basePart M.blk z₀) (basePart M.blk z))
    (p : Ψ × Fin N) (H : Matrix (Fin N) (Fin N) ℂ) (hH : IsBlockDiag j H) (e' : M.ExactAt F' p z H)
    (e : M.ExactAt F p z₀ ((idCover M).trans F' F (basePart M.blk z) p.1 * H)) :
    Real.log ((fsHerm ι (M.dy p)).h z) + M.upsLog F' p z =
      Real.log ((fsHerm ι (M.dy p)).h z₀) + M.upsLog F p z₀ +
        Real.log ‖detFac j p.2 ((idCover M).trans F' F (basePart M.blk z) p.1)‖ := by
  have hzb := CPts.base_mem M hz
  have hT := FibreCount.trans_unit (idCover M) hzb h' h g' g p.1
  have hd := CPts.detFac_ne_zero M.j_le p.2 hT.1 hT.2
  have hρ := rhoC_ne g g' p
  have hval : ∀ s, valAt M.x s (basePart M.blk z₀) = valAt M.x s (basePart M.blk z) := valAt_orbit ho hzb
  rw [trans_eq] at hd e ⊢
  set dd := detFac j p.2 (valMat M.x (basePart M.blk z) ((F.T p.1)⁻¹ * F'.T p.1)) with hdd
  set ρ := rhoC M F F' p (basePart M.blk z) with hρd
  obtain ⟨c, hc, hco⟩ := ho
  have hρc : ρ = ∏ k, c k ^ M.b p k := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1 := e.1 k
    rw [hco] at h1
    rw [e'.1 k, one_div, ← eq_inv_of_mul_eq_one_left h1]
  let t : K → ℂ := fun k => if hk : ∀ p', M.blk p' ≠ some k then c ⟨k, hk⟩ else
    if M.blk p = some k then ρ / dd else 1
  have ht : ∀ k, t k ≠ 0 := fun k => by
    simp only [t]
    split_ifs
    · exact hc _
    · exact div_ne_zero hρ hd
    · exact one_ne_zero
  have e1 : refNorm (M.dy p) z₀ = refNorm (M.dy p) fun q => t q.1 * z q := by
    refine log_refNorm_congr fun k hk m => ?_
    by_cases hb : ∀ p', M.blk p' ≠ some k
    · simp only [t, dif_pos hb]
      exact congrFun hco ⟨⟨k, hb⟩, m⟩
    · have hp : M.blk p = some k := by
        by_contra hp
        exact hk (by simp only [FlagModel.dy, dif_neg hb, if_neg hp])
      simp only [t, dif_neg hb, if_pos hp]
      have r := relC hzb h h' g g' hp H hH m
      rw [e.2 k hp m, e'.2 k hp m]
      simp only [hval]
      rw [← hdd, ← hρd] at r
      field_simp
      linear_combination r
  have e2 : (∏ k, ‖t k‖ ^ M.dy p k) = ‖ρ‖⁻¹ * (M.blk p).elim 1 fun _ => ‖ρ‖ / ‖dd‖ := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => ∀ p', M.blk p' ≠ some k)]
    congr 1
    · rw [hρc, norm_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr (by congr; exact Subsingleton.elim _ _) fun k _ => ?_
      simp only [t, FlagModel.dy, dif_pos k.2, _root_.zpow_neg, norm_zpow]
    · cases hp : M.blk p with
      | none =>
        refine Finset.prod_eq_one fun k _ => ?_
        have : M.blk p ≠ some k.1 := by rw [hp]; simp
        simp only [FlagModel.dy, dif_neg k.2, if_neg this, _root_.zpow_zero]
      | some k₀ =>
        have hk₀ : ¬ ∀ p', M.blk p' ≠ some k₀ := fun e => e p hp
        rw [Finset.prod_eq_single ⟨k₀, hk₀⟩]
        · simp only [t, FlagModel.dy, dif_neg hk₀, if_pos hp, _root_.zpow_one, norm_div, Option.elim_some]
        · intro k _ hk
          have : M.blk p ≠ some k.1 := fun e => hk (Subtype.ext (Option.some.inj (e.symm.trans hp)))
          simp only [FlagModel.dy, dif_neg k.2, if_neg this, _root_.zpow_zero]
        · simp
  have e3 := (fsHerm ι (M.dy p)).smul t z ht
  have hpos := (fsHerm ι (M.dy p)).pos z hz.1
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  have hdn : 0 < ‖dd‖ := norm_pos_iff.2 hd
  have e4 : (fsHerm ι (M.dy p)).h z₀ =
      (‖ρ‖⁻¹ * (M.blk p).elim 1 fun _ => ‖ρ‖ / ‖dd‖) * (fsHerm ι (M.dy p)).h z := by
    rw [← e2]; exact e1.trans e3
  rw [e4]
  unfold FlagModel.upsLog
  cases hp : M.blk p with
  | none =>
    have r := congrArg (fun w => Real.log ‖w‖) (rel0C hzb h h' g g' hp)
    have u1 := norm_pos_iff.2 (ups_ne hzb g hp)
    have u2 := norm_pos_iff.2 (ups_ne hzb g' hp)
    simp only [← hdd, ← hρd, norm_mul] at r
    rw [Real.log_mul hdn.ne' u1.ne', Real.log_mul hρn.ne' u2.ne'] at r
    simp only [Option.elim_none, mul_one, hval]
    rw [Real.log_mul (inv_pos.2 hρn).ne' hpos.ne', Real.log_inv]
    linarith
  | some k =>
    simp only [Option.elim_some]
    rw [← mul_div_assoc, inv_mul_cancel₀ hρn.ne', Real.log_mul (one_div_pos.2 hdn).ne' hpos.ne', one_div,
      Real.log_inv]
    ring
end PositivityTheory.Xgp.c_cov_self
