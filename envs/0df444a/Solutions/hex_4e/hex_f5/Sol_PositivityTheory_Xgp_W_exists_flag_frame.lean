-- Prove2me | solution 1 for PositivityTheory.Xgp.W.exists_flag_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:35.258484+00:00
-- url     : https://prove2.me/submissions/fe50c4cb-16fd-420d-afe5-08706e64d4f2

import Mathlib
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Definitions.hex_76.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagFrame
import Theorems.hex_a6.hex_ec.Thm_PositivityTheory_Xgp_W_blk_some
import Theorems.hex_a3.hex_2d.Thm_PositivityTheory_Xgp_W_isPt_base
import Theorems.hex_2c.hex_2d.Thm_PositivityTheory_Xgp_W_hasVal_base
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_e9.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_coord_ne
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_01.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_frame_gen
import Theorems.hex_d6.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_map_mul_inv_map
import Theorems.hex_98.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlagModel_isUnit_det_g
import Theorems.hex_92.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlagModel_x_chart_ne
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_8c.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minor_stepCols_eq_zero
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_4b.hex_1f.Thm_PositivityTheory_Xgp_W_HasVal_inv
import Theorems.hex_f5.hex_f8.Thm_PositivityTheory_Xgp_W_HasVal_ne_zero
import Theorems.hex_27.hex_1b.Thm_PositivityTheory_Xgp_W_IsPt_coord_ne
import Theorems.hex_44.hex_62.Thm_PositivityTheory_Xgp_W_IsPt_le
import Theorems.hex_bb.hex_e3.Thm_PositivityTheory_Xgp_W_dual_sum
import Theorems.hex_34.hex_c6.Thm_PositivityTheory_Xgp_W_exists_hasVal_of_regAt
import Theorems.hex_22.hex_50.Thm_PositivityTheory_Xgp_W_exists_local_frame
import Theorems.hex_7e.hex_75.Thm_PositivityTheory_Xgp_W_hasVal_ratio
import Theorems.hex_0b.hex_2a.Thm_PositivityTheory_Xgp_W_hasVal_valO
import Theorems.hex_39.hex_df.Thm_PositivityTheory_Xgp_W_isLocalRing_regO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace PositivityTheory.Xgp.W
theorem _root_.solution (τ : Ψ) {z : (Σ k, ι k) → L} (hz : IsPt y z) {F : FrameData ι Ψ N M.Ω M.blk}
    (hF : M.IsFrame F) (hG : M.GoodAt F (mCoordIdeal (basePart M.blk z))) :
    ∃ (b : Matrix (Fin N) (Fin N) Φ) (H H' : Matrix (Fin N) (Fin N) (regO y z)), IsBlockDiag j b ∧
      b.BlockTriangular id ∧ (∀ a, b a a ≠ 0) ∧ IsBlockDiag j H ∧ H' * H = 1 ∧
      (F.T τ).map (algebraMap M.Ω Φ) * H.map (regO y z).subtype = M.g τ * b := by
  haveI := isLocalRing_regO hz
  let am := algebraMap M.Ω Φ
  let h := (F.T τ)⁻¹.map am * M.g τ
  have hTh : (F.T τ).map am * h = M.g τ := CPts.map_mul_inv_map am (hF.1 τ).2 _
  have hhb : IsBlockDiag j h := (((hF.1 τ).1.inv (hF.1 τ).2.isUnit).map am).mul (M.g_block τ)
  have hhd : h.det ≠ 0 := fun e => (M.isUnit_det_g τ).ne_zero (by rw [← hTh, det_mul, e, mul_zero])
  have hu : ∀ q I, am (F.u q I) ∈ regO y z := fun q I =>
    (exists_hasVal_of_regAt (hG.2.1 q I).1).imp fun _ => hasVal_base M
  have hu' : ∀ I q, am (F.u' I q) ∈ regO y z := fun I q =>
    (exists_hasVal_of_regAt (hG.2.1 q I).2).imp fun _ => hasVal_base M
  obtain ⟨b, hb, hbt, hbd, hO, hO'⟩ := exists_local_frame (regO y z) M.j_le h hhb hhd fun i hi => by
    obtain ⟨k, hk⟩ := blk_some M τ hi
    obtain ⟨c, hc⟩ := hz.1 k
    have hyc := hz.coord_ne hc
    have hdet : am (detFac j i (F.T τ)) ≠ 0 :=
      (map_ne_zero am).2 (CPts.detFac_ne_zero M.j_le i (hF.1 τ).1 (hF.1 τ).2)
    have hE : am (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b (τ, i) k') ≠ 0 := (map_ne_zero am).2
      (Finset.prod_ne_zero_iff.2 fun k' _ => zpow_ne_zero _ (M.x_chart_ne (isPt_base M hz).le hG k'))
    let η := am (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b (τ, i) k') / (am (detFac j i (F.T τ)) * y ⟨k, c⟩)
    have rel : ∀ m, η * ∑ I, am (F.u ⟨k, m⟩ I) * minorIJ h I (stepCols N j i) = y ⟨k, m⟩ / y ⟨k, c⟩ := fun m => by
      have := CPts.frame_gen M hF (RingHom.id Φ) hk m hhb isBlockDiag_one blockTriangular_one
        (by rw [mul_one]; exact hTh)
      simp only [RingHom.id_apply, Matrix.one_apply_eq, Finset.prod_const_one, mul_one] at this
      simp only [η]
      rw [div_mul_eq_mul_div, ← this]
      exact mul_div_mul_left _ _ hdet
    have hO : ∀ I, η * minorIJ h I (stepCols N j i) ∈ regO y z := fun I => by
      by_cases hI : IsStepRows N j i I
      · rw [← dual_sum i (fun m I => am (F.u ⟨k, m⟩ I)) (fun I m => am (F.u' I ⟨k, m⟩)) (fun I I' h1 h2 => by
          have := congrArg am (hF.2.2.1 (τ, i) k hk I I' h1 h2)
          rw [map_sum] at this
          simp only [map_mul] at this
          rw [this]
          split_ifs <;> simp) (fun I => minorIJ h I (stepCols N j i))
          (fun I hI => minor_stepCols_eq_zero M.j_le h I hhb hI) I hI, Finset.mul_sum]
        refine sum_mem fun m _ => ?_
        rw [mul_left_comm, rel]
        exact mul_mem (hu' _ _) ⟨_, hasVal_ratio hz m c hc⟩
      · rw [minor_stepCols_eq_zero M.j_le h I hhb hI, mul_zero]; exact zero_mem _
    refine ⟨η, div_ne_zero hE (mul_ne_zero hdet hyc), hO, ?_⟩
    have h1 : ∑ I, (⟨_, hu ⟨k, c⟩ I⟩ : regO y z) * ⟨_, hO I⟩ = 1 := Subtype.ext (by
      have := rel c
      rw [div_self hyc, Finset.mul_sum] at this
      simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Subring.coe_one]
      rw [← this]
      exact Finset.sum_congr rfl fun I _ => by ring)
    have h2 := congrArg (valO hz) h1
    rw [map_sum, map_one] at h2
    obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2.trans_ne one_ne_zero)
    rw [map_mul] at hI
    have h3 := hasVal_valO hz ⟨_, hO I⟩
    exact ⟨I, h3.ne_zero hz (right_ne_zero_of_mul hI), _, h3.inv hz (right_ne_zero_of_mul hI)⟩
  have hd : (h * b).det ≠ 0 := by
    rw [det_mul, det_of_upperTriangular hbt]
    exact mul_ne_zero hhd (Finset.prod_ne_zero_iff.2 fun a _ => hbd a)
  let H : Matrix (Fin N) (Fin N) (regO y z) := Matrix.of fun a c => ⟨_, hO a c⟩
  let H' : Matrix (Fin N) (Fin N) (regO y z) := Matrix.of fun a c => ⟨_, hO' a c⟩
  have e1 : H.map (regO y z).subtype = h * b := by ext; rfl
  have e2 : H'.map (regO y z).subtype = (h * b)⁻¹ := by ext; rfl
  refine ⟨b, H, H', hb, hbt, hbd, fun a c e => Subtype.ext ((hhb.mul hb) a c e), ?_, ?_⟩
  · refine Matrix.map_injective (f := (regO y z).subtype) Subtype.val_injective ?_
    show (H' * H).map _ = (1 : Matrix (Fin N) (Fin N) (regO y z)).map _
    rw [Matrix.map_mul, e1, e2, Matrix.nonsing_inv_mul _ hd.isUnit, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [e1, ← Matrix.mul_assoc, hTh]
end PositivityTheory.Xgp.W
