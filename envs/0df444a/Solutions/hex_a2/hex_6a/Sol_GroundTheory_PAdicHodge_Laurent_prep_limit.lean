-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.prep_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:35:34.734401+00:00
-- url     : https://prove2.me/submissions/137e67f9-d371-4c01-8d4f-c812e2a9cd35

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Theorems.hex_9c.hex_84.Thm_GroundTheory_PAdicHodge_Laurent_prepInv_succ
import Theorems.hex_32.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_prepInv_all
import Theorems.hex_d5.hex_f0.Thm_GroundTheory_PAdicHodge_Laurent_tendsto_pow_succ_mul
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_f9.hex_ad.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_convergesAt
import Theorems.hex_96.hex_1c.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_gaussNorm_sub_le
import Theorems.hex_f7.hex_88.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_of_gaussNorm
import Theorems.hex_40.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_tendsto
import Theorems.hex_89.hex_e5.Thm_GroundTheory_PAdicHodge_Laurent_add_cmul
import Theorems.hex_07.hex_ae.Thm_GroundTheory_PAdicHodge_Laurent_cmul_add
import Theorems.hex_56.hex_d6.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_of_support
import Theorems.hex_f2.hex_f4.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_add_le
import Theorems.hex_e8.hex_83.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_eq_zero_iff
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_58.hex_14.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_single_zero_one
import Theorems.hex_60.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_comm
import Theorems.hex_f8.hex_b6.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_le
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {τ₁ τ₂ : ℝ} {L H : ℤ} {f : ℤ → K} {F₁ F₂ lam : ℝ}
variable (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hLH : L ≤ H) (h₁ : ConvergesAt f τ₁)
  (h₂ : ConvergesAt f τ₂) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂)
  (hL : ‖f L‖ * τ₁ ^ L = F₁) (hL' : ∀ i, ‖f i‖ * τ₁ ^ i ≤ F₁)
  (hH : ‖f H‖ * τ₂ ^ H = F₂) (hH' : ∀ i, ‖f i‖ * τ₂ ^ i ≤ F₂)
  (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
  (he₁ : gaussNorm (f - trunc f (Set.Icc L H)) τ₁ ≤ lam * F₁)
  (he₂ : gaussNorm (f - trunc f (Set.Icc L H)) τ₂ ≤ lam * F₂)
include hτ₁ hτ hLH h₁ h₂ hF₁ hF₂ hL hL' hH hH' hlam0 hlam1 he₁ he₂
set_option maxHeartbeats 1000000
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution : ∃ P u : ℤ → K, (∀ n, n < L ∨ H < n → P n = 0) ∧ ConvergesAt u τ₁ ∧
    ConvergesAt u τ₂ ∧ gaussNorm (u - Pi.single 0 1) τ₁ < 1 ∧
    gaussNorm (u - Pi.single 0 1) τ₂ < 1 ∧ f = cmul P u := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
  have inv := prepInv_all hτ₁ hτ hLH h₁ h₂ hF₁ hF₂ hL hL' hH hH' hlam0 hlam1 he₁ he₂
  have stp := fun k => (prepInv_succ hτ₁ hτ hLH h₁ h₂ hF₁ hF₂ hL hL' hH hH' hlam0 hlam1 he₁ he₂
    (inv k)).2
  set Pk : ℕ → ℤ → K := fun k => (prepSeq τ₁ τ₂ L H f k).1 with hPk
  set uk : ℕ → ℤ → K := fun k => (prepSeq τ₁ τ₂ L H f k).2 with huk
  have hPks : ∀ k n, n < L ∨ H < n → Pk k n = 0 := fun k => (inv k).1
  have hPc : ∀ k ρ, ConvergesAt (Pk k) ρ := fun k => convergesAt_of_support (hPks k)
  have hdPc : ∀ j ρ, ConvergesAt (Pk (j + 1) - Pk j) ρ := fun j ρ =>
    convergesAt_of_support (A := L) (B := H)
      (fun n (hn : n < L ∨ H < n) => by simp [hPks (j + 1) n hn, hPks j n hn]) ρ
  have hCP1 : UCauchy Pk τ₁ := UCauchy.of_gaussNorm hτ₁ (fun j => hdPc j τ₁)
    (squeeze_zero (fun _ => gaussNorm_nonneg hτ₁) (fun j => (stp j).1)
      (tendsto_pow_succ_mul hlam0 hlam1))
  have hu1 : ∀ k, ConvergesAt (uk k) τ₁ := fun k => (inv k).2.2.2.1
  have hu2 : ∀ k, ConvergesAt (uk k) τ₂ := fun k => (inv k).2.2.2.2.1
  have hCu1 : UCauchy uk τ₁ := UCauchy.of_gaussNorm hτ₁ (fun j => (hu1 (j + 1)).sub hτ₁ (hu1 j))
    (squeeze_zero (fun _ => gaussNorm_nonneg hτ₁) (fun j => by simpa using (stp j).2.2.1)
      (by simpa using tendsto_pow_succ_mul (F := 1) hlam0 hlam1))
  have hCu2 : UCauchy uk τ₂ := UCauchy.of_gaussNorm hτ₂ (fun j => (hu2 (j + 1)).sub hτ₂ (hu2 j))
    (squeeze_zero (fun _ => gaussNorm_nonneg hτ₂) (fun j => by simpa using (stp j).2.2.2)
      (by simpa using tendsto_pow_succ_mul (F := 1) hlam0 hlam1))
  set P := limSeq Pk
  set u := limSeq uk
  have hPs : ∀ n, n < L ∨ H < n → P n = 0 := fun n hn =>
    tendsto_nhds_unique (hCP1.tendsto hτ₁ n) (by simp only [hPks _ n hn]; exact tendsto_const_nhds)
  have hPcv : ∀ ρ, ConvergesAt P ρ := convergesAt_of_support hPs
  have hkP : ∀ k ρ, ConvergesAt (Pk k - P) ρ := fun k ρ =>
    convergesAt_of_support (A := L) (B := H)
      (fun n (hn : n < L ∨ H < n) => by simp [hPks k n hn, hPs n hn]) ρ
  have huc1 : ConvergesAt u τ₁ := hCu1.convergesAt hτ₁ hu1
  have huc2 : ConvergesAt u τ₂ := hCu2.convergesAt hτ₂ hu2
  have hδ : ∀ ρ, ConvergesAt (Pi.single 0 (1 : K)) ρ := convergesAt_single 0 1
  have hε0 : 0 < (1 - lam) / 2 := by linarith
  have hunit : ∀ ρ, 0 < ρ → UCauchy uk ρ → ConvergesAt u ρ → (∀ k, ConvergesAt (uk k) ρ) →
      (∀ k, gaussNorm (uk k - Pi.single 0 1) ρ ≤ lam) → gaussNorm (u - Pi.single 0 1) ρ < 1 := by
    intro ρ hρ hC hc hck hb
    obtain ⟨K₀, hK₀⟩ := hC.gaussNorm_sub_le hρ hε0
    have e : u - Pi.single 0 1 = (u - uk K₀) + (uk K₀ - Pi.single 0 1) := by abel
    rw [e]
    refine (gaussNorm_add_le hρ (hc.sub hρ (hck K₀)) ((hck K₀).sub hρ (hδ ρ))).trans_lt ?_
    exact max_lt ((hK₀ K₀ le_rfl).trans_lt (by linarith)) ((hb K₀).trans_lt hlam1)
  refine ⟨P, u, hPs, huc1, huc2, hunit τ₁ hτ₁ hCu1 huc1 hu1 (fun k => (inv k).2.2.2.2.2.1),
    hunit τ₂ hτ₂ hCu2 huc2 hu2 (fun k => (inv k).2.2.2.2.2.2.1), ?_⟩

  set D := f - cmul P u with hD
  have hDc : ConvergesAt D τ₁ := h₁.sub hτ₁ ((hPcv τ₁).cmul hτ₁ huc1)
  have hsmall : ∀ ε > 0, gaussNorm D τ₁ ≤ ε := by
    intro ε hε
    set C := gaussNorm P τ₁
    have hC0 : 0 ≤ C := gaussNorm_nonneg hτ₁
    obtain ⟨K1, hK1⟩ := hCP1.gaussNorm_sub_le hτ₁ hε
    obtain ⟨K2, hK2⟩ := hCu1.gaussNorm_sub_le hτ₁ (show 0 < ε / (C + 1) by positivity)
    obtain ⟨K3, hK3⟩ := eventually_atTop.1
      ((tendsto_pow_succ_mul (F := F₁) hlam0 hlam1).eventually (ge_mem_nhds hε))
    set k := max K1 (max K2 K3)
    have hk1 : gaussNorm (P - Pk k) τ₁ ≤ ε := hK1 k (le_max_left _ _)
    have hk2 : gaussNorm (u - uk k) τ₁ ≤ ε / (C + 1) := hK2 k (le_max_of_le_right (le_max_left _ _))
    have hk3 : gaussNorm (f - cmul (Pk k) (uk k)) τ₁ ≤ ε :=
      ((inv k).2.2.2.2.2.2.2.1).trans (hK3 k (le_max_of_le_right (le_max_right _ _)))
    have hukb : gaussNorm (uk k) τ₁ ≤ 1 := by
      have e : uk k = (uk k - Pi.single 0 1) + Pi.single 0 1 := by abel
      rw [e]
      refine (gaussNorm_add_le hτ₁ ((hu1 k).sub hτ₁ (hδ τ₁)) (hδ τ₁)).trans (max_le ?_ ?_)
      · exact ((inv k).2.2.2.2.2.1).trans hlam1.le
      · rw [gaussNorm_single_zero_one hτ₁]
    have hexp : D = (f - cmul (Pk k) (uk k)) + (cmul (Pk k - P) (uk k) + cmul P (uk k - u)) := by
      have e1 : cmul (Pk k) (uk k) = cmul P (uk k) + cmul (Pk k - P) (uk k) := by
        rw [← add_cmul hτ₁ (hPcv τ₁) (hkP k τ₁) (hu1 k)]; congr 1; abel
      have e2 : cmul P (uk k) = cmul P u + cmul P (uk k - u) := by
        rw [← cmul_add hτ₁ (hPcv τ₁) huc1 ((hu1 k).sub hτ₁ huc1)]; congr 1; abel
      rw [hD, e1, e2]; abel
    rw [hexp]
    have hc1 : ConvergesAt (cmul (Pk k - P) (uk k)) τ₁ :=
      (hkP k τ₁).cmul hτ₁ (hu1 k)
    have hc2 : ConvergesAt (cmul P (uk k - u)) τ₁ := (hPcv τ₁).cmul hτ₁ ((hu1 k).sub hτ₁ huc1)
    refine (gaussNorm_add_le hτ₁ (h₁.sub hτ₁ ((hPc k τ₁).cmul hτ₁ (hu1 k))) (hc1.add hτ₁ hc2)).trans
      (max_le hk3 ((gaussNorm_add_le hτ₁ hc1 hc2).trans (max_le ?_ ?_)))
    · refine (gaussNorm_cmul_le hτ₁ (hkP k τ₁) (hu1 k)).trans ?_
      rw [gaussNorm_sub_comm]
      calc gaussNorm (P - Pk k) τ₁ * gaussNorm (uk k) τ₁ ≤ ε * 1 :=
            mul_le_mul hk1 hukb (gaussNorm_nonneg hτ₁) hε.le
        _ = ε := mul_one ε
    · refine (gaussNorm_cmul_le hτ₁ (hPcv τ₁) ((hu1 k).sub hτ₁ huc1)).trans ?_
      rw [gaussNorm_sub_comm]
      calc C * gaussNorm (u - uk k) τ₁ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hk2 hC0
        _ ≤ ε := by rw [mul_div_assoc']; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hD0 : gaussNorm D τ₁ = 0 := by
    refine le_antisymm ?_ (gaussNorm_nonneg hτ₁)
    by_contra hpos
    push_neg at hpos
    have := hsmall (gaussNorm D τ₁ / 2) (by positivity)
    linarith
  have := (gaussNorm_eq_zero_iff hτ₁ hDc).1 hD0
  exact (sub_eq_zero.1 this)
end GroundTheory.PAdicHodge.Laurent
