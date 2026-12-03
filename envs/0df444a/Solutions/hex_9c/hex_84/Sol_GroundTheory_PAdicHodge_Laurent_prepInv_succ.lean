-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.prepInv_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:50:51.409916+00:00
-- url     : https://prove2.me/submissions/8ab7df09-43b8-42c5-b76c-0c64f0e6114a

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Theorems.hex_76.hex_c6.Thm_GroundTheory_PAdicHodge_Laurent_dominant_of_perturb
import Theorems.hex_2f.hex_a5.Thm_GroundTheory_PAdicHodge_Laurent_wdiv_spec
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_25.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_neg
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_89.hex_e5.Thm_GroundTheory_PAdicHodge_Laurent_add_cmul
import Theorems.hex_07.hex_ae.Thm_GroundTheory_PAdicHodge_Laurent_cmul_add
import Theorems.hex_35.hex_41.Thm_GroundTheory_PAdicHodge_Laurent_cmul_comm
import Theorems.hex_c1.hex_79.Thm_GroundTheory_PAdicHodge_Laurent_cmul_neg
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one
import Theorems.hex_56.hex_d6.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_of_support
import Theorems.hex_f2.hex_f4.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_add_le
import Theorems.hex_10.hex_a9.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_eq_of_dominant
import Theorems.hex_ff.hex_2a.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_neg
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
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
theorem _root_.solution {k : ℕ} (hk : PrepInv τ₁ τ₂ L H f F₁ F₂ lam k) :
    PrepInv τ₁ τ₂ L H f F₁ F₂ lam (k + 1) ∧
    gaussNorm ((prepSeq τ₁ τ₂ L H f (k + 1)).1 - (prepSeq τ₁ τ₂ L H f k).1) τ₁ ≤
      lam ^ (k + 1) * F₁ ∧
    gaussNorm ((prepSeq τ₁ τ₂ L H f (k + 1)).1 - (prepSeq τ₁ τ₂ L H f k).1) τ₂ ≤
      lam ^ (k + 1) * F₂ ∧
    gaussNorm ((prepSeq τ₁ τ₂ L H f (k + 1)).2 - (prepSeq τ₁ τ₂ L H f k).2) τ₁ ≤ lam ^ (k + 1) ∧
    gaussNorm ((prepSeq τ₁ τ₂ L H f (k + 1)).2 - (prepSeq τ₁ τ₂ L H f k).2) τ₂ ≤ lam ^ (k + 1) := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
  obtain ⟨hs, hb1, hb2, hu1, hu2, hv1, hv2, hd1, hd2⟩ := hk
  set P := (prepSeq τ₁ τ₂ L H f k).1 with hPdef
  set u := (prepSeq τ₁ τ₂ L H f k).2 with hudef
  set P₀ := trunc f (Set.Icc L H)
  set e := f - cmul P u with hedef
  have hP₀s : ∀ n, n < L ∨ H < n → P₀ n = 0 := fun n hn => by
    have : n ∉ Set.Icc L H := fun hm => by simp only [Set.mem_Icc] at hm; omega
    simp [P₀, trunc, Set.indicator_of_notMem this]
  have hδs : ∀ n, n < L ∨ H < n → (P - P₀) n = 0 := fun n hn => by
    simp [hs n hn, hP₀s n hn]
  have hP₀L : P₀ L = f L := by simp [P₀, trunc, Set.indicator_of_mem (show L ∈ Set.Icc L H from ⟨le_rfl, hLH⟩)]
  have hP₀H : P₀ H = f H := by simp [P₀, trunc, Set.indicator_of_mem (show H ∈ Set.Icc L H from ⟨hLH, le_rfl⟩)]

  have hdom1 := dominant_of_perturb (P₀ := P₀) (P := P) (N := L) hτ₁ (by rw [hP₀L]; exact hL) hF₁
    (fun i => ((mul_le_mul_of_nonneg_right (norm_trunc_le _ i) (by positivity))).trans (hL' i))
    (fun i => ((convergesAt_of_support hδs τ₁).le_gaussNorm i).trans_lt
      (hb1.trans_lt (by nlinarith)))
  have hdom2 := dominant_of_perturb (P₀ := P₀) (P := P) (N := H) hτ₂ (by rw [hP₀H]; exact hH) hF₂
    (fun i => ((mul_le_mul_of_nonneg_right (norm_trunc_le _ i) (by positivity))).trans (hH' i))
    (fun i => ((convergesAt_of_support hδs τ₂).le_gaussNorm i).trans_lt
      (hb2.trans_lt (by nlinarith)))
  have hPL : P L ≠ 0 := fun h0 => by
    have := hdom1.1; rw [h0, norm_zero, zero_mul] at this; linarith
  have hPH : P H ≠ 0 := fun h0 => by
    have := hdom2.1; rw [h0, norm_zero, zero_mul] at this; linarith
  have hin : ∀ i, ‖P i‖ * τ₁ ^ i ≤ ‖P L‖ * τ₁ ^ L := fun i => by rw [hdom1.1]; exact hdom1.2 i
  have hout : ∀ i, ‖P i‖ * τ₂ ^ i ≤ ‖P H‖ * τ₂ ^ H := fun i => by rw [hdom2.1]; exact hdom2.2 i
  have hG1 : gaussNorm P τ₁ = F₁ := by rw [gaussNorm_eq_of_dominant hs hin, hdom1.1]
  have hG2 : gaussNorm P τ₂ = F₂ := by rw [gaussNorm_eq_of_dominant hs hout, hdom2.1]
  have hPc : ∀ ρ, ConvergesAt P ρ := convergesAt_of_support hs
  have he1 : ConvergesAt e τ₁ := h₁.sub hτ₁ ((hPc τ₁).cmul hτ₁ hu1)
  have he2 : ConvergesAt e τ₂ := h₂.sub hτ₂ ((hPc τ₂).cmul hτ₂ hu2)
  have hhyp : DivHyp τ₁ τ₂ L H P e := ⟨hτ₁, hτ, hLH, hs, hPL, hPH, hin, hout, he1, he2⟩
  obtain ⟨hq1, hq2, hrs, hediv, hqb1, hqb2, hrb1, hrb2⟩ := wdiv_spec hhyp
  set q := (wdiv τ₁ τ₂ L H P e).1
  set r := (wdiv τ₁ τ₂ L H P e).2
  rw [hG1, hG2] at hqb1 hqb2 hrb1 hrb2
  set M := max (gaussNorm e τ₁ / F₁) (gaussNorm e τ₂ / F₂) with hM
  have hM0 : 0 ≤ M := le_max_of_le_left (div_nonneg (gaussNorm_nonneg hτ₁) hF₁.le)
  have hMk : M ≤ lam ^ (k + 1) := max_le ((div_le_iff₀ hF₁).2 hd1) ((div_le_iff₀ hF₂).2 hd2)
  have hpow : lam ^ (k + 1) ≤ lam := pow_le_of_le_one hlam0 hlam1.le (by omega)
  have hMlam : M ≤ lam := hMk.trans hpow
  have hrc : ∀ ρ, ConvergesAt r ρ := convergesAt_of_support hrs
  have hnext : prepSeq τ₁ τ₂ L H f (k + 1) = (P + r, u + q) := rfl

  have hδ1 := convergesAt_single 0 (1 : K) τ₁
  have herr : f - cmul (P + r) (u + q) = -(cmul r ((u - Pi.single 0 1) + q)) := by
    have e1 : cmul (P + r) (u + q) = cmul P u + cmul P q + cmul r (u + q) := by
      rw [add_cmul hτ₁ (hPc τ₁) (hrc τ₁) (hu1.add hτ₁ hq1), cmul_add hτ₁ (hPc τ₁) hu1 hq1]
    have e2 : cmul r ((u - Pi.single 0 1) + q) = cmul r (u + q) - r := by
      rw [show (u - Pi.single 0 1) + q = (u + q) + -Pi.single 0 1 by abel,
        cmul_add hτ₁ (hrc τ₁) (hu1.add hτ₁ hq1) hδ1.neg, cmul_neg, cmul_single_zero_one]
      abel
    have e3 : e = cmul P q + r := by rw [hediv, cmul_comm]
    rw [e1, e2]
    have : f = e + cmul P u := by rw [hedef]; abel
    rw [this, e3]; abel
  have hw1 : ConvergesAt ((u - Pi.single 0 1) + q) τ₁ := (hu1.sub hτ₁ hδ1).add hτ₁ hq1
  have hw2 : ConvergesAt ((u - Pi.single 0 1) + q) τ₂ :=
    (hu2.sub hτ₂ (convergesAt_single 0 1 τ₂)).add hτ₂ hq2
  have hwb1 : gaussNorm ((u - Pi.single 0 1) + q) τ₁ ≤ lam :=
    (gaussNorm_add_le hτ₁ (hu1.sub hτ₁ hδ1) hq1).trans (max_le hv1 (hqb1.trans hMlam))
  have hwb2 : gaussNorm ((u - Pi.single 0 1) + q) τ₂ ≤ lam :=
    (gaussNorm_add_le hτ₂ (hu2.sub hτ₂ (convergesAt_single 0 1 τ₂)) hq2).trans
      (max_le hv2 (hqb2.trans hMlam))
  have hrb1' : gaussNorm r τ₁ ≤ lam ^ (k + 1) * F₁ := hrb1.trans (by nlinarith)
  have hrb2' : gaussNorm r τ₂ ≤ lam ^ (k + 1) * F₂ := hrb2.trans (by nlinarith)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro n hn; rw [hnext]; simp [hs n hn, hrs n hn]
  · rw [hnext, show P + r - P₀ = (P - P₀) + r by abel]
    exact (gaussNorm_add_le hτ₁ (convergesAt_of_support hδs τ₁) (hrc τ₁)).trans
      (max_le hb1 (hrb1'.trans (by nlinarith)))
  · rw [hnext, show P + r - P₀ = (P - P₀) + r by abel]
    exact (gaussNorm_add_le hτ₂ (convergesAt_of_support hδs τ₂) (hrc τ₂)).trans
      (max_le hb2 (hrb2'.trans (by nlinarith)))
  · rw [hnext]; exact hu1.add hτ₁ hq1
  · rw [hnext]; exact hu2.add hτ₂ hq2
  · rw [hnext, show u + q - Pi.single 0 1 = (u - Pi.single 0 1) + q by abel]; exact hwb1
  · rw [hnext, show u + q - Pi.single 0 1 = (u - Pi.single 0 1) + q by abel]; exact hwb2
  · rw [hnext]
    show gaussNorm (f - cmul (P + r) (u + q)) τ₁ ≤ lam ^ (k + 1 + 1) * F₁
    rw [herr, gaussNorm_neg]
    calc gaussNorm (cmul r ((u - Pi.single 0 1) + q)) τ₁
        ≤ gaussNorm r τ₁ * gaussNorm ((u - Pi.single 0 1) + q) τ₁ :=
          gaussNorm_cmul_le hτ₁ (hrc τ₁) hw1
      _ ≤ (lam ^ (k + 1) * F₁) * lam :=
          mul_le_mul hrb1' hwb1 (gaussNorm_nonneg hτ₁) (by positivity)
      _ = lam ^ (k + 1 + 1) * F₁ := by ring
  · rw [hnext]
    show gaussNorm (f - cmul (P + r) (u + q)) τ₂ ≤ lam ^ (k + 1 + 1) * F₂
    rw [herr, gaussNorm_neg]
    calc gaussNorm (cmul r ((u - Pi.single 0 1) + q)) τ₂
        ≤ gaussNorm r τ₂ * gaussNorm ((u - Pi.single 0 1) + q) τ₂ :=
          gaussNorm_cmul_le hτ₂ (hrc τ₂) hw2
      _ ≤ (lam ^ (k + 1) * F₂) * lam :=
          mul_le_mul hrb2' hwb2 (gaussNorm_nonneg hτ₂) (by positivity)
      _ = lam ^ (k + 1 + 1) * F₂ := by ring
  · rw [hnext, show P + r - P = r by abel]; exact hrb1'
  · rw [hnext, show P + r - P = r by abel]; exact hrb2'
  · rw [hnext, show u + q - u = q by abel]; exact hqb1.trans hMk
  · rw [hnext, show u + q - u = q by abel]; exact hqb2.trans hMk
end GroundTheory.PAdicHodge.Laurent
