-- Prove2me | solution 1 for GlobalTheory.PeriodSpan.mem_span_periods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:29:19.323009+00:00
-- url     : https://prove2.me/submissions/95971821-bd59-4c99-bc7b-ca5e74a60303

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_a2.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemRealSpanPeriodsOfCharacterKernel
import Theorems.hex_7e.hex_54.Thm_GlobalTheory_PeriodSpan_eq_of_exp_mul_eq
import Theorems.hex_f6.hex_85.Thm_GlobalTheory_PeriodSpan_exists_block_solution
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
open GlobalTheory GlobalTheory.PeriodSpan
namespace GlobalTheory.PeriodSpan
theorem _root_.solution : ∀ (g n : ℕ) (S : Finset (Fin g)) (h τ : Matrix (Fin g) (Fin g) ℂ) (p : (Fin g ⊕ Fin g → ℤ) →+ (Fin g → ℂ)) (ℓ : Fin g → (Fin g → ℂ) →ₗ[ℂ] ℂ), 0 < n → (τ.map Complex.im).PosDef → (∀ k, h.mulVec (p (Pi.single (.inl k) 1)) = Pi.single k 1 ∧ h.mulVec (p (Pi.single (.inr k) 1)) = τ.mulVec (Pi.single k 1)) → (∀ k ∈ S, ∀ k' ∈ S, ∀ s : ℂ, Complex.exp (ℓ k (s • p (Pi.single (.inl k') 1))) = eTwoPi (n * s * if k' = k then 1 else 0)) → (∀ u : Fin g ⊕ Fin g → ℤ, (∀ k ∈ S, u (.inr k) = 0) → ∀ k ∈ S, Complex.exp (ℓ k (p u)) = 1) → ∀ z : Fin g → ℂ, (∀ k ∈ S, ℓ k z = 0) → z ∈ Submodule.span ℝ {q | ∃ u : Fin g ⊕ Fin g → ℤ, (∀ k ∈ S, u (.inr k) = 0) ∧ q = p u} := by
  classical
  intro g n S h τ p ℓ hn hτ hp hℓ hu z hz
  set R := Submodule.span ℝ {q | ∃ u : Fin g ⊕ Fin g → ℤ, (∀ k ∈ S, u (.inr k) = 0) ∧ q = p u}
    with hR
  set e : Fin g → Fin g → ℂ := fun k => p (Pi.single (.inl k) 1) with he
  set f : Fin g → Fin g → ℂ := fun k => p (Pi.single (.inr k) 1) with hf
  have hhe : ∀ k, h.mulVec (e k) = Pi.single k 1 := fun k => (hp k).1
  have hhf : ∀ k, h.mulVec (f k) = τ.mulVec (Pi.single k 1) := fun k => (hp k).2
  have hinj : Function.Injective h.mulVec := by
    have hM : h * (Matrix.of fun i k => e k i) = 1 := by
      ext i k
      have := congrFun (hhe k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply]
        using this
    have hM' := mul_eq_one_comm.mp hM
    intro x y hxy
    have := congrArg (Matrix.of fun i k => e k i).mulVec hxy
    simpa [Matrix.mulVec_mulVec, hM'] using this
  have hℓe : ∀ k ∈ S, ∀ k' ∈ S, ℓ k (e k') =
      2 * Real.pi * Complex.I * n * if k' = k then 1 else 0 := by
    intro k hk k' hk'
    refine eq_of_exp_mul_eq fun s => ?_
    have := hℓ k hk k' hk' s
    rw [map_smul, smul_eq_mul, eTwoPi] at this
    rw [he]
    refine this.trans ?_
    congr 1
    ring
  have hre : ∀ r ∈ R, ∀ k ∈ S, (ℓ k r).re = 0 := by
    intro r hr k hk
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu', rfl⟩ := hx
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hu u hu' k hk)
      rw [hm]
      simp
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx =>
      rw [← Complex.coe_smul, map_smul]
      simp [hx]
  have heR : ∀ k, e k ∈ R := fun k =>
    Submodule.subset_span ⟨Pi.single (.inl k) 1, fun k' _ => by simp, rfl⟩
  have hfR : ∀ k ∉ S, f k ∈ R := fun k hk =>
    Submodule.subset_span ⟨Pi.single (.inr k) 1, fun k' hk' => by
      have : k' ≠ k := fun e => hk (e ▸ hk')
      simp [this], rfl⟩
  obtain ⟨b, hbS, hb⟩ := exists_block_solution S _ hτ fun k => (h.mulVec z k).im
  set c : Fin g → ℂ := h.mulVec z - τ.mulVec fun k => (b k : ℂ) with hc
  have hcim : ∀ k ∉ S, (c k).im = 0 := by
    intro k hk
    have := hb k hk
    simp only [hc, Pi.sub_apply, Complex.sub_im]
    rw [← this]
    simp [Matrix.mulVec, dotProduct]
  have hzeq : z = ∑ k, (b k : ℂ) • f k + ∑ k, c k • e k := by
    apply hinj
    have h1 : ∑ k, (b k : ℂ) • (Pi.single k 1 : Fin g → ℂ) = fun k => (b k : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have h2 : ∑ k, c k • (Pi.single k 1 : Fin g → ℂ) = c := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hhe, hhf, h2]
    simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum, h1]
    rw [hc]; abel
  set r : Fin g → ℂ := ∑ k, (b k : ℂ) • f k + ∑ k, ((c k).re : ℂ) • e k with hr
  have hrR : r ∈ R := by
    refine R.add_mem (R.sum_mem fun k _ => ?_) (R.sum_mem fun k _ => ?_)
    · by_cases hk : k ∈ S
      · simp [hbS k hk]
      · rw [Complex.coe_smul]; exact R.smul_mem _ (hfR k hk)
    · rw [Complex.coe_smul]; exact R.smul_mem _ (heR k)
  have hzr : z = r + ∑ k, (((c k).im : ℂ) * Complex.I) • e k := by
    rw [hr, add_assoc, ← Finset.sum_add_distrib]
    simp only [← add_smul, Complex.re_add_im]
    exact hzeq
  have him : ∀ k, (c k).im = 0 := by
    intro k
    by_cases hk : k ∈ S
    · have h0 := hz k hk
      rw [hzr, map_add, map_sum, Finset.sum_eq_single k] at h0
      · have h1 := congrArg Complex.re h0
        rw [map_smul, hℓe k hk k hk, Complex.add_re, hre r hrR k hk] at h1
        simpa [Real.pi_ne_zero, hn.ne'] using h1
      · intro k' _ hne
        by_cases hk' : k' ∈ S
        · rw [map_smul, hℓe k hk k' hk']
          simp [hne]
        · simp [hcim k' hk']
      · simp
    · exact hcim k hk
  rw [hzr]
  simpa [him] using hrR
end GlobalTheory.PeriodSpan
