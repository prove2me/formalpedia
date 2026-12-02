-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same.normRhs_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:03:57.374275+00:00
-- url     : https://prove2.me/submissions/bb2d76c2-b3ed-4f65-b884-6bc7a29ca458

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_32.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTwoFramesComparison
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_42.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorScalarStatement
import Definitions.hex_20.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockTriangularOfProportionalMinorsStatement
import Definitions.hex_97.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentOrbitComparison
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_cols_next
import Theorems.hex_d2.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_cols_prev
import Theorems.hex_a8.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_cols_first
import Theorems.hex_43.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_transv_blockDiag
import Theorems.hex_e9.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_fac_next
import Theorems.hex_83.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_fac_prev
import Theorems.hex_1d.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_fac_ne_zero
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_xi_sum
import Theorems.hex_24.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_log_fs_smul
import Theorems.hex_66.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_dy_sum_some
import Theorems.hex_74.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_dy_sum_none
import Theorems.hex_ab.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_base_one
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_base_eq
import Theorems.hex_2e.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_minors_prop
import Theorems.hex_17.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_val_ups_ne
import Theorems.hex_86.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_scal_eq
import Theorems.hex_64.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_normRhs_eq
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_30.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_inv
import Theorems.hex_c5.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_mul
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_48.hex_65.Thm_GlobalTheory_T_block_diagonal_minor_vanishing
import Theorems.hex_cf.hex_28.Thm_GlobalTheory_T_block_triangular_of_proportional_minors
import Theorems.hex_fb.hex_03.Thm_GlobalTheory_T_elementary_twist_minor_other_steps
import Theorems.hex_cf.hex_aa.Thm_GlobalTheory_T_elementary_twist_minor_scalar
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → ∀ (F : FrameData ι Ψ N M.Ω M.blk) (z₀ z₁ z₀' z₁' : (Σ k, ι k) → ℂ) (h h' : Matrix (Fin N) (Fin N) ℂ) (t t' : ℂ), basePart M.blk z₀ ∈ mcPts (mCoordIdeal M.x) → (∀ k, ∃ i, z₀ ⟨k, i⟩ ≠ 0) → (∀ k, ∃ i, z₁ ⟨k, i⟩ ≠ 0) → basePart M.blk z₁ = basePart M.blk z₀ → M.IsFrame F → M.GoodAt F (mCoordIdeal (basePart M.blk z₀)) → SameOrbit z₀ z₀' → SameOrbit z₁ z₁' → IsBlockDiag j h → h.det ≠ 0 → IsBlockDiag j h' → h'.det ≠ 0 → t ≠ 0 → t' ≠ 0 → (∀ i, M.ExactAt F (τ, i) z₀ h) → (∀ i, M.ExactAt F (τ, i) z₁ (h * (1 + Matrix.single cb ca t))) → (∀ i, M.ExactAt F (τ, i) z₀' h') → (∀ i, M.ExactAt F (τ, i) z₁' (h' * (1 + Matrix.single cb ca t'))) → normRhs M τ a F z₀ z₁ h t = normRhs M τ a F z₀' z₁' h' t' := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M τ a b k₀ ca cb hb hcase hk₀ hca hcb F z₀ z₁ z₀' z₁' h h' t t' hbp hn0 hn1 hb1 hF hG
    ho0 ho1 hh hd hh' hd' ht ht' e0 e1 e0' e1'
  have hj := M.j_le
  obtain ⟨c0, hc0, q0⟩ := orbit_symm ho0
  obtain ⟨c1, hc1, q1⟩ := orbit_symm ho1
  have ob0 := base_one M F q0 (e0 a).1 (e0' a).1
  have ob1 := base_one M F q1 (e1 a).1 (e1' a).1
  have bz0 : basePart M.blk z₀' = basePart M.blk z₀ := base_eq q0 ob0
  have bz1 : basePart M.blk z₁' = basePart M.blk z₀ := (base_eq q1 ob1).trans hb1
  have hT := transv_blockDiag (a := a) (b := b) (ca := ca) (cb := cb) hj hb hcase hca hcb
  have m0 : ∀ i k, M.blk (τ, i) = some k → ∀ I, minorIJ h' I (stepCols N j i) = c0 k * minorIJ h I (stepCols N j i) :=
    fun i k hk I => minors_prop M hbp hF hG hk q0 rfl bz0 hh hh' (e0 i) (e0' i) I
  have m1 : ∀ i k, M.blk (τ, i) = some k → ∀ I, minorIJ (h' * (1 + Matrix.single cb ca t')) I (stepCols N j i) =
      c1 k * minorIJ (h * (1 + Matrix.single cb ca t)) I (stepCols N j i) :=
    fun i k hk I => minors_prop M hbp hF hG hk q1 hb1 bz1 (hh.mul (hT t)) (hh'.mul (hT t')) (e1 i) (e1' i) I
  have hsome : ∀ i, IsProperStep N j i → ∃ k, M.blk (τ, i) = some k := fun i hi =>
    Option.ne_none_iff_exists'.1 fun e => (M.blk_none _).1 e hi
  have tri : (h⁻¹ * h').BlockTriangular id := GlobalTheory.T.block_triangular_of_proportional_minors N j h h' hj hh hh' hd hd' fun i hi => by
    obtain ⟨k, hk⟩ := hsome i hi
    exact ⟨c0 k, m0 i k hk⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = h⁻¹ * h' := ⟨_, rfl⟩
  have hBt : B.BlockTriangular id := hBd ▸ tri
  have hBb : IsBlockDiag j B := hBd ▸ (hh.inv hd.isUnit).mul hh'
  have hhB : h' = h * B := by rw [hBd, Matrix.mul_nonsing_inv_cancel_left _ _ hd.isUnit]
  have hBdet : B.det ≠ 0 := fun e => hd' (by rw [hhB, Matrix.det_mul, e, mul_zero])
  have hdiag : ∀ c, B c c ≠ 0 := fun c => by
    rw [Matrix.det_of_upperTriangular hBt] at hBdet
    exact Finset.prod_ne_zero_iff.1 hBdet c (Finset.mem_univ c)
  have hΛ : ∀ S : Finset (Fin N), ∏ x ∈ S, B x x ≠ 0 := fun S => Finset.prod_ne_zero_iff.2 fun c _ => hdiag c
  have s0 : ∀ i k, M.blk (τ, i) = some k → c0 k = ∏ x ∈ stepCols N j i, B x x := fun i k hk =>
    scal_eq hj i hd hBb hBt fun I => by rw [← hhB]; exact m0 i k hk I
  have s1 : ∀ i k, M.blk (τ, i) = some k → i ≠ a → c1 k = ∏ x ∈ stepCols N j i, B x x := fun i k hk hi =>
    scal_eq hj i hd hBb hBt fun I => by
      have e := m1 i k hk I
      rw [GlobalTheory.T.elementary_twist_minor_other_steps N j a b ca cb hj hb hcase hca hcb h' t' i hi I,
        GlobalTheory.T.elementary_twist_minor_other_steps N j a b ca cb hj hb hcase hca hcb h t i hi I, hhB] at e
      exact e
  obtain ⟨-, p2⟩ := GlobalTheory.T.elementary_twist_minor_scalar N j a b ca cb hj hb hcase hca hcb h B t t' (c1 k₀) hd hBb hBt fun I => by
    rw [← hhB]; exact m1 a k₀ hk₀ I
  have hv : ∀ i, ¬ IsProperStep N j i → valAt M.x (F.υ (τ, i)) (basePart M.blk z₀) ≠ 0 := fun i hi =>
    val_ups_ne M hbp hG ((M.blk_none _).2 hi)
  have hv' : ∀ i, ¬ IsProperStep N j i → valAt M.x (F.υ (τ, i)) (basePart M.blk z₀') ≠ 0 := by
    rw [bz0]; exact hv
  rw [normRhs_eq M τ a F z₀ z₁ h ht hv (fun i => fac_ne_zero hj i hh hd a),
    normRhs_eq M τ a F z₀' z₁' h' ht' hv' (fun i => fac_ne_zero hj i hh' hd' a), bz0]
  have f0 : ∀ i, Real.log ((fsHerm ι (M.dy (τ, i))).h z₀') = Real.log ((fsHerm ι (M.dy (τ, i))).h z₀) +
      ∑ k, (M.dy (τ, i) k : ℝ) * Real.log ‖c0 k‖ := fun i => by
    rw [q0]; exact log_fs_smul _ hc0 hn0
  have f1 : ∀ i, Real.log ((fsHerm ι (M.dy (τ, i))).h z₁') = Real.log ((fsHerm ι (M.dy (τ, i))).h z₁) +
      ∑ k, (M.dy (τ, i) k : ℝ) * Real.log ‖c1 k‖ := fun i => by
    rw [q1]; exact log_fs_smul _ hc1 hn1
  obtain ⟨D, hD⟩ : ∃ D : Fin N → ℝ, D = fun i => wt M τ a F (basePart M.blk z₀) h' i -
      wt M τ a F (basePart M.blk z₀) h i + (1 / 2) * (∑ k, (M.dy (τ, i) k : ℝ) * Real.log ‖c0 k‖ +
        ∑ k, (M.dy (τ, i) k : ℝ) * Real.log ‖c1 k‖) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ∏ x ∈ (stepCols N j a).erase ca, B x x := ⟨_, rfl⟩
  have hβ0 : β ≠ 0 := hβ ▸ hΛ _
  have hproper : ∀ i, IsProperStep N j i → i ≠ a → D i = Real.log ‖∏ x ∈ stepCols N j i, B x x‖ := fun i hi hia => by
    obtain ⟨k, hk⟩ := hsome i hi
    rw [hD]
    simp only [wt, if_pos hi]
    rw [dy_sum_some M hk ob0, dy_sum_some M hk ob1, s0 i k hk, s1 i k hk hia]
    ring
  have hprev : ∀ a' : Fin N, (a' : ℕ) + 1 = a → D a' = Real.log ‖β‖ := fun a' ha' => by
    have hne : a' ≠ a := fun e => by rw [e] at ha'; omega
    by_cases hp : IsProperStep N j a'
    · rw [hproper a' hp hne, cols_prev hj hb hcase hca ha' hp, hβ]
    · obtain ⟨g1, g2⟩ := fac_prev (j := j) hb ha' hp h
      obtain ⟨g3, -⟩ := fac_prev (j := j) hb ha' hp h'
      have hbl := (M.blk_none (τ, a')).2 hp
      rw [hD]
      simp only [wt, if_neg hp]
      rw [dy_sum_none M hbl ob0, dy_sum_none M hbl ob1, g1, g3, hβ, cols_first hj hb hcase hca (Or.inr g2)]
      simp
  have hzero : (a : ℕ) = 0 → Real.log ‖β‖ = 0 := fun h0 => by
    rw [hβ, cols_first hj hb hcase hca (Or.inl h0)]
    simp
  obtain ⟨cn, hcbn, hcam⟩ := cols_next hj hb hcase hca hcb
  have hDb : D b = Real.log ‖∏ x ∈ stepCols N j b, B x x‖ := by
    have hne : b ≠ a := fun e => by rw [e] at hb; omega
    by_cases hp : IsProperStep N j b
    · exact hproper b hp hne
    · have hbl := (M.blk_none (τ, b)).2 hp
      have e : Fib.facOf N j a h' b = Fib.facOf N j a h b * ∏ x ∈ stepCols N j b, B x x := by
        rw [fac_next hj hb hcase hp, fac_next hj hb hcase hp, hhB]
        exact (GlobalTheory.T.block_diagonal_minor_vanishing ℂ N j b hj).2.2.1 h B _ hBb hBt
      rw [hD]
      simp only [wt, if_neg hp]
      rw [dy_sum_none M hbl ob0, dy_sum_none M hbl ob1, e, ← mul_assoc, norm_mul _ (∏ x ∈ stepCols N j b, B x x),
        Real.log_mul (norm_ne_zero_iff.2 (mul_ne_zero (hv b hp) (fac_ne_zero hj b hh hd a)))
          (norm_ne_zero_iff.2 (hΛ _))]
      ring
  have hap : IsProperStep N j a := by
    by_contra hp
    have := (M.blk_none (τ, a)).2 hp
    rw [hk₀] at this
    exact absurd this (by simp)
  have hDa : 2 * D a = Real.log ‖∏ x ∈ stepCols N j a, B x x‖ + Real.log ‖c1 k₀‖ := by
    rw [hD]
    simp only [wt, if_pos hap]
    rw [dy_sum_some M hk₀ ob0, dy_sum_some M hk₀ ob1, s0 a k₀ hk₀]
    ring
  have key := xi_sum τ hb D (Real.log ‖β‖) hprev hzero
  have hlogs : Real.log ‖c1 k₀‖ + Real.log ‖t‖ = Real.log ‖β‖ + (Real.log ‖t'‖ + Real.log ‖B cb cb‖) := by
    rw [← Real.log_mul (norm_ne_zero_iff.2 (hc1 k₀)) (norm_ne_zero_iff.2 ht),
      ← Real.log_mul (norm_ne_zero_iff.2 ht') (norm_ne_zero_iff.2 (hdiag cb)),
      ← Real.log_mul (norm_ne_zero_iff.2 hβ0) (mul_ne_zero (norm_ne_zero_iff.2 ht') (norm_ne_zero_iff.2 (hdiag cb))),
      ← norm_mul, ← norm_mul, ← norm_mul, p2, hβ]
  have hDb' : D b = Real.log ‖∏ x ∈ stepCols N j a, B x x‖ + Real.log ‖B cb cb‖ := by
    rw [hDb, cn, Finset.prod_insert hcbn, norm_mul, mul_comm,
      Real.log_mul (norm_ne_zero_iff.2 (hΛ _)) (norm_ne_zero_iff.2 (hdiag cb))]
  have hsum : ∑ i, (xiCoef τ a (τ, i) : ℝ) * D i = Real.log ‖t‖ - Real.log ‖t'‖ := by
    rw [key, hDb', hDa]
    linarith
  have hsplit : ∑ i, (xiCoef τ a (τ, i) : ℝ) * (wt M τ a F (basePart M.blk z₀) h' i +
      (1 / 2) * (Real.log ((fsHerm ι (M.dy (τ, i))).h z₀') + Real.log ((fsHerm ι (M.dy (τ, i))).h z₁'))) =
      ∑ i, (xiCoef τ a (τ, i) : ℝ) * (wt M τ a F (basePart M.blk z₀) h i +
        (1 / 2) * (Real.log ((fsHerm ι (M.dy (τ, i))).h z₀) + Real.log ((fsHerm ι (M.dy (τ, i))).h z₁))) +
      ∑ i, (xiCoef τ a (τ, i) : ℝ) * D i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [f0 i, f1 i, hD]
    ring
  rw [hsplit, hsum]
  ring
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
