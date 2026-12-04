-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.wN_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:34.955408+00:00
-- url     : https://prove2.me/submissions/8d708bd5-f83c-436b-821f-f6e2244720c5

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_f5.hex_84.Thm_GroundTheory_Automorphic_Sobolev_contDiff_weight
import Theorems.hex_84.hex_d8.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_hsD_weight_le
import Theorems.hex_5c.hex_0b.Thm_GroundTheory_Automorphic_Sobolev_weight_hsD_add_le
import Theorems.hex_80.hex_6b.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_diffOp_weight_le
import Theorems.hex_f4.hex_55.Thm_GroundTheory_Automorphic_Sobolev_hsD_eq_zero_of_eventuallyEq_zero
import Theorems.hex_84.hex_34.Thm_GroundTheory_Automorphic_Sobolev_dT_eventuallyEq_zero_of_not_mem_tsupport
import Theorems.hex_68.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_sum_const_mul_le
import Theorems.hex_90.hex_90.Thm_GroundTheory_Automorphic_Sobolev_memLp_sum_mul
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_71.hex_35.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pdT
import Theorems.hex_56.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pderiv
import Theorems.hex_26.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_continuous_hsD
import Theorems.hex_d6.hex_8b.Thm_GroundTheory_Automorphic_Sobolev_dT_congr_of_eventuallyEq
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg
import Theorems.hex_eb.hex_12.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_add_le_alt
import Theorems.hex_af.hex_26.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_const_mul
import Theorems.hex_7c.hex_8e.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_finset_sum_le
import Theorems.hex_f5.hex_31.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_le_of_abs_le
import Theorems.hex_81.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_nonneg_alt
import Theorems.hex_9c.hex_a1.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_sqrt_sum_sq_eq
import Theorems.hex_16.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_memLp_two_of_continuous_hasCompactSupport
import Theorems.hex_f9.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT
import Theorems.hex_0c.hex_05.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_add_le
import Theorems.hex_48.hex_28.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_const_mul
import Theorems.hex_7e.hex_e8.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_mono
import Theorems.hex_4c.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_sum_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α))
    {A₀ : ℝ} (hA₀0 : 0 ≤ A₀) (hA₀ : ∀ α ∈ A, ∀ x, ‖a α x‖ ≤ A₀) (hA : ∀ α ∈ A, mabs α ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u) (hu_c : HasCompactSupport u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχU : tsupport χ ⊆ U)
    {Ca Ma : ℝ} (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hcoef : ∀ α ∈ A, ∀ x ∈ U, ∀ i, hsD i (a α) x ≤ Ca * Ma ^ i * i.factorial)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hE : ∀ v : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ U → l2n (hsD m v) ≤
        C₀ * (l2n (fun x ↦ ‖diffOp A a v x‖) + ∑ j ∈ range m, l2n (hsD j v)))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ m → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    (k : ℕ) :
    wN χ u (m + k) ≤
      C₀ * ((∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
            (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * wN χ u (mabs α + ij.2)) +
          (∑ α ∈ A, A₀ * ∑ ij ∈ (antidiagonal (mabs α)).filter (fun ij ↦ 0 < ij.1),
            ((mabs α).choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) +
          ∑ j ∈ range m, ∑ ij ∈ antidiagonal j,
            (j.choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) +
      ∑ ij ∈ (antidiagonal m).filter (fun ij ↦ 0 < ij.1),
        (m.choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k) := by
  classical
  set s := m + k with hs
  have hs1 : 1 ≤ s := by omega
  have hχU' : ∀ x, x ∉ U → χ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχU h)
  set v : (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun I y ↦ ((χ y : ℂ)) ^ s * pdT I u y with hv
  have hvC : ∀ I, ContDiff ℝ ∞ (v I) := fun I ↦ (contDiff_weight hχ s).mul (contDiff_pdT hu I)
  have hvz : ∀ I x, x ∉ tsupport u → v I =ᶠ[nhds x] fun _ ↦ 0 := by
    intro I x hx
    filter_upwards [dT_eventuallyEq_zero_of_not_mem_tsupport hx (fun l ↦ ev (I l))] with y hy
    simp only [hv, pdT]
    rw [hy, mul_zero]
  have hvcs : ∀ I, HasCompactSupport (v I) := fun I ↦
    HasCompactSupport.intro hu_c fun x hx ↦ (hvz I x hx).self_of_nhds
  have hvU : ∀ I, tsupport (v I) ⊆ U := by
    intro I
    refine (tsupport_mul_subset_left).trans ((closure_mono ?_).trans hχU)
    intro y hy h
    apply hy
    simp only [h, Complex.ofReal_zero, zero_pow (by omega : s ≠ 0)]
  have mem : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous f →
      (∀ x, x ∉ tsupport u → f x = 0) → MemLp f 2 volume := fun hc hz ↦
    memLp_two_of_continuous_hasCompactSupport hc (HasCompactSupport.intro hu_c hz)
  have hzu : ∀ x, x ∉ tsupport u → u =ᶠ[nhds x] fun _ ↦ 0 := fun x hx ↦
    notMem_tsupport_iff_eventuallyEq.1 hx
  have memg : ∀ q, MemLp (fun x ↦ χ x ^ q * hsD q u x) 2 volume := fun q ↦
    mem ((hχ.continuous.pow q).mul (continuous_hsD hu q)) fun x hx ↦ by
      rw [hsD_eq_zero_of_eventuallyEq_zero (hzu x hx), mul_zero]
  have memhv : ∀ j I, MemLp (hsD j (v I)) 2 volume := fun j I ↦
    mem (continuous_hsD (hvC I) j) fun x hx ↦ hsD_eq_zero_of_eventuallyEq_zero (hvz I x hx) j
  have hPvz : ∀ I x, x ∉ tsupport u → diffOp A a (v I) x = 0 := by
    intro I x hx
    simp only [diffOp]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [pderiv_eq_dT, dT_congr_of_eventuallyEq (hvz I x hx)]
    simp [dT]
  have hPvC : ∀ I, Continuous (fun x ↦ diffOp A a (v I) x) := by
    intro I
    simp only [diffOp]
    exact continuous_finsetSum _ fun α hα ↦ (ha α hα).continuous.mul
      (contDiff_pderiv (hvC I) α).continuous
  have memPv : ∀ I, MemLp (fun x ↦ ‖diffOp A a (v I) x‖) 2 volume := fun I ↦
    mem (hPvC I).norm fun x hx ↦ by rw [hPvz I x hx, norm_zero]
  have contV : ∀ j, Continuous (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD j (v I) x ^ 2)) :=
    fun j ↦ (continuous_finsetSum _ fun I _ ↦ (continuous_hsD (hvC I) j).pow 2).sqrt
  have contVP : Continuous (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (v I) x‖ ^ 2)) :=
    (continuous_finsetSum _ fun I _ ↦ (hPvC I).norm.pow 2).sqrt
  have hV1mem : MemLp (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD m (v I) x ^ 2)) 2 volume :=
    mem (contV m) fun x hx ↦ by
      simp [hsD_eq_zero_of_eventuallyEq_zero (hvz _ x hx)]

  set R3 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ ij ∈ (antidiagonal m).filter (fun ij ↦ 0 < ij.1),
      (m.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) * (χ x ^ (ij.2 + k) * hsD (ij.2 + k) u x)
    with hR3
  have memR3 : MemLp R3 2 volume := memLp_sum_mul _ _ _ fun ij _ ↦ memg _
  have h3 : wN χ u (m + k) ≤
      l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD m (v I) x ^ 2)) + l2n R3 := by
    refine (l2Norm_le_of_abs_le (hV1mem.add memR3) (memg (m + k)).aestronglyMeasurable fun x ↦ ?_).trans
      (l2Norm_add_le_alt hV1mem memR3)
    rw [abs_of_nonneg (by have := hsD_nonneg (m + k) u x; have := (h01 x).1; positivity)]
    exact weight_hsD_add_le hu hχ h01 hK0 hK (k := k) (s := s) (m := m) le_rfl le_rfl x
  have hR3le : l2n R3 ≤ ∑ ij ∈ (antidiagonal m).filter (fun ij ↦ 0 < ij.1),
      (m.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) * wN χ u (ij.2 + k) :=
    l2Norm_sum_const_mul_le _ _ (fun _ _ ↦ by positivity) _ fun ij _ ↦ memg _

  have hsum_eq : ∀ j, l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD j (v I) x ^ 2)) =
      Real.sqrt (∑ I : Fin k → Fin n, l2n (hsD j (v I)) ^ 2) := fun j ↦
    l2Norm_sqrt_sum_sq_eq _ fun I ↦ memhv j I
  have hP_eq : l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (v I) x‖ ^ 2)) =
      Real.sqrt (∑ I : Fin k → Fin n, l2n (fun x ↦ ‖diffOp A a (v I) x‖) ^ 2) :=
    l2Norm_sqrt_sum_sq_eq (fun I x ↦ ‖diffOp A a (v I) x‖) memPv
  have h4 : l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD m (v I) x ^ 2)) ≤
      C₀ * (l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (v I) x‖ ^ 2)) +
        ∑ j ∈ range m, l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD j (v I) x ^ 2))) := by
    rw [hsum_eq m, hP_eq]
    simp only [hsum_eq]
    calc Real.sqrt (∑ I : Fin k → Fin n, l2n (hsD m (v I)) ^ 2)
        ≤ Real.sqrt (∑ I : Fin k → Fin n, (C₀ * (l2n (fun x ↦ ‖diffOp A a (v I) x‖) +
            ∑ j ∈ range m, l2n (hsD j (v I)))) ^ 2) :=
          sqrt_sum_sq_mono fun I ↦ ⟨l2Norm_nonneg_alt _, hE (v I) (hvC I) (hvcs I) (hvU I)⟩
      _ = C₀ * Real.sqrt (∑ I : Fin k → Fin n, (l2n (fun x ↦ ‖diffOp A a (v I) x‖) +
            ∑ j ∈ range m, l2n (hsD j (v I))) ^ 2) := by
          rw [sqrt_sum_sq_const_mul, abs_of_nonneg hC₀]
      _ ≤ C₀ * (Real.sqrt (∑ I : Fin k → Fin n, l2n (fun x ↦ ‖diffOp A a (v I) x‖) ^ 2) +
            ∑ j ∈ range m, Real.sqrt (∑ I : Fin k → Fin n, l2n (hsD j (v I)) ^ 2)) :=
          mul_le_mul_of_nonneg_left ((sqrt_sum_sq_add_le
            (fun I ↦ l2n (fun x ↦ ‖diffOp A a (v I) x‖))
            (fun I ↦ ∑ j ∈ range m, l2n (hsD j (v I)))).trans
            (add_le_add le_rfl (sqrt_sum_sq_sum_le (range m) (fun j I ↦ l2n (hsD j (v I)))))) hC₀

  have h1 : ∀ j ∈ range m, l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD j (v I) x ^ 2)) ≤
      ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) * wN χ u (ij.2 + k) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.1 hj
    have memR : MemLp (fun x ↦ ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
        (χ x ^ (ij.2 + k) * hsD (ij.2 + k) u x)) 2 volume :=
      memLp_sum_mul _ _ _ fun ij _ ↦ memg _
    refine (l2Norm_le_of_abs_le memR (contV j).aestronglyMeasurable fun x ↦ ?_).trans
      (l2Norm_sum_const_mul_le _ _ (fun _ _ ↦ by positivity) _ fun ij _ ↦ memg _)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_sum_hsD_weight_le hu hχ h01 hK0 hK (L₀ := m) hjm.le (by omega) x

  have h2 : l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (v I) x‖ ^ 2)) ≤
      (∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
          (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * wN χ u (mabs α + ij.2)) +
        (∑ α ∈ A, A₀ * ∑ ij ∈ (antidiagonal (mabs α)).filter (fun ij ↦ 0 < ij.1),
          ((mabs α).choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) := by
    have memG1 : MemLp (fun x ↦ ∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) *
          (χ x ^ (mabs α + ij.2) * hsD (mabs α + ij.2) u x)) 2 volume :=
      memLp_finsetSum A fun α _ ↦ memLp_sum_mul _ _ _ fun ij _ ↦ memg _
    have memG2 : MemLp (fun x ↦ ∑ α ∈ A, A₀ * ∑ ij ∈ (antidiagonal (mabs α)).filter
        (fun ij ↦ 0 < ij.1), ((mabs α).choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
          (χ x ^ (ij.2 + k) * hsD (ij.2 + k) u x)) 2 volume :=
      memLp_finsetSum A fun α _ ↦ (memLp_sum_mul _ _ _ fun ij _ ↦ memg _).const_mul A₀
    refine (l2Norm_le_of_abs_le (memG1.add memG2) contVP.aestronglyMeasurable fun x ↦ ?_).trans
      ((l2Norm_add_le_alt memG1 memG2).trans (add_le_add ?_ ?_))
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_sum_diffOp_weight_le ha hA₀0 hA₀ hA hu hU hPu hχ h01 hχU' hCa hMa hcoef hK0 hK
        le_rfl (by omega) hs1 x
    · refine (l2Norm_finset_sum_le A _ fun α _ ↦ memLp_sum_mul _ _ _ fun ij _ ↦ memg _).trans
        (Finset.sum_le_sum fun α _ ↦ ?_)
      exact l2Norm_sum_const_mul_le _ _ (fun _ _ ↦ by positivity) _ fun ij _ ↦ memg _
    · refine (l2Norm_finset_sum_le A _ fun α _ ↦
        (memLp_sum_mul _ _ _ fun ij _ ↦ memg _).const_mul A₀).trans
        (Finset.sum_le_sum fun α _ ↦ ?_)
      rw [l2Norm_const_mul, abs_of_nonneg hA₀0]
      exact mul_le_mul_of_nonneg_left
        (l2Norm_sum_const_mul_le _ _ (fun _ _ ↦ by positivity) _ fun ij _ ↦ memg _) hA₀0
  calc wN χ u (m + k)
      ≤ l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD m (v I) x ^ 2)) + l2n R3 := h3
    _ ≤ C₀ * (l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (v I) x‖ ^ 2)) +
          ∑ j ∈ range m, l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD j (v I) x ^ 2))) +
        ∑ ij ∈ (antidiagonal m).filter (fun ij ↦ 0 < ij.1),
          (m.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) * wN χ u (ij.2 + k) := add_le_add h4 hR3le
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add h2 (Finset.sum_le_sum h1)) hC₀) le_rfl
end GroundTheory.Automorphic.Sobolev
