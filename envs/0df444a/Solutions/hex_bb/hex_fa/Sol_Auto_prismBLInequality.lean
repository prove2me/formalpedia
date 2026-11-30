-- Prove2me | solution 1 for Auto.prismBLInequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:32.289292+00:00
-- url     : https://prove2.me/submissions/de56baef-9932-421f-84c4-f57512169dc7

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_8a.hex_7a.Thm_Auto_aux_measurePreserving_prismCoordinates
public import Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments
public import Theorems.hex_4d.hex_6e.Thm_Auto_aux_prismCoordinates_product_eq
public import Theorems.hex_91.hex_bb.Thm_Auto_aux_enorm_fintype_prod
public import Theorems.hex_1c.hex_ba.Thm_Auto_aux_prism_lintegral_le_one
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (K : KKernel k) (hK : MemW0 K)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    ‖prismBrascampLiebForm n k hk hkn K (fun i x => F i x)‖ₑ ≤ eLpNorm K 1 volume := by
  classical
  let H : ((RealVector k × RealVector k) × RealVector (n - k + 1)) → ℝ≥0∞ := fun p =>
    ‖K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn p.1 p.2 h i)‖ₑ
  have hpointCont (h : Fin k → Fin 2) (i : Fin (n - k + 1)) :
      Continuous (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
        prismPoint hk hkn p.1 p.2 h i) := by
    apply continuous_pi
    intro j
    unfold prismPoint concatVector
    split_ifs with hj
    · unfold cubeCorner
      split_ifs <;> fun_prop
    · unfold eraseVector
      fun_prop
  have hprodHCont : Continuous
      (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (prismPoint hk hkn p.1 p.2 h i)) := by
    apply continuous_finsetProd Finset.univ
    intro h _
    apply continuous_finsetProd Finset.univ
    intro i _
    exact (F (prismIndex hk hkn i)).continuous.comp (hpointCont h i)
  have hkernelArgCont : Continuous
      (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
        (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2)) := by
    have hu : Continuous (fun p : (RealVector k × RealVector k) ×
        RealVector (n - k + 1) => p.1.2 - p.1.1) :=
      (continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)
    have hs : Continuous (fun p : (RealVector k × RealVector k) ×
        RealVector (n - k + 1) => coordinateSum p.1.1 + coordinateSum p.2) :=
      ((aux_continuous_coordinateSum k).comp (continuous_fst.comp continuous_fst)).add
        ((aux_continuous_coordinateSum (n - k + 1)).comp continuous_snd)
    exact hu.prodMk hs
  have hHmeas : Measurable H := by
    dsimp [H]
    exact ((hK.aux_continuous.comp hkernelArgCont).mul hprodHCont).enorm.measurable
  let Q : RealVector k × (ℝ × RealVector n) → ℝ≥0∞ := fun w =>
    ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      ‖F (prismIndex hk hkn i)
        (prismPoint hk hkn (aux_prismCoordinates n k hkn w).1
          (aux_prismCoordinates n k hkn w).2 h i)‖ₑ
  have hQmeas : Measurable Q := by
    dsimp [Q]
    apply Finset.measurable_fun_prod Finset.univ
    intro h _
    apply Finset.measurable_fun_prod Finset.univ
    intro i _
    exact measurable_enorm.comp
      ((F (prismIndex hk hkn i)).continuous.measurable.comp
        ((hpointCont h i).measurable.comp
          (aux_measurePreserving_prismCoordinates n k hkn).measurable))
  have hQbound (u : RealVector k) (s : ℝ) :
      ∫⁻ z : RealVector n, Q (u, (s, z)) ∂volume ≤ 1 := by
    calc
      (∫⁻ z : RealVector n, Q (u, (s, z)) ∂volume) =
          ∫⁻ z : RealVector n, ∏ hi : (Fin k → Fin 2) × Fin (n - k + 1),
            ‖F (prismIndex hk hkn hi.2)
              (aux_prismPullback n k hkn hi.1 hi.2 u s z)‖ₑ ∂volume := by
            apply lintegral_congr
            intro z
            exact aux_prismCoordinates_product_eq n k hk hkn (fun i x => F i x) u s z
      _ ≤ 1 := aux_prism_lintegral_le_one n k hk hkn F hF u s
  have hHcoords (u : RealVector k) (s : ℝ) (z : RealVector n) :
      H (aux_prismCoordinates n k hkn (u, (s, z))) = ‖K (u, s)‖ₑ * Q (u, (s, z)) := by
    dsimp [H, Q]
    rw [aux_prismCoordinates_kernelArguments n k hkn u s z]
    rw [enorm_mul]
    congr 1
    rw [aux_enorm_fintype_prod]
    apply Finset.prod_congr rfl
    intro h _
    exact aux_enorm_fintype_prod _
  have hHcoordsMeas : Measurable (H ∘ aux_prismCoordinates n k hkn) :=
    hHmeas.comp (aux_measurePreserving_prismCoordinates n k hkn).measurable
  have hQsliceMeas (u : RealVector k) (s : ℝ) :
      Measurable (fun z : RealVector n => Q (u, (s, z))) :=
    hQmeas.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).measurable
  have hQpairMeas (u : RealVector k) :
      Measurable (fun q : ℝ × RealVector n => Q (u, q)) :=
    hQmeas.comp (continuous_const.prodMk continuous_id).measurable
  have hKsliceMeas (u : RealVector k) :
      Measurable (fun q : ℝ × RealVector n => ‖K (u, q.1)‖ₑ) :=
    (hK.aux_continuous.comp (continuous_const.prodMk continuous_fst)).enorm.measurable
  have hJmeas (u : RealVector k) :
      Measurable (fun q : ℝ × RealVector n => ‖K (u, q.1)‖ₑ * Q (u, q)) :=
    (hKsliceMeas u).mul (hQpairMeas u)
  have hGinner (u : RealVector k) :
      ∫⁻ q : ℝ × RealVector n, ‖K (u, q.1)‖ₑ * Q (u, q) ∂volume ≤
        ∫⁻ s : ℝ, ‖K (u, s)‖ₑ ∂volume := by
    calc
      (∫⁻ q : ℝ × RealVector n, ‖K (u, q.1)‖ₑ * Q (u, q) ∂volume) =
          ∫⁻ s : ℝ, ∫⁻ z : RealVector n, ‖K (u, s)‖ₑ * Q (u, (s, z)) ∂volume ∂volume := by
            simpa only [Measure.volume_eq_prod] using
              (lintegral_prod (fun q : ℝ × RealVector n => ‖K (u, q.1)‖ₑ * Q (u, q))
                (hJmeas u).aemeasurable)
      _ = ∫⁻ s : ℝ, ‖K (u, s)‖ₑ *
          ∫⁻ z : RealVector n, Q (u, (s, z)) ∂volume ∂volume := by
            apply lintegral_congr
            intro s
            exact lintegral_const_mul _ (hQsliceMeas u s)
      _ ≤ ∫⁻ s : ℝ, ‖K (u, s)‖ₑ * 1 ∂volume := by
            apply lintegral_mono
            intro s
            exact mul_le_mul_right (hQbound u s) _
      _ = ∫⁻ s : ℝ, ‖K (u, s)‖ₑ ∂volume := by simp
  have hKmeas : Measurable (fun w : RealVector k × ℝ => ‖K w‖ₑ) :=
    hK.aux_continuous.enorm.measurable
  unfold prismBrascampLiebForm
  calc
    ‖∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k + 1),
      K (y.2 - y.1, coordinateSum y.1 + coordinateSum x) *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (prismPoint hk hkn y x h i)‖ₑ ≤
        ∫⁻ y : RealVector k × RealVector k,
          ‖∫ x : RealVector (n - k + 1),
            K (y.2 - y.1, coordinateSum y.1 + coordinateSum x) *
              ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
                F (prismIndex hk hkn i) (prismPoint hk hkn y x h i)‖ₑ ∂volume :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y : RealVector k × RealVector k,
        ∫⁻ x : RealVector (n - k + 1), H (y, x) ∂volume ∂volume := by
      apply lintegral_mono
      intro y
      change ‖∫ x : RealVector (n - k + 1),
        K (y.2 - y.1, coordinateSum y.1 + coordinateSum x) *
          ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
            F (prismIndex hk hkn i) (prismPoint hk hkn y x h i) ∂volume‖ₑ ≤
          ∫⁻ x : RealVector (n - k + 1),
            ‖K (y.2 - y.1, coordinateSum y.1 + coordinateSum x) *
              ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
                F (prismIndex hk hkn i) (prismPoint hk hkn y x h i)‖ₑ ∂volume
      exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ p : (RealVector k × RealVector k) × RealVector (n - k + 1), H p ∂volume := by
      simpa only [Measure.volume_eq_prod] using (lintegral_prod H hHmeas.aemeasurable).symm
    _ = ∫⁻ w : RealVector k × (ℝ × RealVector n),
        H (aux_prismCoordinates n k hkn w) ∂volume :=
      ((aux_measurePreserving_prismCoordinates n k hkn).lintegral_comp hHmeas).symm
    _ = ∫⁻ u : RealVector k, ∫⁻ q : ℝ × RealVector n,
        H (aux_prismCoordinates n k hkn (u, q)) ∂volume ∂volume := by
      simpa only [Measure.volume_eq_prod] using
        (lintegral_prod (fun w : RealVector k × (ℝ × RealVector n) =>
          H (aux_prismCoordinates n k hkn w)) hHcoordsMeas.aemeasurable)
    _ = ∫⁻ u : RealVector k, ∫⁻ q : ℝ × RealVector n,
        ‖K (u, q.1)‖ₑ * Q (u, q) ∂volume ∂volume := by
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro q
      exact hHcoords u q.1 q.2
    _ ≤ ∫⁻ u : RealVector k, ∫⁻ s : ℝ, ‖K (u, s)‖ₑ ∂volume ∂volume := by
      apply lintegral_mono
      intro u
      exact hGinner u
    _ = ∫⁻ w : RealVector k × ℝ, ‖K w‖ₑ ∂volume := by
      simpa only [Measure.volume_eq_prod] using
        (lintegral_prod (fun w : RealVector k × ℝ => ‖K w‖ₑ) hKmeas.aemeasurable).symm
    _ = eLpNorm K 1 volume := (eLpNorm_one_eq_lintegral_enorm).symm
end Auto
