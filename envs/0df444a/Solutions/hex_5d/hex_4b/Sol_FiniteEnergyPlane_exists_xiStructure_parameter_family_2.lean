-- Prove2me | solution 2 for FiniteEnergyPlane.exists_xiStructure_parameter_family
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T12:17:26.197858+00:00
-- url     : https://prove2.me/submissions/a406aed7-32d5-4b51-8d1b-58246a42f0f6

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Theorems.hex_57.hex_f2.Thm_FiniteEnergyPlane_exists_contDiff_xiConjugation
import Theorems.hex_b5.hex_73.Thm_FiniteEnergyPlane_isCompatibleXiStructure_xiDeformation
import Theorems.hex_79.hex_09.Thm_FiniteEnergyPlane_eq_of_anticomm_xiDeformation
import Theorems.hex_35.hex_7a.Thm_FiniteEnergyPlane_exists_contDiff_hilbert_feature_dense
import Theorems.hex_c1.hex_4c.Thm_FiniteEnergyPlane_exists_forall_norm_iteratedFDeriv_le_of_contDiff_zero
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface

open Set Metric Filter Topology
open scoped ContDiff

/-! The deformation `J₀ (a - b₁ K - b₂ J₀ K)`, `a = √(1 + b₁² + b₂²)`, of a linear map, and its
derivative in `(b₁, b₂)`. -/


namespace FiniteEnergyPlane

/-- `B = b₁ K + b₂ J₀ K`. -/
noncomputable def pfjB (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ : ℝ) : V 1 →L[ℝ] V 1 :=
  b₁ • K + b₂ • (J₀ ∘L K)

lemma pfd_omega0 (u v : V 1) :
    omega0 u v = -u 1 * v 0 + u 0 * v 1 - u 3 * v 2 + u 2 * v 3 := by
  unfold omega0 dot j0
  simp [Fin.sum_univ_four]
  ring

noncomputable def pfjA (b₁ b₂ : ℝ) : ℝ := Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2)

/-- The deformed structure `J₀ (a - B)`. -/
noncomputable def pfjJ (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ : ℝ) : V 1 →L[ℝ] V 1 :=
  J₀ ∘L (pfjA b₁ b₂ • ContinuousLinearMap.id ℝ (V 1) - pfjB J₀ K b₁ b₂)

/-- Its derivative in the direction `(c₁, c₂)`. -/
noncomputable def pfjD (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) : V 1 →L[ℝ] V 1 :=
  J₀ ∘L (((b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂) • ContinuousLinearMap.id ℝ (V 1) - pfjB J₀ K c₁ c₂)

lemma pfjA_pos (b₁ b₂ : ℝ) : 0 < pfjA b₁ b₂ := Real.sqrt_pos.2 (by positivity)

lemma pfjA_sq (b₁ b₂ : ℝ) : pfjA b₁ b₂ ^ 2 = 1 + b₁ ^ 2 + b₂ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma pfjB_apply (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ : ℝ) (v : V 1) :
    pfjB J₀ K b₁ b₂ v = b₁ • K v + b₂ • J₀ (K v) := rfl

lemma pfjJ_apply (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ : ℝ) (v : V 1) :
    pfjJ J₀ K b₁ b₂ v = J₀ (pfjA b₁ b₂ • v - pfjB J₀ K b₁ b₂ v) := rfl

lemma pfjD_apply (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) (v : V 1) :
    pfjD J₀ K b₁ b₂ c₁ c₂ v =
      J₀ (((b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂) • v - pfjB J₀ K c₁ c₂ v) := rfl

lemma pfjJ_zero (J₀ K : V 1 →L[ℝ] V 1) : pfjJ J₀ K 0 0 = J₀ := by
  ext v
  simp [pfjJ_apply, pfjA, pfjB_apply]

lemma pfjB_add (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) (v : V 1) :
    pfjB J₀ K (b₁ + c₁) (b₂ + c₂) v = pfjB J₀ K b₁ b₂ v + pfjB J₀ K c₁ c₂ v := by
  simp only [pfjB_apply, add_smul]; abel

lemma pfjD_sub (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) (v : V 1) :
    pfjD J₀ K b₁ b₂ c₁ c₂ v - pfjD J₀ K b₁ b₂ d₁ d₂ v = pfjD J₀ K b₁ b₂ (c₁ - d₁) (c₂ - d₂) v := by
  simp only [pfjD_apply, pfjB_apply, ← map_sub]
  congr 1
  rw [sub_smul, sub_smul]
  have : (b₁ * (c₁ - d₁) + b₂ * (c₂ - d₂)) / pfjA b₁ b₂ =
      (b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂ - (b₁ * d₁ + b₂ * d₂) / pfjA b₁ b₂ := by ring
  rw [this, sub_smul]; abel

lemma pfjD_norm_le (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) (v : V 1) :
    ‖pfjD J₀ K b₁ b₂ c₁ c₂ v‖ ≤
      ‖J₀‖ * (1 + ‖K‖ + ‖J₀‖ * ‖K‖) * (|c₁| + |c₂|) * ‖v‖ := by
  have ha := pfjA_pos b₁ b₂
  have hsq := pfjA_sq b₁ b₂
  have hb₁ : |b₁| ≤ pfjA b₁ b₂ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b₂])
  have hb₂ : |b₂| ≤ pfjA b₁ b₂ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b₁])
  have hdot : |(b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂| ≤ |c₁| + |c₂| := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |b₁ * c₁ + b₂ * c₂| ≤ |b₁| * |c₁| + |b₂| * |c₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ pfjA b₁ b₂ * |c₁| + pfjA b₁ b₂ * |c₂| := by gcongr
      _ = (|c₁| + |c₂|) * pfjA b₁ b₂ := by ring
  rw [pfjD_apply, pfjB_apply]
  refine (J₀.le_opNorm _).trans ?_
  rw [mul_assoc ‖J₀‖, mul_assoc ‖J₀‖]
  gcongr
  have hK := K.le_opNorm v
  have hJK := J₀.le_opNorm (K v)
  calc ‖((b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂) • v - (c₁ • K v + c₂ • J₀ (K v))‖
      ≤ |(b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂| * ‖v‖ + (|c₁| * ‖K v‖ + |c₂| * ‖J₀ (K v)‖) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|c₁| + |c₂|) * ‖v‖ + (|c₁| * (‖K‖ * ‖v‖) + |c₂| * (‖J₀‖ * (‖K‖ * ‖v‖))) := by
        gcongr
        exact hJK.trans (by gcongr)
    _ ≤ (1 + ‖K‖ + ‖J₀‖ * ‖K‖) * (|c₁| + |c₂|) * ‖v‖ := by
        have := norm_nonneg v; have := norm_nonneg K; have := norm_nonneg J₀
        have := abs_nonneg c₁; have := abs_nonneg c₂
        nlinarith [mul_nonneg (mul_nonneg ‹0 ≤ ‖J₀‖› ‹0 ≤ ‖K‖›) (mul_nonneg ‹0 ≤ |c₁|› ‹0 ≤ ‖v‖›),
          mul_nonneg ‹0 ≤ ‖K‖› (mul_nonneg ‹0 ≤ |c₂|› ‹0 ≤ ‖v‖›)]
lemma pfm_contDiff_pfjJ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M N : X → V 1 →L[ℝ] V 1} {b₁ b₂ : X → ℝ} (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N)
    (hb₁ : ContDiff ℝ ∞ b₁) (hb₂ : ContDiff ℝ ∞ b₂) :
    ContDiff ℝ ∞ (fun z => pfjJ (M z) (N z) (b₁ z) (b₂ z)) := by
  unfold pfjJ pfjB pfjA
  have hs : ContDiff ℝ ∞ (fun z => Real.sqrt (1 + b₁ z ^ 2 + b₂ z ^ 2)) :=
    ((contDiff_const.add (hb₁.pow 2)).add (hb₂.pow 2)).sqrt fun z => by positivity
  exact hM.clm_comp ((hs.smul contDiff_const).sub ((hb₁.smul hN).add (hb₂.smul (hM.clm_comp hN))))

end FiniteEnergyPlane

/-! Assembly of the parameter family. -/


namespace FiniteEnergyPlane

set_option linter.unusedSectionVars false

/-- The derivative of `t ↦ pfjJ M N (b₁ + t c₁) (b₂ + t c₂)` at `0`. -/
lemma pfm_hasDerivAt (M N : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ => pfjJ M N (b₁ + t * c₁) (b₂ + t * c₂)) (pfjD M N b₁ b₂ c₁ c₂) 0 := by
  have hl₁ : HasDerivAt (fun t : ℝ => b₁ + t * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add b₁
  have hl₂ : HasDerivAt (fun t : ℝ => b₂ + t * c₂) c₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₂).const_add b₂
  have hf : HasDerivAt (fun t : ℝ => 1 + (b₁ + t * c₁) ^ 2 + (b₂ + t * c₂) ^ 2)
      (2 * b₁ * c₁ + 2 * b₂ * c₂) 0 := by
    have := ((hl₁.pow 2).const_add 1).add (hl₂.pow 2)
    exact this.congr_deriv (by norm_num <;> ring)
  have hs := hf.sqrt (by positivity)
  have hsv : (2 * b₁ * c₁ + 2 * b₂ * c₂) / (2 * Real.sqrt (1 + (b₁ + 0 * c₁) ^ 2 + (b₂ + 0 * c₂) ^ 2))
      = (b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂ := by
    simp only [zero_mul, add_zero, pfjA]
    have := pfjA_pos b₁ b₂
    unfold pfjA at this
    field_simp
  rw [hsv] at hs
  have hinner : HasDerivAt (fun t : ℝ => Real.sqrt (1 + (b₁ + t * c₁) ^ 2 + (b₂ + t * c₂) ^ 2) •
      ContinuousLinearMap.id ℝ (V 1) - pfjB M N (b₁ + t * c₁) (b₂ + t * c₂))
      (((b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂) • ContinuousLinearMap.id ℝ (V 1) - pfjB M N c₁ c₂) 0 := by
    unfold pfjB
    exact (hs.smul_const _).sub ((hl₁.smul_const N).add (hl₂.smul_const (M ∘L N)))
  have := (hasDerivAt_const (0 : ℝ) M).clm_comp hinner
  unfold pfjJ pfjD
  convert this using 1
  · ext t : 1; simp [pfjA]
  · simp [pfjA]

theorem exists_xiStructure_parameter_family_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
      ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
        (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
            omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
          ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖ := by
  obtain ⟨K, e, hKs, hes, hKe⟩ := exists_contDiff_xiConjugation H hH J₀ hJ₀
  obtain ⟨L, i1, i2, i3, i4, F, hF, hdense⟩ :=
    exists_contDiff_hilbert_feature_dense (Fin (2 * (1 + 1)))
  have hS : IsCompact (energySurface H) := isCompact_energySurface H hH
  have hK' : ∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
        omega0 (K x v) w = -omega0 v (K x w) := fun x hx => (hKe x hx).2.2.2
  let J : L × L → V 1 → V 1 →L[ℝ] V 1 := fun p y =>
    pfjJ (J₀ y) (K y) (inner ℝ p.1 (F y)) (inner ℝ p.2 (F y))
  have hJs : ContDiff ℝ ∞ (fun q : (L × L) × V 1 => J q.1 q.2) := by
    refine pfm_contDiff_pfjJ (hJ₀.1.comp contDiff_snd) (hKs.comp contDiff_snd) ?_ ?_
    · exact contDiff_fst.fst.inner ℝ (hF.comp contDiff_snd)
    · exact contDiff_fst.snd.inner ℝ (hF.comp contDiff_snd)
  have hJp : ∀ p : L × L, ContDiff ℝ ∞ (J p) := fun p =>
    hJs.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨L × L, inferInstance, inferInstance, inferInstance, inferInstance, J, 1, one_pos,
    ?_, ?_, hJs, ?_⟩
  · -- compatibility
    intro p _
    exact isCompatibleXiStructure_xiDeformation H J₀ K hJ₀ hKs hK' _ _
      (contDiff_const.inner ℝ hF) (contDiff_const.inner ℝ hF)
  · -- `C^k` convergence
    intro k η hη
    obtain ⟨r, hr, hsmall⟩ := exists_forall_norm_iteratedFDeriv_le_of_contDiff_zero
      (fun z : (L × L) × V 1 => J z.1 z.2 - J₀ z.2) (hJs.sub (hJ₀.1.comp contDiff_snd))
      (fun y => by simp [J, pfjJ_zero]) (energySurface H) hS k η hη
    exact ⟨r, hr, fun p hp m hm x hx => hsmall p hp m hm x hx⟩
  · -- richness
    intro p _ A hA hAt ε hε
    let T : V 1 → V 1 := fun x => J₀ x (A x (e x)) - A x (J₀ x (e x))
    let n : V 1 → ℝ := fun x => 2 * omega0 (e x) (J₀ x (e x))
    let τ₁ : V 1 → ℝ := fun x => omega0 (T x) (J₀ x (e x)) / n x
    let τ₂ : V 1 → ℝ := fun x => -omega0 (T x) (e x) / n x
    have hom : Continuous fun z : V 1 × V 1 => omega0 z.1 z.2 := by
      simp only [pfd_omega0]; fun_prop
    have hJc := hJ₀.1.continuous
    have hAc := hA.continuous
    have hec := hes.continuous
    have hJe : Continuous fun x => J₀ x (e x) := hJc.clm_apply hec
    have hTe : Continuous T :=
      (hJc.clm_apply (hAc.clm_apply hec)).sub (hAc.clm_apply hJe)
    have hnc : Continuous n := continuous_const.mul (hom.comp (hec.prodMk hJe))
    have hn0 : ∀ x ∈ energySurface H, n x ≠ 0 := fun x hx =>
      mul_ne_zero two_ne_zero ((hJ₀.2 x hx (e x) (e x) (hKe x hx).1 (hKe x hx).1).2.2.1
        (hKe x hx).2.1).ne'
    have hτ₁ : ContinuousOn τ₁ (energySurface H) :=
      (hom.comp (hTe.prodMk hJe)).continuousOn.div hnc.continuousOn hn0
    have hτ₂ : ContinuousOn τ₂ (energySurface H) :=
      (hom.comp (hTe.prodMk hec)).neg.continuousOn.div hnc.continuousOn hn0
    -- uniform bound for the linearization
    let g : V 1 → ℝ := fun x => ‖J₀ x‖ * (1 + ‖K x‖ + ‖J₀ x‖ * ‖K x‖)
    have hgc : ContinuousOn g (energySurface H) := by
      have := hKs.continuous
      exact (Continuous.continuousOn (by fun_prop))
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hgc
    set ε' := ε / (2 * (|C| + 1)) with hε'
    have hε'p : 0 < ε' := by positivity
    obtain ⟨q₁, hq₁⟩ := hdense (energySurface H) hS τ₁ hτ₁ ε' hε'p
    obtain ⟨q₂, hq₂⟩ := hdense (energySurface H) hS τ₂ hτ₂ ε' hε'p
    refine ⟨(q₁, q₂), fun x hx v hv => ?_⟩
    set b₁ := inner ℝ p.1 (F x)
    set b₂ := inner ℝ p.2 (F x)
    set c₁ := inner ℝ q₁ (F x)
    set c₂ := inner ℝ q₂ (F x)
    -- the derivative
    have hdiff : DifferentiableAt ℝ (fun p' : L × L => J p' x) p :=
      ((hJs.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) p
    have hline : HasDerivAt (fun t : ℝ => p + t • (q₁, q₂)) (q₁, q₂) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q₁, q₂)).const_add p
    have h1 : HasDerivAt (fun t : ℝ => J (p + t • (q₁, q₂)) x)
        (fderiv ℝ (fun p' : L × L => J p' x) p (q₁, q₂)) 0 := by
      have := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      exact this
    have h2 : HasDerivAt (fun t : ℝ => J (p + t • (q₁, q₂)) x)
        (pfjD (J₀ x) (K x) b₁ b₂ c₁ c₂) 0 := by
      have := pfm_hasDerivAt (J₀ x) (K x) b₁ b₂ c₁ c₂
      convert this using 2 with t
      simp only [J, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_left,
        real_inner_smul_left, b₁, b₂, c₁, c₂]
    have hfd : fderiv ℝ (fun p' : L × L => J p' x) p (q₁, q₂) = pfjD (J₀ x) (K x) b₁ b₂ c₁ c₂ :=
      h1.unique h2
    -- the tangent representation
    have hrep : pfjD (J₀ x) (K x) b₁ b₂ (τ₁ x) (τ₂ x) v = A x v :=
      eq_of_anticomm_xiDeformation H hH hx (J₀ x) (K x) (fun v w hv hw => hJ₀.2 x hx v w hv hw)
        (fun v w hv hw => hK' x hx v w hv hw) (hKe x hx).1 (hKe x hx).2.1 (hKe x hx).2.2.1 b₁ b₂
        (A x) (fun w hw => ⟨(hAt x hx w w hw hw).1, (hAt x hx w w hw hw).2.1⟩) hv
    rw [hfd, ← hrep, pfjD_sub]
    refine (pfjD_norm_le _ _ _ _ _ _ v).trans ?_
    have hg := hC x hx
    have hgx : ‖J₀ x‖ * (1 + ‖K x‖ + ‖J₀ x‖ * ‖K x‖) ≤ |C| + 1 := by
      have := (Real.le_norm_self _).trans hg
      have := le_abs_self C
      simp only [g] at *
      linarith
    have hd₁ : |c₁ - τ₁ x| ≤ ε' := by simpa [c₁] using hq₁ x hx
    have hd₂ : |c₂ - τ₂ x| ≤ ε' := by simpa [c₂] using hq₂ x hx
    have hgnn : 0 ≤ ‖J₀ x‖ * (1 + ‖K x‖ + ‖J₀ x‖ * ‖K x‖) := by positivity
    calc ‖J₀ x‖ * (1 + ‖K x‖ + ‖J₀ x‖ * ‖K x‖) * (|c₁ - τ₁ x| + |c₂ - τ₂ x|) * ‖v‖
        ≤ (|C| + 1) * (ε' + ε') * ‖v‖ := by gcongr
      _ = ε * ‖v‖ := by
        rw [hε']; field_simp; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
      ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
        (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
            omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
          ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖ :=
  exists_xiStructure_parameter_family_aux H hH J₀ hJ₀
