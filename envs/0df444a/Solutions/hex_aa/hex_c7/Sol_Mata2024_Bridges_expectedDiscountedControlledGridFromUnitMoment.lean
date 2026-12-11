-- Prove2me | solution 1 for Mata2024.Bridges.expectedDiscountedControlledGridFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:15.749039+00:00
-- url     : https://prove2.me/submissions/aec54965-ed0c-4a02-869b-0ed54cc329ac

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_00.hex_4e.Thm_Noba2021_Bridges_discountedControlledGridTelescopes
import Theorems.hex_70.hex_b3.Thm_Mata2024_Bridges_controlledGridStepExactFromUnitMoment
import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0≤q) (π : Policy Ω) (hπ : Admissible M q x π)
    (w g : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hg : Measurable g)
    (A d : ℝ) (hd : 0≤d) (hA : ∀ᵐ ω ∂P, ∀ t, reserve M x π t ω∈Icc 0 A)
    (δ : ℝ≥0) (N : ℕ)
    (hFree : ∀ s : ℝ≥0, Integrable (fun ω => ∫ z,w (reserve M x π s ω+M.X δ z) ∂P) P)
    (hgB : ∃ K : ℝ, ∀ y∈Icc (0:ℝ) A, |g y|≤K)
    (hApprox : ∀ y∈Icc (0:ℝ) A,
      |Real.exp (-q*(δ:ℝ))*(∫ z, w (y+M.X δ z) ∂P)-w y-(δ:ℝ)*g y|≤(δ:ℝ)*d) :
    let t (i : ℕ) := (i:ℝ≥0)*δ
    let V (s : ℝ≥0) := reserve M x π s
    let b (i : ℕ) := Real.exp (-q*(t i:ℝ))
    let l (i : ℕ) (ω : Ω) := π.L (t (i+1)) ω-π.L (t i) ω
    let r (i : ℕ) (ω : Ω) := π.R (t (i+1)) ω-π.R (t i) ω
    let C₀ (i : ℕ) (ω : Ω) :=
      w (V (t (i+1)) ω)-w (V (t (i+1)) ω+l i ω-r i ω)+l i ω-β*r i ω
    |b N*(∫ ω,w (V (t N) ω) ∂P)-(∫ ω,w (V 0 ω) ∂P)
      + (∑ i ∈ Finset.range N,b (i+1)*((∫ ω,l i ω ∂P)-β*(∫ ω,r i ω ∂P)))
      - (δ:ℝ)*(∑ i ∈ Finset.range N,b i*(∫ ω,g (V (t i) ω) ∂P))
      - (∑ i ∈ Finset.range N,b (i+1)*(∫ ω,C₀ i ω ∂P))|≤(N:ℝ)*(δ:ℝ)*d := by
  dsimp only
  let t (i : ℕ) := (i:ℝ≥0)*δ
  let U := reserve M x π
  let b (i : ℕ) := Real.exp (-q*(t i:ℝ))
  let l (i : ℕ) (ω : Ω) := π.L (t (i+1)) ω-π.L (t i) ω
  let r (i : ℕ) (ω : Ω) := π.R (t (i+1)) ω-π.R (t i) ω
  let C₀ (i : ℕ) (ω : Ω) := w (U (t (i+1)) ω)-w (U (t (i+1)) ω+l i ω-r i ω)+l i ω-β*r i ω
  let W (i : ℕ) := b i*(∫ ω,w (U (t i) ω) ∂P)
  let A₀ (i : ℕ) := b (i+1)*((∫ ω,l i ω ∂P)-β*(∫ ω,r i ω ∂P))
  let C₁ (i : ℕ) := ∫ ω,C₀ i ω ∂P
  let G (i : ℕ) := b i*(∫ ω,g (U (t i) ω) ∂P)
  let V (s : ℝ≥0) (ω : Ω) := ∫ z,w (U s ω+M.X δ z) ∂P
  let V₁ (i : ℕ) := ∫ ω,V (t i) ω ∂P
  have ht (i : ℕ) : t (i+1)=t i+δ := by simp [t,add_mul]
  have hb₀ : b 0=1 := by simp [b,t]
  have hb (i : ℕ) : b (i+1)=b i*Real.exp (-q*(δ:ℝ)) := by
    unfold b
    rw [ht,NNReal.coe_add,mul_add,Real.exp_add]
  have hb' (i : ℕ) : b i∈Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (t i).coe_nonneg)⟩
  have hU (s : ℝ≥0) : Measurable (U s) :=
    (((measurable_const.add (M.adapted s)).sub (hπ.1.1 s)).add (hπ.1.2.1 s)).mono (F.le s) le_rfl
  have hWi (s : ℝ≥0) : Integrable (fun ω => w (U s ω)) P := by
    have H (y : ℝ) : |w y|≤|w 0|+(L:ℝ)*|y| := by
      have h := hw.norm_sub_le y 0
      simp only [Real.norm_eq_abs,sub_zero] at h
      linarith [abs_sub_abs_le_abs_sub (w y) (w 0)]
    refine Integrable.of_bound (hw.continuous.measurable.comp (hU s)).aestronglyMeasurable
      (|w 0|+(L:ℝ)*A) (hA.mono fun ω ho => ?_)
    rw [Real.norm_eq_abs]
    have hAbs : |U s ω|≤A := by rw [abs_of_nonneg (ho s).1]; exact (ho s).2
    exact (H _).trans (add_le_add_right (mul_le_mul_of_nonneg_left hAbs L.coe_nonneg) _)
  obtain ⟨K,hK⟩ := hgB
  have hGi (s : ℝ≥0) : Integrable (fun ω => g (U s ω)) P :=
    Integrable.of_bound (hg.comp (hU s)).aestronglyMeasurable K
      (hA.mono (fun ω ho => by rw [Real.norm_eq_abs]; exact hK _ (ho s)))
  have hE (i : ℕ) (_ : i<N) : W (i+1)+A₀ i-0=b (i+1)*(V₁ i+C₁ i) := by
    have H := (Mata2024.Bridges.controlledGridStepExactFromUnitMoment M hM q x β hq π hπ w L hw (t i) δ).2
    rw [← ht i] at H
    dsimp only [W,A₀,V₁,V,C₁,l,r,C₀]
    linear_combination b (i+1) * H
  have hErr (i : ℕ) (_ : i<N) :
      |b (i+1)*V₁ i-W i-(δ:ℝ)*G i|≤(δ:ℝ)*d := by
    let Z (ω : Ω) := Real.exp (-q*(δ:ℝ))*V (t i) ω - w (U (t i) ω) -(δ:ℝ)*g (U (t i) ω)
    have hZ : Integrable Z P := (((hFree (t i)).const_mul _).sub (hWi _)).sub ((hGi _).const_mul _)
    have Hnorm := norm_integral_le_of_norm_le (integrable_const (μ:=P) ((δ:ℝ)*d))
      (hA.mono (fun ω ho => by rw [Real.norm_eq_abs]; exact hApprox _ (ho (t i))))
    rw [integral_const,probReal_univ,one_smul,Real.norm_eq_abs] at Hnorm
    have he : b (i+1)*V₁ i-W i-(δ:ℝ)*G i = b i*(∫ ω,Z ω ∂P) := by
      unfold Z V₁ W G
      rw [hb]
      have hSub' := integral_sub (((hFree (t i)).const_mul (Real.exp (-q*(δ:ℝ)))).sub (hWi (t i))) ((hGi (t i)).const_mul (δ:ℝ))
      have hSub := integral_sub ((hFree (t i)).const_mul (Real.exp (-q*(δ:ℝ)))) (hWi (t i))
      simp only [Pi.sub_apply] at hSub hSub'
      rw [hSub',hSub,integral_const_mul,integral_const_mul]
      ring
    rw [he,abs_mul,abs_of_nonneg (hb' i).1]
    exact (mul_le_mul_of_nonneg_left Hnorm (hb' i).1).trans
      (mul_le_of_le_one_left (mul_nonneg δ.coe_nonneg hd) (hb' i).2)
  have H := Noba2021.Bridges.discountedControlledGridTelescopes N (δ:ℝ) d δ.coe_nonneg hd
    b W A₀ (fun _ => 0) C₁ G V₁ (fun i _ => hb' _) hE hErr
  simpa only [W,A₀,G,C₁,C₀,b,hb₀,t,Nat.cast_zero,zero_mul,NNReal.coe_zero,mul_zero,Real.exp_zero,one_mul,
    Finset.sum_const_zero,sub_zero] using H
