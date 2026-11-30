-- Prove2me | solution 1 for Auto.integral_bigU_mul_conj_bigU_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:03:35.543527+00:00
-- url     : https://prove2.me/submissions/839a5a03-93b7-487f-bf76-73656fd5cc89

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_fc.hex_f1.Thm_Auto_disjoint_Eband
public import Theorems.hex_3c.hex_ee.Thm_Auto_integral_prod_mul_conj_prod_eq_zero
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_72.hex_a5.Thm_Auto_conj_bigU_eq
public import Theorems.hex_ec.hex_de.Thm_P2M_Auto_disjoint_add_of_disjoint_sub__4b8756057848
public import Theorems.hex_55.hex_81.Thm_Auto_sub_capSector_subset_Eband_of_psi
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_de.hex_51.Thm_Auto_integrable_quadruple
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hc : ∀ i j : Fin M, c j - c i = 11 * w * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ))
    (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f n)) ξ)
      ⊆ capSector w (capInterval w (c n)))
    {s s' : ℕ} (hss : s + 4 ≤ s') :
    ∫ x, bigU (fun n x ↦ f n x) s x * conj (bigU (fun n x ↦ f n x) s' x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) = 0 := by
  have hmem : ∀ n : Fin M, MemLp (fun x ↦ f n x) 4
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := fun n ↦ (f n).memLp 4 _
  have hD : (0:ℝ) < 11 * w := by linarith
  -- the term of the quadruple expansion
  set T : Fin M → Fin M → Fin M → Fin M → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun i j k l x ↦
      ((psi (((2:ℝ)⁻¹) ^ s * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ)) : ℂ) *
        (psi (((2:ℝ)⁻¹) ^ s' * (((l : ℤ) - (k : ℤ) : ℤ) : ℝ)) : ℂ)) *
          ((f i x * f l x) * conj (f k x * f j x)) with hT
  have hint : ∀ i j k l : Fin M, Integrable (fun x ↦ T i j k l x)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
    intro i j k l
    exact (integrable_quadruple hmem i l k j).const_mul _
  have hterm : ∀ i j k l : Fin M,
      (∫ x, T i j k l x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))) = 0 := by
    intro i j k l
    by_cases h1 : psi (((2:ℝ)⁻¹) ^ s * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ)) = 0
    · simp only [hT, h1]
      simp
    by_cases h2 : psi (((2:ℝ)⁻¹) ^ s' * (((l : ℤ) - (k : ℤ) : ℤ) : ℝ)) = 0
    · simp only [hT, h2]
      simp
    have hb1 := sub_capSector_subset_Eband_of_psi hw hc h1
    have hb2 := sub_capSector_subset_Eband_of_psi hw hc h2
    have hdsub : Disjoint
        (capSector w (capInterval w (c i)) - capSector w (capInterval w (c j)))
        (capSector w (capInterval w (c k)) - capSector w (capInterval w (c l))) :=
      Set.disjoint_of_subset hb1 hb2 (disjoint_Eband hD hss)
    have hdisj : Disjoint
        (capSector w (capInterval w (c i)) + capSector w (capInterval w (c l)))
        (capSector w (capInterval w (c k)) + capSector w (capInterval w (c j))) :=
      disjoint_add_of_disjoint_sub' hdsub
    have hzero := integral_prod_mul_conj_prod_eq_zero (f i) (f l) (f k) (f j)
      (hsupp i) (hsupp l) (hsupp k) (hsupp j) hdisj
    simp only [hT]
    rw [MeasureTheory.integral_const_mul, hzero, mul_zero]
  -- expand the product into a quadruple sum
  have hx : ∀ x : EuclideanSpace ℝ (Fin 3),
      bigU (fun n x ↦ f n x) s x * conj (bigU (fun n x ↦ f n x) s' x)
        = ∑ i : Fin M, ∑ k : Fin M, ∑ j : Fin M, ∑ l : Fin M, T i j k l x := by
    intro x
    rw [bigU, conj_bigU_eq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hT, map_mul]
    push_cast
    ring
  rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hx),
    MeasureTheory.integral_finsetSum _ (fun i _ ↦ MeasureTheory.integrable_finsetSum _
      fun k _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
        MeasureTheory.integrable_finsetSum _ fun l _ ↦ hint i j k l)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ (fun k _ ↦ MeasureTheory.integrable_finsetSum _
    fun j _ ↦ MeasureTheory.integrable_finsetSum _ fun l _ ↦ hint i j k l)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ (fun j _ ↦ MeasureTheory.integrable_finsetSum _
    fun l _ ↦ hint i j k l)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ (fun l _ ↦ hint i j k l)]
  exact Finset.sum_eq_zero fun l _ ↦ hterm i j k l
end Auto
