-- Prove2me | solution 1 for SymBoolFunc.endpoint_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:56:06.519927+00:00
-- url     : https://prove2.me/submissions/76d96505-313d-46cf-bd7c-abd31dec9a29

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Theorems.hex_c2.hex_19.Thm_SymBoolFunc_endpointZeros_spec
import Theorems.hex_b8.hex_05.Thm_SymBoolFunc_endpoint_step1
import Theorems.hex_01.hex_99.Thm_SymBoolFunc_endpoint_step2
import Theorems.hex_ce.hex_41.Thm_SymBoolFunc_endpoint_step3
import Theorems.hex_01.hex_c9.Thm_SymBoolFunc_endpoint_step4
import Theorems.hex_28.hex_4e.Thm_SymBoolFunc_natDegree_binTransform
import Theorems.hex_9e.hex_71.Thm_SymBoolFunc_shigh_le
import Theorems.hex_7a.hex_13.Thm_SymBoolFunc_term2_le
import Theorems.hex_aa.hex_f4.Thm_SymBoolFunc_term4_le

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem natDegree_binTransform_le (n : ℕ) (f : ℂ[X]) : (binTransform n f).natDegree ≤ n := by
  unfold binTransform
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hl1 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)).natDegree ≤ 1 := by compute_degree
  have hl2 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)).natDegree ≤ 1 := by compute_degree
  calc _ ≤ (0 + k * 1) + (n - k) * 1 := by
        refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) ?_)
        · exact add_le_add (natDegree_C (R := ℂ) _).le
            ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl1))
        · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl2)
    _ = n := by omega

/-- The binomial transform as a linear map. -/
noncomputable def binTransformLin (n : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun := binTransform n
  map_add' f g := by
    simp only [binTransform, eval_add, mul_add, C_add, add_mul, sum_add_distrib]
  map_smul' c f := by
    simp only [binTransform, RingHom.id_apply, mul_sum, smul_eq_C_mul]
    apply sum_congr rfl; intro k _
    rw [eval_mul, eval_C, show (n.choose k : ℂ) * (c * f.eval ((n : ℂ) - 2 * k)) =
      c * ((n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k)) by ring, C_mul]
    ring

theorem binTransform_sub (n : ℕ) (f g : ℂ[X]) :
    binTransform n (f - g) = binTransform n f - binTransform n g :=
  (binTransformLin n).map_sub f g

theorem binTransform_C {n : ℕ} (hn : 0 < n) (c : ℂ) : binTransform n (C c) = C c := by
  have h1 : C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X) + C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X) =
      1 := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← mul_add, show C (n : ℂ) - X + (C (n : ℂ) + X) = C (2 * n : ℂ) by
        rw [C_mul, C_ofNat]; ring,
      ← C_mul, show (1 / (2 * n : ℂ)) * (2 * n) = 1 by field_simp, C_1]
  have h := (add_pow (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X))
    (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) n).symm
  rw [h1, one_pow] at h
  rw [binTransform]
  simp only [eval_C]
  calc _ = C c * ∑ k ∈ range (n + 1), (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)) ^ k *
        (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) ^ (n - k) * (n.choose k : ℂ[X]) := by
        rw [mul_sum]; apply sum_congr rfl; intro k _; rw [C_mul, map_natCast]; ring
    _ = C c := by rw [h, mul_one]

theorem mem_degreeLT_succ_iff {n : ℕ} {f : ℂ[X]} :
    f ∈ degreeLT ℂ (n + 1) ↔ f.natDegree ≤ n := by
  rw [mem_degreeLT]
  by_cases hf : f = 0
  · simp [hf]
  · rw [degree_eq_natDegree hf]
    constructor
    · intro h; exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
    · intro h; exact_mod_cast Nat.lt_succ_of_le h

/-- Lemma `lem:binomial-transform`(a): the transform is a bijection of the polynomials of
degree at most `n`. -/
theorem binTransform_bijOn {n : ℕ} (hn : 0 < n) :
    Set.BijOn (binTransform n) {f | f.natDegree ≤ n} {f | f.natDegree ≤ n} := by
  have hinj : Set.InjOn (binTransform n) {f | f.natDegree ≤ n} := by
    intro f hf g hg hfg
    have h0 : binTransform n (f - g) = 0 := by rw [binTransform_sub, hfg, sub_self]
    have hd : (f - g).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hf hg)
    have h1 := natDegree_binTransform hn hd
    rw [h0, natDegree_zero] at h1
    have hc : f - g = C ((f - g).coeff 0) := eq_C_of_natDegree_eq_zero h1.symm
    rw [hc, binTransform_C hn, C_eq_zero] at h0
    rw [h0, C_0, sub_eq_zero] at hc
    exact hc
  refine ⟨fun f _ ↦ natDegree_binTransform_le n f, hinj, ?_⟩
  let L : degreeLT ℂ (n + 1) →ₗ[ℂ] degreeLT ℂ (n + 1) :=
    (binTransformLin n).restrict
      (fun f _ ↦ mem_degreeLT_succ_iff.2 (natDegree_binTransform_le n f))
  have : FiniteDimensional ℂ (degreeLT ℂ (n + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (n + 1)).symm
  have hLinj : Function.Injective L := fun a b hab ↦ Subtype.ext
    (hinj (mem_degreeLT_succ_iff.1 a.2) (mem_degreeLT_succ_iff.1 b.2) (congrArg Subtype.val hab))
  have hLsurj := LinearMap.injective_iff_surjective.mp hLinj
  intro G hG
  obtain ⟨f, hf⟩ := hLsurj ⟨G, mem_degreeLT_succ_iff.2 hG⟩
  exact ⟨f.1, mem_degreeLT_succ_iff.1 f.2, congrArg Subtype.val hf⟩

theorem coeff_testGF (n : ℕ) (f : ℂ[X]) (k : ℕ) :
    (testGF n f).coeff k =
      if k ≤ n then (-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k) else 0 := by
  rw [testGF, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem ShortAnnihilator.one_le_norm_eval_zero {C : CentralData S} (A : ShortAnnihilator C) :
    1 ≤ ‖A.Ac.eval 0‖ := by
  rw [← coeff_zero_eq_eval_zero, ShortAnnihilator.Ac, coeff_map, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs A.coeff_zero_ne

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem natDegree_endpointTest_le (m : ℕ) (q u : ℝ) : (endpointTest m q u).natDegree ≤ m := by
  unfold endpointTest
  refine natDegree_comp_le.trans ?_
  have h1 : (C (1 / 2 : ℂ) * (X - C (u : ℂ))).natDegree ≤ 1 := by compute_degree
  have h2 : (geomTailPoly m q).natDegree ≤ m := by
    unfold geomTailPoly
    refine natDegree_sum_le_of_forall_le _ _ fun a ha ↦ ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    refine natDegree_comp_le.trans ?_
    have h3 : (X - 1 : ℂ[X]).natDegree ≤ 1 := by compute_degree
    rw [descPochhammer_natDegree]
    have := Nat.lt_succ_iff.mp (mem_range.mp ha)
    nlinarith
  nlinarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem sharp_coeff_ne_zero {n : ℕ} (hn : 0 < n) {μ : ℂ} (hμ : μ ≠ 0) :
    ((n : ℂ) - xCoord n μ)⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro h
  have hx : xCoord n μ = n := by linear_combination -h
  unfold xCoord at hx
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases h1 : (1 : ℂ) - μ = 0
  · rw [h1, div_zero] at hx; exact hn' hx.symm
  · rw [div_eq_iff h1] at hx
    have : (n : ℂ) * (2 * μ) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · exact hn' h
    · exact hμ (by linear_combination h / 2)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mu_ne_zero (i : Fin F.K) : F.mu i ≠ 0 := by
  rw [FilterData.mu]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem natDegree_normRootPoly_le (u : ℂ) (Z : Multiset ℂ) :
    (normRootPoly u Z).natDegree ≤ Multiset.card Z := by
  rw [normRootPoly]
  refine (natDegree_multiset_prod_le _).trans ?_
  rw [Multiset.map_map]
  calc ((Z.map ((natDegree) ∘ fun ζ ↦ C (u - ζ)⁻¹ * (X - C ζ))).sum)
      ≤ (Z.map fun _ ↦ 1).sum := Multiset.sum_map_le_sum_map _ _ fun ζ _ ↦ by
        simp only [Function.comp_apply]
        exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
    _ = Multiset.card Z := by simp

/-- A sub-multiset of zeros divides `Q`. -/
theorem prod_X_sub_C_dvd_normRootPoly {u : ℂ} {Z Z' : Multiset ℂ} (hZ' : Z' ≤ Z) :
    (Z'.map fun ζ ↦ X - C ζ).prod ∣ normRootPoly u Z := by
  obtain ⟨Z'', rfl⟩ := Multiset.le_iff_exists_add.mp hZ'
  rw [normRootPoly, Multiset.map_add, Multiset.prod_add]
  refine dvd_mul_of_dvd_left ?_ _
  have key : ∀ W : Multiset ℂ, (W.map fun ζ ↦ C (u - ζ)⁻¹ * (X - C ζ)).prod =
      C (W.map fun ζ ↦ (u - ζ)⁻¹).prod * (W.map fun ζ ↦ X - C ζ).prod := by
    intro W
    induction W using Multiset.induction with
    | empty => simp
    | cons a W ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, C_mul]; ring
  rw [key]
  exact dvd_mul_left _ _

theorem norm_eval_le_coeffL1Norm_of_le (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ coeffL1Norm P := by
  rw [eval_eq_sum]
  calc
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j‖ := sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    _ = _ := rfl

section Bounds

variable {A : ℂ[X]} {n : ℕ} {u : ℝ} {Z : Multiset ℂ}

theorem natDegree_annApprox_le (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) (NT : ℕ) :
    (annApprox A n u Z NT).natDegree ≤ Multiset.card Z + NT := by
  rw [annApprox]
  refine natDegree_mul_le.trans (add_le_add (natDegree_normRootPoly_le u Z) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_pow_le.trans ?_
  have := natDegree_X_sub_C_le (R := ℂ) u
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  nlinarith

theorem prod_X_sub_C_dvd_annApprox {A : ℂ[X]} {n : ℕ} {u : ℂ} {Z Z' : Multiset ℂ} (NT : ℕ)
    (hZ' : Z' ≤ Z) : (Z'.map fun ζ ↦ X - C ζ).prod ∣ annApprox A n u Z NT :=
  (prod_X_sub_C_dvd_normRootPoly hZ').trans (dvd_mul_right _ _)

end Bounds

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem testPairing_eq_sum_coeff (n : ℕ) (f : ℂ[X]) (w : ℤ → ℂ) :
    testPairing n f w = ∑ k ∈ range (n + 1), (testGF n f).coeff k * w k := by
  rw [testPairing]; refine sum_congr rfl fun k hk ↦ ?_
  rw [coeff_testGF, ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk))]

/-- The four-term split `eq:four-term-split`. -/
theorem endpoint_split {n nb : ℕ} (hnb : nb ≤ n) (A T T' : ℂ[X]) (X v E : ℤ → ℂ)
    (hE : ∀ k, E k = X k - v k) (h0 : ∑ k ∈ range (n + 1), T'.coeff k * X k = 0) :
    ∑ k ∈ range (nb + 1), (A * T).coeff k * E k =
      ∑ k ∈ range (nb + 1), (A * T - T').coeff k * E k -
        ∑ k ∈ range (n + 1), T'.coeff k * v k -
        ∑ k ∈ Ico (nb + 1) (n + 1), T'.coeff k * E k := by
  have h1 : ∑ k ∈ range (n + 1), T'.coeff k * E k = -∑ k ∈ range (n + 1), T'.coeff k * v k := by
    simp only [hE, mul_sub, sum_sub_distrib, h0, zero_sub]
  have h2 : ∑ k ∈ range (n + 1), T'.coeff k * E k = ∑ k ∈ range (nb + 1), T'.coeff k * E k +
      ∑ k ∈ Ico (nb + 1) (n + 1), T'.coeff k * E k :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  simp only [coeff_sub, sub_mul, sum_sub_distrib]
  linear_combination h1 - h2

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

theorem card_endpointZeros (F : FilterData C W η) (α : ℝ) (m : ℕ) :
    Multiset.card (endpointZeros F α m) =
      4 * m + Multiset.card (F.Pret.roots.filter (fun a ↦ rootAngle a < α)) + F.K := by
  simp [endpointZeros]

theorem pow_le_exp_nat_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ Real.exp b) (k : ℕ) :
    a ^ k ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ ha hab k

theorem exp_ge_of_d9 {k : ℕ} : (2.718 : ℝ) ^ k ≤ Real.exp k := by
  have h := Real.exp_one_gt_d9
  have : Real.exp k = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [this]; exact pow_le_pow_left₀ (by norm_num) (by linarith) k

theorem thirtyfour_le_exp_four : (34 : ℝ) ≤ Real.exp 4 := by
  have := exp_ge_of_d9 (k := 4); push_cast at this; nlinarith

theorem sixty_le_exp_five : (60 : ℝ) ≤ Real.exp 5 := by
  have := exp_ge_of_d9 (k := 5); push_cast at this; nlinarith

theorem exp_seven_ge : (435 : ℝ) ≤ Real.exp 7 := by
  have := exp_ge_of_d9 (k := 7); push_cast at this; nlinarith

/-- `x + c ≤ e^x/K`-type growth: for `x ≥ 100`, `K (x + c) ≤ e^x` when `K (x + c) ≤ x²/2`. -/
theorem le_exp_of_quadratic {x y : ℝ} (hx : 0 ≤ x) (h : y ≤ x ^ 2 / 2) : y ≤ Real.exp x := by
  have := Real.quadratic_le_exp_of_nonneg hx; linarith

/-- The bound on `M₀ = H_A 60^{B_Q} 34^{N_T+1} V_H`. -/
theorem M0_le {m Z : ℕ} {HA Vf ℓ Ch L : ℝ} (hm1 : 1 ≤ m) (hZ : Z ≤ 6 * m) (_hHA0 : 0 ≤ HA)
    (hHA : HA ≤ Real.exp (Ch * ℓ)) (hVf0 : 0 ≤ Vf) (hVf : Vf ≤ Real.exp (m * (L + 7))) :
    HA * 60 ^ Z * 34 ^ (16 * m + 1) * Vf ≤ Real.exp (Ch * ℓ + m * L + 105 * m) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h60 : (60 : ℝ) ^ Z ≤ Real.exp (30 * m) := by
    refine (pow_le_exp_nat_mul (by norm_num) sixty_le_exp_five Z).trans (Real.exp_le_exp.mpr ?_)
    have : (Z : ℝ) ≤ 6 * m := by exact_mod_cast hZ
    linarith
  have h34 : (34 : ℝ) ^ (16 * m + 1) ≤ Real.exp (68 * m) := by
    refine (pow_le_exp_nat_mul (by norm_num) thirtyfour_le_exp_four _).trans
      (Real.exp_le_exp.mpr ?_)
    push_cast; linarith
  calc HA * 60 ^ Z * 34 ^ (16 * m + 1) * Vf
      ≤ Real.exp (Ch * ℓ) * Real.exp (30 * m) * Real.exp (68 * m) * Real.exp (m * (L + 7)) := by
        gcongr
    _ = Real.exp (Ch * ℓ + m * L + 105 * m) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf

/-- The main term error (Step 1) is at most `3 e^{-4}`. -/
theorem term1_le {m : ℕ} {ℓ Ch κ H₀ Sg L HA Tl Vf nb : ℝ} (hm1 : 1 ≤ m) (hHA0 : 0 ≤ HA)
    (hHA : HA ≤ Real.exp (Ch * ℓ)) (_hTl0 : 0 ≤ Tl) (hTl : Tl ≤ Real.exp (ℓ - κ * m))
    (hVf0 : 0 ≤ Vf) (hVf : Vf ≤ Real.exp (m * (L + 7))) (_hnb0 : 0 ≤ nb)
    (hnb : nb ≤ Real.exp ℓ) (hSg : Sg = m * Real.exp L) (hL : 200 ≤ L)
    (hκm : (Ch + 2) * ℓ + 4 ≤ κ * m) (hmH : (Ch + 3) * ℓ + H₀ + 8 ≤ m) (hℓ : 0 ≤ ℓ)
    (_hCh : 0 ≤ Ch) :
    Tl * (HA * Real.exp ℓ) + HA * Real.exp (H₀ - 32 * Sg) +
      nb * (Vf * Real.exp (1.005 * Sg)) * (HA * Real.exp (H₀ - 32 * Sg)) ≤
        3 * Real.exp (-4) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have heL : L + 8 ≤ Real.exp L := le_exp_of_quadratic (by linarith) (by nlinarith)
  have hSg1 : (m : ℝ) * (L + 8) ≤ Sg := by
    rw [hSg]; exact mul_le_mul_of_nonneg_left heL (by linarith)
  have h1 : Tl * (HA * Real.exp ℓ) ≤ Real.exp (-4) := by
    calc Tl * (HA * Real.exp ℓ) ≤ Real.exp (ℓ - κ * m) * (Real.exp (Ch * ℓ) * Real.exp ℓ) := by
          gcongr
      _ = Real.exp ((Ch + 2) * ℓ - κ * m) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
  have h2 : HA * Real.exp (H₀ - 32 * Sg) ≤ Real.exp (-4) := by
    calc HA * Real.exp (H₀ - 32 * Sg) ≤ Real.exp (Ch * ℓ) * Real.exp (H₀ - 32 * Sg) := by gcongr
      _ = Real.exp (Ch * ℓ + H₀ - 32 * Sg) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
  have h3 : nb * (Vf * Real.exp (1.005 * Sg)) * (HA * Real.exp (H₀ - 32 * Sg)) ≤
      Real.exp (-4) := by
    calc nb * (Vf * Real.exp (1.005 * Sg)) * (HA * Real.exp (H₀ - 32 * Sg))
        ≤ Real.exp ℓ * (Real.exp (m * (L + 7)) * Real.exp (1.005 * Sg)) *
          (Real.exp (Ch * ℓ) * Real.exp (H₀ - 32 * Sg)) := by gcongr
      _ = Real.exp ((Ch + 1) * ℓ + m * (L + 7) + H₀ - 30.995 * Sg) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- The retained term (Step 3) is at most `e^{-4}`. -/
theorem term3_le {M0 B0 a b : ℝ} (_hM00 : 0 ≤ M0) (hM0 : M0 ≤ Real.exp B0)
    (hab : B0 + 4 ≤ a - b) : Real.exp (-a) * M0 * Real.exp b ≤ Real.exp (-4) := by
  calc Real.exp (-a) * M0 * Real.exp b ≤ Real.exp (-a) * Real.exp B0 * Real.exp b := by gcongr
    _ = Real.exp (-a + B0 + b) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)

/-- `V_H ≤ e^{m(L+7)}` when `1 - q ≤ 2.01κ` and `κu = m e^L`. -/
theorem endVH_le' {m : ℕ} (hm1 : 1 ≤ m) {q κ u L : ℝ} (hq1 : q ≤ 1) (h1q : 1 - q ≤ 2.01 * κ)
    (hu0 : 0 ≤ u) (hL0 : 0 ≤ L) (hκu : κ * u = m * Real.exp L) :
    (24 * (1 + (1 - q) * (17 / 2 * u) / m)) ^ m ≤ Real.exp (m * (L + 7)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have heL : 1 ≤ Real.exp L := Real.one_le_exp hL0
  have h1 : (1 - q) * (17 / 2 * u) / m ≤ 17.085 * Real.exp L := by
    rw [div_le_iff₀ (by linarith)]
    calc (1 - q) * (17 / 2 * u) ≤ 2.01 * κ * (17 / 2 * u) :=
          mul_le_mul_of_nonneg_right h1q (by positivity)
      _ = 17.085 * (κ * u) := by ring
      _ = 17.085 * Real.exp L * m := by rw [hκu]; ring
  have h2 : 24 * (1 + (1 - q) * (17 / 2 * u) / m) ≤ Real.exp (L + 7) := by
    rw [Real.exp_add]
    have := exp_seven_ge
    nlinarith
  have h0 : 0 ≤ 24 * (1 + (1 - q) * (17 / 2 * u) / m) := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  calc (24 * (1 + (1 - q) * (17 / 2 * u) / m)) ^ m ≤ Real.exp (L + 7) ^ m :=
        pow_le_pow_left₀ h0 h2 m
    _ = Real.exp (m * (L + 7)) := by rw [← Real.exp_nat_mul]

/-- The left-tail factor `T_l = q^{(m+2)/2}/(1-q) ≤ e^{ℓ - κ m}`. -/
theorem Tl_le {m : ℕ} {q κ ℓ : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-2 * κ)) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 2) (hκℓ : 1 / κ ≤ Real.exp ℓ) :
    q ^ (((m : ℝ) + 2) / 2) / (1 - q) ≤ Real.exp (ℓ - κ * m) := by
  have he : Real.exp (-2 * κ) ≤ 1 - κ := by
    have h1 := Real.add_one_le_exp (2 * κ)
    have h2 : Real.exp (-2 * κ) * Real.exp (2 * κ) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-2 * κ) := Real.exp_pos _
    nlinarith
  have h1q : κ ≤ 1 - q := by linarith
  have hpow : q ^ (((m : ℝ) + 2) / 2) ≤ Real.exp (-(κ * m)) := by
    calc q ^ (((m : ℝ) + 2) / 2) ≤ Real.exp (-2 * κ) ^ (((m : ℝ) + 2) / 2) :=
          Real.rpow_le_rpow hq0.le hq (by positivity)
      _ = Real.exp (-2 * κ * (((m : ℝ) + 2) / 2)) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (-(κ * m)) := Real.exp_le_exp.mpr (by nlinarith)
  calc q ^ (((m : ℝ) + 2) / 2) / (1 - q) ≤ Real.exp (-(κ * m)) / κ :=
        div_le_div₀ (Real.exp_pos _).le hpow hκ0 h1q
    _ = Real.exp (-(κ * m)) * (1 / κ) := by ring
    _ ≤ Real.exp (-(κ * m)) * Real.exp ℓ := by gcongr
    _ = Real.exp (ℓ - κ * m) := by rw [← Real.exp_add]; ring_nf

/-- The exponent of the retained term (Step 3). -/
theorem step3_exponent {n αt α τ ε κ CF M ℓ Sg c₁ w : ℝ} (hw : 1 ≤ w) (hε : ε = 1 / (10 * w))
    (hτ : τ = ε * αt / 4) (hα : αt * (1 + ε) ≤ α) (hαt : 1.99 * κ ≤ αt) (hαt' : αt ≤ 2.02 * κ)
    (hκ : κ ≤ c₁ * w / M) (hSg : Sg = n * κ ^ 2) (hn : 0 ≤ n) (hM : 0 < M) (hℓ : 0 ≤ ℓ)
    (hCF : 0 ≤ CF) (hκ0 : 0 ≤ κ) (_hc1 : 0 ≤ c₁) :
    0.977 * ε * Sg - 0.0505 * CF * c₁ * M * ℓ ≤
      n / 8 * (α ^ 2 - αt ^ 2) - (n * τ ^ 2 / 2 + CF * M ^ 2 * ℓ * τ) := by
  have hw0 : 0 < w := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 10 := by rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεw : ε * w = 1 / 10 := by rw [hε]; field_simp
  have hαt0 : 0 ≤ αt := by linarith
  have hα0 : 0 ≤ αt * (1 + ε) := by positivity
  have h1 : 2 * ε * αt ^ 2 ≤ α ^ 2 - αt ^ 2 := by
    have : (αt * (1 + ε)) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hα0 hα 2
    nlinarith [sq_nonneg (ε * αt)]
  have h2 : n * τ ^ 2 / 2 ≤ n * ε * αt ^ 2 / 320 := by
    rw [hτ]
    have : ε ^ 2 ≤ ε / 10 := by nlinarith
    have : n * (ε * αt / 4) ^ 2 / 2 = n * αt ^ 2 * ε ^ 2 / 32 := by ring
    rw [this]
    have h3 : n * αt ^ 2 * ε ^ 2 ≤ n * αt ^ 2 * (ε / 10) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  have h3 : CF * M ^ 2 * ℓ * τ ≤ 0.0505 * CF * c₁ * M * ℓ := by
    rw [hτ]
    have hκM : κ * M ≤ c₁ * w := by rw [le_div_iff₀ hM] at hκ; linarith
    have : CF * M ^ 2 * ℓ * (ε * αt / 4) ≤ CF * M ^ 2 * ℓ * (ε * (2.02 * κ) / 4) := by
      gcongr
    have e : CF * M ^ 2 * ℓ * (ε * (2.02 * κ) / 4) = 0.505 * CF * M * ℓ * ε * (κ * M) := by ring
    have h4 : 0.505 * CF * M * ℓ * ε * (κ * M) ≤ 0.505 * CF * M * ℓ * ε * (c₁ * w) :=
      mul_le_mul_of_nonneg_left hκM (by positivity)
    have e2 : 0.505 * CF * M * ℓ * ε * (c₁ * w) = 0.0505 * CF * c₁ * M * ℓ := by
      have : 0.505 * CF * M * ℓ * ε * (c₁ * w) = 0.505 * CF * M * ℓ * c₁ * (ε * w) := by ring
      rw [this, hεw]; ring
    linarith
  have h4 : 0.977 * ε * Sg ≤ n * ε * αt ^ 2 * (1 / 4 - 1 / 320) := by
    rw [hSg]
    have : (1.99 * κ) ^ 2 ≤ αt ^ 2 := pow_le_pow_left₀ (by positivity) hαt 2
    have h5 : n * ε * (1.99 * κ) ^ 2 ≤ n * ε * αt ^ 2 :=
      mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith [mul_nonneg hn hε0.le, sq_nonneg κ]
  have h5 : n / 8 * (2 * ε * αt ^ 2) ≤ n / 8 * (α ^ 2 - αt ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

theorem sharpPoly_dvd_prod {n K : ℕ} (hn : 0 < n) {μ : Fin K → ℂ} (hμ : ∀ i, μ i ≠ 0) :
    sharpPoly n μ ∣ (Finset.univ.val.map fun i ↦ X - Polynomial.C (xCoord n (μ i))).prod := by
  rw [sharpPoly, Finset.prod_mul_distrib, ← Finset.prod_eq_multiset_prod]
  have hu : IsUnit (∏ i, Polynomial.C ((n : ℂ) - xCoord n (μ i))⁻¹) := by
    rw [← map_prod]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ ↦
      sharp_coeff_ne_zero hn (hμ i)))
  exact hu.mul_left_dvd.mpr dvd_rfl

/-- The angle arithmetic of Theorem `thm:endpoint-comparison`. -/
theorem endpoint_angles {κ αt α ε w ηs n u : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 128)
    (hαlo : 1.99 * κ ≤ αt) (hαhi : αt ≤ 2.02 * κ) (hw : 1 ≤ w) (hε : ε = 1 / (10 * w))
    (hηs : ηs = αt / (160 * w)) (hαge : αt * (1 + ε) ≤ α)
    (hαle : α ≤ αt * (1 + ε) + 4 * (ε * αt / 4)) (hnκ : n * κ = u) (hn : 0 < n) :
    0.52 * n * ηs ≤ u / 8 ∧ n * ((ηs + α) / 2) * (1 + ((ηs + α) / 2) ^ 2) ≤ 5 / 4 * u ∧
      ηs + α ≤ 1 / 5 ∧ 0 ≤ α ∧ αt < α ∧ α < 1 ∧ 4 / 3 * n * α ≤ 15 * u ∧ 0 ≤ ηs := by
  have hw0 : 0 < w := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 10 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hαt0 : 0 < αt := by linarith
  have hαle' : α ≤ 2.424 * κ := by
    have : αt * (1 + ε) + 4 * (ε * αt / 4) = αt * (1 + 2 * ε) := by ring
    have h2 : αt * (1 + 2 * ε) ≤ αt * 1.2 := mul_le_mul_of_nonneg_left (by linarith) hαt0.le
    linarith
  have hηle : ηs ≤ 0.012625 * κ := by
    rw [hηs, div_le_iff₀ (by positivity)]
    have : αt * 1 ≤ αt * w := mul_le_mul_of_nonneg_left hw hαt0.le
    nlinarith
  have hη0 : 0 ≤ ηs := by rw [hηs]; positivity
  have hα0 : 0 ≤ α := le_trans (by positivity) hαge
  have hαtα : αt < α := by
    have : αt < αt * (1 + ε) := by nlinarith
    linarith
  refine ⟨?_, ?_, by linarith, hα0, hαtα, by linarith, ?_, hη0⟩
  · have : n * ηs ≤ n * (0.012625 * κ) := mul_le_mul_of_nonneg_left hηle hn.le
    nlinarith
  · have hx : (ηs + α) / 2 ≤ 1.2184 * κ := by linarith
    have hx0 : 0 ≤ (ηs + α) / 2 := by linarith
    have hx2 : ((ηs + α) / 2) ^ 2 ≤ 0.0001 := by
      have : (ηs + α) / 2 ≤ 0.0096 := by linarith
      nlinarith
    have h1 : n * ((ηs + α) / 2) ≤ 1.2184 * u := by
      rw [← hnκ]
      have := mul_le_mul_of_nonneg_left hx hn.le
      linarith
    have h2 : 0 ≤ n * ((ηs + α) / 2) := by positivity
    nlinarith
  · rw [← hnκ]
    have := mul_le_mul_of_nonneg_left hαle' hn.le
    nlinarith

theorem deg_le_alpha {n κ αt α₁ Sg m : ℝ} (hn : 0 ≤ n) (hαt : 1.99 * κ ≤ αt) (hα₁ : αt ≤ α₁)
    (hκ0 : 0 ≤ κ) (hSg : Sg = n * κ ^ 2) (hm : m * Real.exp 200 ≤ Sg) (hm0 : 0 ≤ m) :
    23 * m ≤ n * α₁ ^ 2 / 2 := by
  have h1 : (1.99 * κ) ^ 2 ≤ α₁ ^ 2 := pow_le_pow_left₀ (by positivity) (hαt.trans hα₁) 2
  have h2 : n * (1.99 * κ) ^ 2 ≤ n * α₁ ^ 2 := mul_le_mul_of_nonneg_left h1 hn
  have h3 : (23 : ℝ) ≤ Real.exp 200 / 2 := by
    have := Real.add_one_le_exp (200 : ℝ); linarith
  have h4 : 23 * m ≤ m * Real.exp 200 / 2 := by nlinarith
  nlinarith

theorem final_combination {B x r1 r2 r3 r4 a1 a2 a3 a4 : ℝ} (hB : 0 < B) (hx : 1 ≤ x)
    (h : B * x ≤ r1 + r2 + r3 + r4) (h1 : r1 ≤ B * a1) (h2 : r2 ≤ B * a2) (h3 : r3 ≤ B * a3)
    (h4 : r4 ≤ B * a4) (ha1 : a1 ≤ 3 * Real.exp (-4)) (ha2 : a2 ≤ Real.exp (-4))
    (ha3 : a3 ≤ Real.exp (-4)) (ha4 : a4 ≤ Real.exp (-4)) : False := by
  have he : Real.exp (-4) < 1 / 6 := by
    have h := exp_ge_of_d9 (k := 4)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    push_cast at h; nlinarith
  have : B * x ≤ B * (6 * Real.exp (-4)) := by nlinarith
  have := le_of_mul_le_mul_left this hB
  linarith

set_option maxHeartbeats 1600000 in
-- the contradiction assembles many facts and its elaboration exceeds the default budget
/-- The contradiction of Theorem `thm:endpoint-comparison`, from the collected facts. -/
theorem endpoint_contradiction__sol (F : FilterData C W W.etaS) {α : ℝ}
    (hαF : IsFarAngle farConst F W.tauS W.alphaOne α) (A : ShortAnnihilator C) {m : ℕ}
    (hNs : (F.Pret.roots.filter (fun a ↦ rootAngle a < α)).card ≤ m)
    (ht1 : 1 ≤ W.t) (hu128 : ((n - 2 * W.t : ℕ) : ℝ) ≤ n / 128) (hu8 : 8 < n - 2 * W.t)
    (hnb : W.t + A.Ac.natDegree < n / 2) (hκ0 : 0 < W.kappa) (hκ128 : W.kappa ≤ 1 / 128)
    (hw1 : 1 ≤ W.w) (hκhi : W.kappa ≤ cOne * W.w / scaleM Λs n)
    (hM0 : 0 < (scaleM Λs n : ℝ))
    (hαlo : 1.99 * W.kappa ≤ defectAngle n W.t) (hαhi : defectAngle n W.t ≤ 2.02 * W.kappa)
    {H₀ : ℝ} (hXb : ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n))
    (hEc1 : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖F.E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (H₀ - 64 * W.kappa * s))
    (hd1 : ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd2 : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd3 : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    (hqle : W.qt ≤ Real.exp (-2 * W.kappa)) (hqinv : W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa))
    {ω : ℂ} (hEt : F.E W.t = W.e + ω) (hωt : ‖ω‖ ≤ Real.exp (H₀ - 64 * W.bigS))
    {Ch : ℝ} (hCh : 0 ≤ Ch) (hhA : Real.log (coeffL1Norm A.Ac) ≤ Ch * ellOf n)
    {mi : ℤ} (hmi0 : mi ≠ 0) (hA0e : (A.A.coeff 0 : ℂ) * W.e = mi)
    (hm1 : 1 ≤ m) (hmH : (Ch + 3) * ellOf n + H₀ + 8 ≤ m)
    (hκm : (Ch + 2) * ellOf n + 4 ≤ W.kappa * m) (hSgm : m * Real.exp 200 ≤ W.bigS)
    (hKm : F.K ≤ m)
    (hX3 : Ch * ellOf n + m * Real.log (W.bigS / m) + 105 * m + 4 ≤
      0.977 * (1 / (10 * W.w)) * W.bigS - 0.0505 * farConst * cOne * scaleM Λs n * ellOf n)
    (hCF : 0 ≤ farConst) (hc1 : 0 < cOne)
    (hfil : ∀ f : ℂ[X], f.degree < deficitScale Λs n → F.Dsharp ∣ binTransform n f →
      testPairing n f F.X = 0)
    (hrn : 23 * m < deficitScale Λs n) (hrnn : deficitScale Λs n ≤ n) : False := by
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu1 : 1 ≤ n - 2 * W.t := by omega
  set u : ℝ := ((n - 2 * W.t : ℕ) : ℝ) with hu
  have hWuR : (W.u : ℝ) = u := rfl
  have hu0 : (8 : ℝ) < u := by rw [hu]; exact_mod_cast hu8
  have huR' : u = n - 2 * W.t := by rw [hu]; push_cast [Nat.cast_sub h2t.le]; ring
  set ℓ := ellOf n with hℓdef
  have hℓ1 : 1 < ℓ := ellOf_gt_one n
  have heℓ : Real.exp ℓ = n + 3 := by
    rw [hℓdef, ellOf, Real.exp_log (by positivity)]
  set κ := W.kappa with hκdef
  set Sg := W.bigS with hSgdef
  have hκu : κ = u / n := by rw [hκdef, WorkingBlock.kappa, hWuR]
  have hSgκ : Sg = κ * u := by rw [hSgdef, WorkingBlock.bigS, hWuR, hκu]; ring
  have hSgn : Sg = u ^ 2 / n := by rw [hSgκ, hκu]; ring
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hSgpos : 0 < Sg := lt_of_lt_of_le (by positivity) hSgm
  set L := Real.log (Sg / m) with hLdef
  have heL : Real.exp L = Sg / m := Real.exp_log (div_pos hSgpos (by linarith))
  have hSgL : Sg = m * Real.exp L := by rw [heL]; field_simp
  have hL : 200 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (div_pos hSgpos (by linarith)), le_div_iff₀ (by linarith)]
    linarith
  have hmS : (m : ℝ) ≤ Sg := by
    have : (1 : ℝ) ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
    nlinarith
  have hmn : (m : ℝ) * (n + 1) ≤ 2 * u ^ 2 := by
    have h1 : (m : ℝ) * n ≤ u ^ 2 := by rw [hSgn] at hmS; rwa [le_div_iff₀ hn0] at hmS
    have h2 : Sg ≤ u ^ 2 := by rw [hSgn]; exact div_le_self (by positivity) (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    nlinarith
  have hκℓ : 1 / κ ≤ Real.exp ℓ := by
    rw [hκu, one_div_div, heℓ, div_le_iff₀ (by linarith)]; nlinarith
  set HA := coeffL1Norm A.Ac with hHAdef
  have hHA1 : 1 ≤ HA := A.one_le_norm_eval_zero.trans
    (norm_eval_le_coeffL1Norm_of_le _ (by simp))
  have hHA0 : 0 ≤ HA := by linarith
  have hHAe : HA ≤ Real.exp (Ch * ℓ) := by
    rw [← Real.exp_log (by linarith : 0 < HA)]; exact Real.exp_le_exp.mpr hhA
  -- the angles
  set αt := defectAngle n W.t with hαtdef
  set ε := W.epsW with hεdef
  have hε : ε = 1 / (10 * W.w) := rfl
  have hw0 : 0 < W.w := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 10 := by
    rw [hε, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hτs : W.tauS = ε * αt / 4 := rfl
  have hα₁ : W.alphaOne = αt * (1 + ε) := rfl
  have hηs : W.etaS = αt / (160 * W.w) := by
    change ε * αt / 4 / 4 = αt / (160 * W.w); rw [hε]; field_simp; ring
  have hαI := hαF.1
  obtain ⟨hαge, hαle⟩ := hαI
  rw [hα₁] at hαge
  rw [hα₁, hτs] at hαle
  have hnκ : (n : ℝ) * κ = u := by rw [hκu]; field_simp
  have hσ1 : W.sigma ≤ 1 := by rw [WorkingBlock.sigma]; linarith
  obtain ⟨hN1, hN3, hN4, hα0, hαtα, hα1, hα15, hη0⟩ :=
    endpoint_angles hκ0 hκ128 hαlo hαhi hw1 hε hηs hαge hαle hnκ hn0
  -- the zeros of `Q`
  set Z := endpointZeros F α m with hZdef
  obtain ⟨hZ1, hZ20⟩ := endpointZeros_spec F m hu1 hσ1 hN1 hN3 hN4 hα0
  have hZcard : Multiset.card Z ≤ 6 * m := by
    rw [hZdef, card_endpointZeros]; omega
  have hnear : (F.Pret.roots.filter (fun a ↦ rootAngle a < α)).map (xCoord n) ≤ Z := by
    rw [hZdef, endpointZeros, add_assoc, add_comm, add_assoc]; exact Multiset.le_add_right _ _
  have hrep : Multiset.replicate (4 * m) (-((u : ℝ) : ℂ)) ≤ Z := by
    rw [hZdef, endpointZeros, add_assoc]; exact Multiset.le_add_right _ _
  have hmu : (Finset.univ.val.map fun i ↦ xCoord n (F.mu i)) ≤ Z := by
    rw [hZdef, endpointZeros]; exact Multiset.le_add_left _ _
  -- the polynomials
  have htn : (W.t : ℝ) < n - W.t := by
    have : (2 * W.t : ℝ) < n := by exact_mod_cast h2t
    linarith
  have hq0 : 0 < W.qt := div_pos (by exact_mod_cast ht1) (by linarith)
  have hq1 : W.qt < 1 := (div_lt_one (by linarith)).mpr htn
  set f := endpointTest m W.qt u with hf
  set H := binTransform n f with hH
  set G := annApprox A.Ac n u Z (16 * m) with hG
  have hmn' : m ≤ n := by omega
  have hHdeg : H.natDegree ≤ m := by
    rw [hH, natDegree_binTransform hn ((natDegree_endpointTest_le _ _ _).trans hmn')]
    exact natDegree_endpointTest_le _ _ _
  have hGdeg : G.natDegree ≤ Multiset.card Z + 16 * m := natDegree_annApprox_le _ _ _ _ _
  have hGHdeg : (G * H).natDegree ≤ 23 * m := natDegree_mul_le.trans (by omega)
  obtain ⟨fA, hfAn, hfA⟩ := (binTransform_bijOn hn).surjOn
    (show G * H ∈ {g : ℂ[X] | g.natDegree ≤ n} from hGHdeg.trans (by omega))
  change fA.natDegree ≤ n at hfAn
  have hfAdeg : fA.natDegree ≤ 23 * m := by
    rw [← natDegree_binTransform hn hfAn, hfA]; exact hGHdeg
  -- the filter
  have hX0 : testPairing n fA F.X = 0 := by
    refine hfil fA ?_ ?_
    · refine (degree_le_natDegree).trans_lt ?_
      exact_mod_cast hfAdeg.trans_lt hrn
    · rw [hfA]
      have h1 := sharpPoly_dvd_prod hn F.mu_ne_zero
      have h2 := prod_X_sub_C_dvd_annApprox (A := A.Ac) (n := n) (u := (u : ℂ)) (16 * m) hmu
      rw [Multiset.map_map] at h2
      exact (h1.trans h2).trans (dvd_mul_right _ _)
  -- the four steps
  have hnb' : W.t ≤ n / 2 := by omega
  have hD : ((Multiset.card Z + 16 * m + m : ℕ) : ℝ) ≤ (15 * u) ^ 2 / (2 * n) := by
    have h1 : ((Multiset.card Z + 16 * m + m : ℕ) : ℝ) ≤ 23 * m := by
      exact_mod_cast (by omega : Multiset.card Z + 16 * m + m ≤ 23 * m)
    have h2 : (15 * u) ^ 2 / (2 * n) = 112.5 * Sg := by rw [hSgn]; field_simp; ring
    rw [h2]; linarith
  set ς : ℝ := u / 2 * Real.exp (-(L / 4)) with hςdef
  have hς0 : 0 ≤ ς := by positivity
  have hς : ς ≤ u / 8 := by
    have : Real.exp (-(L / 4)) ≤ 1 / 4 := by
      have h := Real.add_one_le_exp (L / 4)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [hςdef]; nlinarith
  have hS1 := endpoint_step1 F A hm1 ht1 hnb hqinv hXb hEc1 hEt hωt
  have hS2 := endpoint_step2 F A hm1 ht1 hnb' hu128 hu1 hmn hZ1 hZ20 hfA hD hς0 hς
  have hdegA : (fA.natDegree : ℝ) ≤ n * W.alphaOne ^ 2 / 2 := by
    have h1 : (fA.natDegree : ℝ) ≤ 23 * m := by exact_mod_cast hfAdeg
    have hSgκ2 : Sg = n * κ ^ 2 := by rw [hSgκ, ← hnκ]; ring
    have hαt0' : 0 ≤ αt := by linarith
    have h2 := deg_le_alpha (α₁ := W.alphaOne) hn0.le hαlo
      (by rw [hα₁]; exact le_mul_of_one_le_right hαt0' (by linarith)) hκ0.le hSgκ2 hSgm
      (by linarith)
    linarith
  have hS3 := endpoint_step3 F hαF A hm1 ht1 hu128 hu1 hmn hZ1 hZ20 hnear hfA hdegA hαtα hα1 hα15
  have hS4 := endpoint_step4 F A hm1 ht1 hnb' hu128 hu1 hmn hZ1 hZ20 hrep hfA hD
  -- the four-term split
  have hsplit := endpoint_split (Nat.div_le_self n 2) A.Ac (testGF n f) (testGF n fA) F.X F.v
    F.E (fun _ ↦ rfl) (by rw [← testPairing_eq_sum_coeff]; exact hX0)
  rw [← testPairing_eq_sum_coeff] at hsplit
  -- the scalar facts for the term bounds
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hκ12 : κ ≤ 1 / 2 := by linarith
  have hqge : Real.exp (-(2.01 * κ)) ≤ W.qt := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ hq0 hqinv
  have h1q : 1 - W.qt ≤ 2.01 * κ := by
    have := Real.add_one_le_exp (-(2.01 * κ)); linarith
  have hκuL : κ * u = m * Real.exp L := by rw [← hSgκ, hSgL]
  have hVf := endVH_le' hm1 hq1.le h1q (by linarith) (by linarith) hκuL
  have hVf0 : 0 ≤ endVH m W.qt u := by
    unfold endVH; have : 0 ≤ 1 - W.qt := by linarith
    positivity
  have hTl := Tl_le (m := m) hq0 hqle hκ0 hκ12 hκℓ
  have hTl0 : 0 ≤ W.qt ^ (((m : ℝ) + 2) / 2) / (1 - W.qt) := by
    have : 0 < 1 - W.qt := by linarith
    positivity
  have hnbℓ : ((n / 2 : ℕ) : ℝ) ≤ Real.exp ℓ := by
    have : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
    rw [heℓ]; linarith
  have hn1ℓ : (n : ℝ) + 1 ≤ Real.exp ℓ := by rw [heℓ]; linarith
  have hT1 := term1_le hm1 hHA0 hHAe hTl0 hTl hVf0 hVf (by positivity) hnbℓ hSgL hL hκm hmH
    hℓ0 hCh
  have hSlow : ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤ Real.exp (H₀ + ℓ) := by
    refine hd1.trans ?_
    rw [Real.exp_add, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hκℓ (Real.exp_pos _).le
  have hShigh : ∑ k ∈ Ioc W.t (n / 2), W.qt⁻¹ ^ (k - W.t) * ‖F.E k‖ ≤ Real.exp (H₀ + ℓ) := by
    refine (shigh_le W hEc1 hqinv hq0).trans ?_
    rw [Real.exp_add, mul_comm (Real.exp H₀)]
    exact mul_le_mul_of_nonneg_right (by rw [heℓ]; linarith) (Real.exp_pos _).le
  have hSr1 : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤ Real.exp (H₀ + ℓ) := by
    refine hd2.trans ?_
    rw [Real.exp_add, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hκℓ (Real.exp_pos _).le
  have hSr2 : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤
      Real.exp (H₀ + ℓ) := by
    refine hd3.trans ?_
    rw [Real.exp_add, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hκℓ (Real.exp_pos _).le
  have hς1 : 2 * ς / u = Real.exp (-(L / 4)) := by rw [hςdef]; field_simp
  have hς2 : ς ^ 2 / (4 * n) = m / 16 * Real.exp (L / 2) := by
    have e1 : Real.exp (-(L / 4)) ^ 2 = Real.exp (-(L / 2)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have e2 : Real.exp L * Real.exp (-(L / 2)) = Real.exp (L / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : u ^ 2 = n * (m * Real.exp L) := by
      rw [← hSgL, hSgn]; field_simp
    rw [hςdef, mul_pow, e1, div_pow, e3, ← e2]
    field_simp; ring
  have hS50 : 50 * (n : ℝ) * (u / n) ^ 2 = 50 * Sg := by rw [hSgn]; field_simp
  have hu4 : u ^ 2 / (4 * n) = Sg / 4 := by rw [hSgn]; field_simp
  have hT2 := term2_le hm1 hZcard hHA0 hHAe hVf0 hVf hSgL hL hmH hℓ0 hn0.le hn1ℓ hς1 hς2 hS50
    (sum_nonneg fun _ _ ↦ by positivity) hSlow (sum_nonneg fun _ _ ↦ by positivity) hShigh
  have hM0b := M0_le hm1 hZcard hHA0 hHAe hVf0 hVf
  have hM00 : 0 ≤ HA * 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) * endVH m W.qt u := by
    positivity
  have hX3' := step3_exponent (n := n) (α := α) (M := scaleM Λs n) (ℓ := ℓ) (CF := farConst)
    (Sg := Sg) hw1 hε hτs hαge hαlo hαhi hκhi (by rw [hSgκ, ← hnκ]; ring) hn0.le hM0 hℓ0 hCF
    hκ0.le hc1.le
  have hT3 := term3_le hM00 hM0b (a := n / 8 * (α ^ 2 - αt ^ 2))
    (b := n * W.tauS ^ 2 / 2 + farConst * (scaleM Λs n : ℝ) ^ 2 * ℓ * W.tauS) (by
      rw [hε] at hX3'; linarith)
  have hT4 := term4_le hm1 hM00 hM0b hSgL hL hmH hℓ0 hn0.le hn1ℓ hu4 hS50
    (sum_nonneg fun _ _ ↦ by positivity) hSr1 (sum_nonneg fun _ _ ↦ by positivity) hSr2
  -- the combination
  set B : ℝ := (n.choose W.t : ℝ) with hB
  have hB0 : 0 < B := by rw [hB]; exact_mod_cast Nat.choose_pos (by omega)
  have hA0 : A.Ac.coeff 0 * W.e = (mi : ℂ) := by
    rw [ShortAnnihilator.Ac, coeff_map, eq_intCast]; exact hA0e
  have hx : 1 ≤ ‖A.Ac.coeff 0 * W.e‖ := by
    rw [hA0, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hmi0
  have hnormB : ‖(-1 : ℂ) ^ W.t * (B : ℂ) * (A.Ac.coeff 0 * W.e)‖ =
      B * ‖A.Ac.coeff 0 * W.e‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hB0]
  have htri : B * ‖A.Ac.coeff 0 * W.e‖ ≤
      ‖∑ k ∈ range (n / 2 + 1), (A.Ac * testGF n f).coeff k * F.E k -
          (-1) ^ W.t * (B : ℂ) * (A.Ac.coeff 0 * W.e)‖ +
        ‖∑ k ∈ range (n / 2 + 1), (A.Ac * testGF n f - testGF n fA).coeff k * F.E k‖ +
        ‖testPairing n fA F.v‖ +
        ‖∑ k ∈ Ico (n / 2 + 1) (n + 1), (testGF n fA).coeff k * F.E k‖ := by
    rw [← hnormB]
    set a := ∑ k ∈ range (n / 2 + 1), (A.Ac * testGF n f).coeff k * F.E k with ha
    set b := (-1 : ℂ) ^ W.t * (B : ℂ) * (A.Ac.coeff 0 * W.e) with hb
    have h1 : ‖b‖ ≤ ‖a - b‖ + ‖a‖ := by
      calc ‖b‖ = ‖a - (a - b)‖ := by congr 1; ring
        _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
        _ = ‖a - b‖ + ‖a‖ := add_comm _ _
    have h2 : ‖a‖ ≤ ‖∑ k ∈ range (n / 2 + 1), (A.Ac * testGF n f - testGF n fA).coeff k * F.E k‖ +
        ‖testPairing n fA F.v‖ +
        ‖∑ k ∈ Ico (n / 2 + 1) (n + 1), (testGF n fA).coeff k * F.E k‖ := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  exact final_combination hB0 hx htri hS1 (hS2.trans (le_of_eq (by ring)))
    (hS3.trans (le_of_eq (by ring))) (hS4.trans (le_of_eq (by ring))) hT1 hT2 hT3 hT4

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpoint_contradiction__sol := @SymBoolFunc.endpoint_contradiction__sol
