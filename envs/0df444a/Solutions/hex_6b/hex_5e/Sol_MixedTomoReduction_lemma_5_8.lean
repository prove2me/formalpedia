-- Prove2me | solution 1 for MixedTomoReduction.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:14:57.130983+00:00
-- url     : https://prove2.me/submissions/e054da44-a988-469f-b38c-d808be50545d

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators
import Theorems.hex_a0.hex_3b.Thm_MixedTomoReduction_proposition_2_6
import Theorems.hex_e4.hex_11.Thm_MixedTomoReduction_proposition_5_3

open Matrix MeasureTheory MixedCloning.Optimal MixedTomoReduction
open scoped Matrix ComplexConjugate ComplexOrder

namespace MomentFormula

variable {a : Type} [Fintype a] [DecidableEq a]

lemma tP_mul (m : ℕ) (A B : Op a) :
    tensorPower m A * tensorPower m B = tensorPower m (A * B) := by
  ext i j
  simp only [mul_apply, tensorPower]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tP_conjTranspose (m : ℕ) (A : Op a) :
    (tensorPower m A)ᴴ = tensorPower m Aᴴ := by
  ext i j
  simp only [conjTranspose_apply, tensorPower, star_prod]

lemma tP_one (m : ℕ) : tensorPower m (1 : Op a) = 1 := by
  ext i j
  simp only [tensorPower, one_apply]
  rw [Finset.prod_boole]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hall
    exact h (funext fun t => hall t (Finset.mem_univ t))

lemma tP_diagonal (m : ℕ) (v : a → ℂ) :
    tensorPower m (diagonal v) = diagonal (fun i : Word a m => ∏ t, v (i t)) := by
  ext i j
  simp only [tensorPower, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hne
      push Not at hne
      exact h (funext hne)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma pure_conj (V : Op a) (u : a → ℂ) :
    V * pure u * Vᴴ = pure (V *ᵥ u) := by
  ext i j
  simp only [mul_apply, MixedCloning.Optimal.pure, conjTranspose_apply, mulVec, dotProduct, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [RCLike.star_def]
  ring

lemma tP_pure_apply (m : ℕ) (u : a → ℂ) (i j : Word a m) :
    tensorPower m (pure u) i j = (∏ t, u (i t)) * conj (∏ t, u (j t)) := by
  simp only [tensorPower, MixedCloning.Optimal.pure, map_prod]
  rw [Finset.prod_mul_distrib]

/-- Every unit vector is the first column of a unitary. -/
lemma exists_unitary_mulVec (d : ℕ) (i₀ : Fin d) (u : Fin d → ℂ)
    (hu : ∑ k, Complex.normSq (u k) = 1) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ, (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i₀ 1 = u := by
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 u
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i, ‖x i‖ ^ 2 = 1 := by
      rw [← hu]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_norm_sq]
    rw [this, Real.sqrt_one]
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun _ => x
  have hv : Orthonormal ℂ (({i₀} : Set (Fin d)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [if_pos rfl]
    show inner ℂ x x = 1
    rw [inner_self_eq_norm_sq_to_K, hx]
    simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨(EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  ext i
  rw [mulVec_single]
  simp only [MulOpposite.op_one, one_smul, col_apply]
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hb i₀ rfl]

/-- A symmetric coefficient family whose polynomial vanishes identically is zero. -/
lemma polarization (d m : ℕ) (w : Word (Fin d) m → ℂ)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) (j : Word (Fin d) m), w (j ∘ σ) = w j)
    (hv : ∀ v : Fin d → ℂ, ∑ j, w j * ∏ t, v (j t) = 0) : w = 0 := by
  classical
  set p : MvPolynomial (Fin d) ℂ := ∑ j, MvPolynomial.C (w j) * ∏ t, MvPolynomial.X (j t) with hpdef
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [hpdef, map_zero, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    exact hv x
  have hX : ∀ j : Word (Fin d) m, (∏ t, MvPolynomial.X (j t) : MvPolynomial (Fin d) ℂ) =
      MvPolynomial.monomial (∑ t, Finsupp.single (j t) 1) 1 := by
    intro j
    rw [MvPolynomial.monomial_sum_one]
    rfl
  funext j₀
  set α : Fin d →₀ ℕ := ∑ t, Finsupp.single (j₀ t) 1 with hα
  have hcoeff : MvPolynomial.coeff α p =
      ∑ j, w j * (if (∑ t, Finsupp.single (j t) 1) = α then 1 else 0) := by
    rw [hpdef, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul, hX j, MvPolynomial.coeff_monomial]
  rw [hp, MvPolynomial.coeff_zero] at hcoeff
  have hsame : ∀ j : Word (Fin d) m, (∑ t, Finsupp.single (j t) 1) = α → w j = w j₀ := by
    intro j hj
    have hcard : ∀ k, Fintype.card {t // j t = k} = Fintype.card {t // j₀ t = k} := by
      intro k
      have h1 := congrArg (fun f : Fin d →₀ ℕ => f k) hj
      simp only [hα, Finsupp.finset_sum_apply, Finsupp.single_apply] at h1
      rw [Fintype.card_subtype, Fintype.card_subtype]
      rw [Finset.card_filter, Finset.card_filter]
      exact h1
    let σ : Fin m ≃ Fin m := Equiv.ofFiberEquiv (fun k => Fintype.equivOfCardEq (hcard k))
    have hσ : ∀ t, j₀ (σ t) = j t := fun t => Equiv.ofFiberEquiv_map _ t
    have hj' : j = j₀ ∘ σ := funext fun t => (hσ t).symm
    rw [hj']
    exact hsym σ j₀
  have hsum : (∑ j, w j * (if (∑ t, Finsupp.single (j t) 1) = α then (1 : ℂ) else 0)) =
      w j₀ * ((Finset.univ.filter
        (fun j : Word (Fin d) m => (∑ t, Finsupp.single (j t) 1) = α)).card : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [hsame j h]; simp
    · simp
  rw [hsum] at hcoeff
  have hpos : 0 < (Finset.univ.filter
      (fun j : Word (Fin d) m => (∑ t, Finsupp.single (j t) 1) = α)).card := by
    apply Finset.card_pos.mpr
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hne : ((Finset.univ.filter
      (fun j : Word (Fin d) m => (∑ t, Finsupp.single (j t) 1) = α)).card : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have := mul_eq_zero.mp hcoeff.symm
  rcases this with h | h
  · simpa using h
  · exact absurd h hne

/-- Vanishing on the orbit of a basis vector suffices. -/
lemma polarization_unit (d m : ℕ) (i₀ : Fin d) (w : Word (Fin d) m → ℂ)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) (j : Word (Fin d) m), w (j ∘ σ) = w j)
    (hU : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ∑ j, w j * ∏ t, ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single i₀ 1) (j t) = 0) : w = 0 := by
  apply polarization d m w hsym
  intro v
  by_cases hv0 : ∑ k, Complex.normSq (v k) = 0
  · have hvz : ∀ k, v k = 0 := by
      intro k
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (v k))).mp hv0
        k (Finset.mem_univ k)
      exact Complex.normSq_eq_zero.mp h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := hU 1
      simpa using this
    · have : ∀ j : Word (Fin d) m, ∏ t, v (j t) = 0 := by
        intro j
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (hvz _)
      simp [this]
  · have hpos : 0 < ∑ k, Complex.normSq (v k) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (v k))) (Ne.symm hv0)
    set r : ℝ := Real.sqrt (∑ k, Complex.normSq (v k)) with hr
    have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = ∑ k, Complex.normSq (v k) := Real.sq_sqrt hpos.le
    set u : Fin d → ℂ := fun k => ((r : ℂ))⁻¹ * v k with hu
    have hunorm : ∑ k, Complex.normSq (u k) = 1 := by
      simp only [hu, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal]
      rw [← Finset.mul_sum, ← hr2]
      field_simp
    obtain ⟨U, hUu⟩ := exists_unitary_mulVec d i₀ u hunorm
    have h0 := hU U
    rw [hUu] at h0
    have hvu : ∀ k, v k = (r : ℂ) * u k := by
      intro k
      simp only [hu]
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
      field_simp
    calc ∑ j, w j * ∏ t, v (j t) = ∑ j, w j * ((r : ℂ) ^ m * ∏ t, u (j t)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          simp only [hvu]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (r : ℂ) ^ m * ∑ j, w j * ∏ t, u (j t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [h0, mul_zero]

/-! ### The moment operator -/

lemma contP (d n : ℕ) (p q : Word (Fin d) n) :
    Continuous (fun u : Fin d → ℂ => tensorPower n (MixedCloning.Optimal.pure u) p q) := by
  unfold tensorPower MixedCloning.Optimal.pure
  fun_prop

instance haarU_leftInv (d : ℕ) : (haarU (Fin d)).IsMulLeftInvariant := by
  unfold haarU; infer_instance

/-- `T(U) = (|U e₀⟩⟨U e₀|)^{⊗m}`. -/
noncomputable def T (d m : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Op (Word (Fin d) m) :=
  tensorPower m (MixedCloning.Optimal.pure
    ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Fin d) h) 1))

lemma T_integrable (d m : ℕ) (h : Nonempty (Fin d)) (i j : Word (Fin d) m) :
    Integrable (fun U => T d m h U i j) (haarU (Fin d)) := by
  unfold T
  exact ((contP d m i j).comp (continuous_orbit _ _)).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

lemma mom_apply (d m : ℕ) (h : Nonempty (Fin d)) (i j : Word (Fin d) m) :
    opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) i j =
      ∫ U, T d m h U i j ∂(haarU (Fin d)) := by
  unfold opIntegral uniformPure
  rw [dif_pos h]
  rw [integral_map (continuous_orbit _ _).aemeasurable (contP d m i j).aestronglyMeasurable]
  rfl

lemma mom_sandwich (d m : ℕ) (h : Nonempty (Fin d)) (A B : Op (Word (Fin d) m)) :
    A * opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) * B =
      fun i j => ∫ U, (A * T d m h U * B) i j ∂(haarU (Fin d)) := by
  ext i j
  simp only [mul_apply, mom_apply d m h]
  rw [integral_finsetSum _ (fun l _ => (integrable_finsetSum _
    (fun k _ => (T_integrable d m h k l).const_mul _)).mul_const _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_finsetSum _ (fun k _ => (T_integrable d m h k l).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]

lemma T_conj (d m : ℕ) (h : Nonempty (Fin d)) (V U : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPower m (V : Op (Fin d)) * T d m h U * (tensorPower m (V : Op (Fin d)))ᴴ =
      T d m h (V * U) := by
  unfold T
  rw [tP_conjTranspose, tP_mul, tP_mul, pure_conj]
  congr 2
  rw [Matrix.mulVec_mulVec]
  rfl

/-- Unitary invariance of the moment operator. -/
lemma mom_invariant (d m : ℕ) (h : Nonempty (Fin d)) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPower m (V : Op (Fin d)) *
      opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) *
        (tensorPower m (V : Op (Fin d)))ᴴ =
      opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) := by
  rw [mom_sandwich d m h]
  ext i j
  simp only [T_conj]
  rw [mom_apply d m h]
  exact integral_mul_left_eq_self (fun U => T d m h U i j) V

/-- The weight argument: the moment operator maps `e₀^{⊗m}` to a multiple of itself. -/
lemma mom_weight (d m : ℕ) (h : Nonempty (Fin d)) (i : Word (Fin d) m)
    (hi : i ≠ fun _ => @Classical.arbitrary (Fin d) h) :
    opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) i
      (fun _ => @Classical.arbitrary (Fin d) h) = 0 := by
  set i₀ := @Classical.arbitrary (Fin d) h with hi₀
  set X := opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
    with hX
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (by omega)
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)
  have hζc : ζ * star ζ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]
    simp
  set v : Fin d → ℂ := fun k => if k = i₀ then 1 else ζ with hv
  have hvv : v * star v = 1 := by
    funext k
    simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, hv]
    split_ifs
    · simp
    · exact hζc
  have hDmem : diagonal v ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    rw [show (fun i => v i * star v i) = v * star v from rfl, hvv]
    exact diagonal_one
  have hinv := mom_invariant d m h ⟨diagonal v, hDmem⟩
  have hentry := congrFun (congrFun hinv i) (fun _ => i₀)
  simp only [tP_diagonal, diagonal_conjTranspose, diagonal_mul, mul_diagonal] at hentry
  -- hentry : (∏ t, v (i t)) * X i c₀ * star (∏ t, v i₀) = X i c₀
  have hc0 : (∏ _t : Fin m, v i₀) = 1 := by simp [hv]
  rw [Pi.star_apply, hc0, star_one, mul_one] at hentry
  have hprod : (∏ t, v (i t)) =
      ζ ^ (Finset.univ.filter (fun t => ¬ i t = i₀)).card := by
    simp only [hv]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rw [hprod] at hentry
  set c := (Finset.univ.filter (fun t => ¬ i t = i₀)).card with hc
  have hcpos : c ≠ 0 := by
    rw [hc]
    intro h0
    apply hi
    funext t
    by_contra hne
    have : t ∈ Finset.univ.filter (fun t => ¬ i t = i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [Finset.card_eq_zero] at h0
    rw [h0] at this
    exact absurd this (Finset.notMem_empty t)
  have hclt : c < m + 1 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun t => ¬ i t = i₀)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hζc1 : ζ ^ c ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hcpos hclt
  have : (ζ ^ c - 1) * X i (fun _ => i₀) = 0 := by rw [sub_mul, hentry]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hζc1
  · exact h1

lemma T_one_apply (d m : ℕ) (h : Nonempty (Fin d)) (k j : Word (Fin d) m) :
    T d m h 1 k j = if k = (fun _ => @Classical.arbitrary (Fin d) h) ∧
      j = (fun _ => @Classical.arbitrary (Fin d) h) then 1 else 0 := by
  unfold T
  rw [tP_pure_apply]
  rw [show ((1 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = 1 from rfl,
    one_mulVec]
  have hp : ∀ l : Word (Fin d) m, (∏ t, (Pi.single (@Classical.arbitrary (Fin d) h) (1 : ℂ) :
      Fin d → ℂ) (l t)) = if l = (fun _ => @Classical.arbitrary (Fin d) h) then 1 else 0 := by
    intro l
    simp only [Pi.single_apply]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro hl; funext t; exact hl t (Finset.mem_univ t)
    · intro hl t _; rw [hl]
  rw [hp k, hp j]
  split_ifs <;> simp_all

/-- `X · T(U) = c · T(U)` with `c = X_{c₀ c₀}`. -/
lemma mom_mul_T (d m : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) *
        T d m h U =
      (opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
        (fun _ => @Classical.arbitrary (Fin d) h) (fun _ => @Classical.arbitrary (Fin d) h)) •
        T d m h U := by
  set X := opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
    with hX
  set c₀ : Word (Fin d) m := fun _ => @Classical.arbitrary (Fin d) h with hc₀
  have hU1 : tensorPower m (U : Op (Fin d)) * T d m h 1 * (tensorPower m (U : Op (Fin d)))ᴴ =
      T d m h U := by rw [T_conj, mul_one]
  have hUU : (tensorPower m (U : Op (Fin d)))ᴴ * tensorPower m (U : Op (Fin d)) = 1 := by
    rw [tP_conjTranspose, tP_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.UnitaryGroup.star_mul_self, tP_one]
  have hcomm : X * tensorPower m (U : Op (Fin d)) = tensorPower m (U : Op (Fin d)) * X := by
    have hinv := mom_invariant d m h U
    calc X * tensorPower m (U : Op (Fin d))
        = (tensorPower m (U : Op (Fin d)) * X * (tensorPower m (U : Op (Fin d)))ᴴ) *
            tensorPower m (U : Op (Fin d)) := by rw [hinv]
      _ = tensorPower m (U : Op (Fin d)) * X *
            ((tensorPower m (U : Op (Fin d)))ᴴ * tensorPower m (U : Op (Fin d))) := by
          simp only [Matrix.mul_assoc]
      _ = tensorPower m (U : Op (Fin d)) * X := by rw [hUU, Matrix.mul_one]
  have hXE : X * T d m h 1 = (X c₀ c₀) • T d m h 1 := by
    ext i j
    rw [mul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c₀]
    · rw [T_one_apply, T_one_apply]
      by_cases hi : i = c₀
      · subst hi; simp
      · have hw : X i c₀ = 0 := mom_weight d m h i hi
        rw [hw, zero_mul, if_neg (fun hh => hi hh.1), mul_zero]
    · intro k _ hk
      rw [T_one_apply, if_neg (fun hh => hk hh.1), mul_zero]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [← hU1]
  calc X * (tensorPower m (U : Op (Fin d)) * T d m h 1 * (tensorPower m (U : Op (Fin d)))ᴴ)
      = (X * tensorPower m (U : Op (Fin d))) * T d m h 1 * (tensorPower m (U : Op (Fin d)))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = tensorPower m (U : Op (Fin d)) * (X * T d m h 1) * (tensorPower m (U : Op (Fin d)))ᴴ := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (X c₀ c₀) • (tensorPower m (U : Op (Fin d)) * T d m h 1 *
          (tensorPower m (U : Op (Fin d)))ᴴ) := by
        rw [hXE, Matrix.mul_smul, Matrix.smul_mul]

lemma permMatrix_mul' (m : ℕ) (p q : Equiv.Perm (Fin m)) :
    permMatrix (a := a) m p * permMatrix m q = permMatrix m (p * q) := by
  ext i j
  simp only [mul_apply, permMatrix]
  rw [Finset.sum_eq_single (j ∘ q.symm)]
  · rw [if_pos rfl, mul_one]
    rfl
  · intro x _ hx
    rw [if_neg hx, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_perm_apply (m : ℕ) (M : Op (Word a m)) (σ : Equiv.Perm (Fin m)) (i j : Word a m) :
    ((M * permMatrix (a := a) m σ : Op (Word a m))) i j = M i (j ∘ σ.symm) := by
  simp only [mul_apply, permMatrix]
  rw [Finset.sum_eq_single (j ∘ σ.symm)]
  · rw [if_pos rfl, mul_one]
  · intro x _ hx
    rw [if_neg hx, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma T_reindex_right (d m : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (τ : Equiv.Perm (Fin m)) (i j : Word (Fin d) m) :
    T d m h U i (j ∘ τ) = T d m h U i j := by
  unfold T
  rw [tP_pure_apply, tP_pure_apply]
  congr 2
  exact Equiv.prod_comp τ (fun t => ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
    Pi.single (@Classical.arbitrary (Fin d) h) 1) (j t))

lemma T_reindex_left (d m : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (τ : Equiv.Perm (Fin m)) (i j : Word (Fin d) m) :
    T d m h U (i ∘ τ) j = T d m h U i j := by
  unfold T
  rw [tP_pure_apply, tP_pure_apply]
  congr 1
  exact Equiv.prod_comp τ (fun t => ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
    Pi.single (@Classical.arbitrary (Fin d) h) 1) (i t))

lemma T_mul_perm (d m : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (σ : Equiv.Perm (Fin m)) : T d m h U * permMatrix m σ = T d m h U := by
  ext i j
  rw [mul_perm_apply, T_reindex_right]

lemma perm_mul_T (d m : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (σ : Equiv.Perm (Fin m)) : permMatrix m σ * T d m h U = T d m h U := by
  ext i j
  simp only [mul_apply, permMatrix]
  rw [Finset.sum_eq_single (i ∘ σ)]
  · rw [if_pos (by funext t; simp), one_mul, T_reindex_left]
  · intro k _ hk
    rw [if_neg, zero_mul]
    intro hik
    apply hk
    rw [hik]
    funext t
    simp
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma symProj_mul_T (d m : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    symProjector (Fin d) m * T d m h U = T d m h U := by
  unfold symProjector
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp only [perm_mul_T]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m), one_smul]

lemma symProj_mul_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    symProjector a m * permMatrix m σ = symProjector a m := by
  unfold symProjector
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp only [permMatrix_mul']
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun q => permMatrix (a := a) m q)

lemma mom_mul_perm (d m : ℕ) (h : Nonempty (Fin d)) (σ : Equiv.Perm (Fin m)) :
    opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) *
        permMatrix m σ =
      opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) := by
  have h1 := mom_sandwich d m h 1 (permMatrix m σ)
  rw [Matrix.one_mul] at h1
  rw [h1]
  ext i j
  simp only [Matrix.one_mul, T_mul_perm]
  rw [mom_apply d m h]

lemma orbit_apply (d : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
    ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Fin d) h) 1) k =
      (U : Matrix (Fin d) (Fin d) ℂ) k (@Classical.arbitrary (Fin d) h) := by
  rw [mulVec_single]
  simp

lemma orbit_ne_zero (d : ℕ) (h : Nonempty (Fin d)) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ k, ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Fin d) h) 1) k ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U)
    (@Classical.arbitrary (Fin d) h)) (@Classical.arbitrary (Fin d) h)
  rw [mul_apply, one_apply_eq] at h1
  have : ∑ k, (star (U : Matrix (Fin d) (Fin d) ℂ)) (@Classical.arbitrary (Fin d) h) k *
      (U : Matrix (Fin d) (Fin d) ℂ) k (@Classical.arbitrary (Fin d) h) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have := hall k
    rw [orbit_apply] at this
    rw [this, mul_zero]
  rw [this] at h1
  exact zero_ne_one h1

/-- The moment operator is a multiple of the symmetric projector. -/
lemma mom_eq_smul (d m : ℕ) (h : Nonempty (Fin d)) :
    opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) =
      (opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
        (fun _ => @Classical.arbitrary (Fin d) h) (fun _ => @Classical.arbitrary (Fin d) h)) •
        symProjector (Fin d) m := by
  set X := opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
    with hX
  set c := X (fun _ => @Classical.arbitrary (Fin d) h) (fun _ => @Classical.arbitrary (Fin d) h)
    with hc
  set Y := X - c • symProjector (Fin d) m with hY
  have hYperm : ∀ σ : Equiv.Perm (Fin m), Y * permMatrix m σ = Y := by
    intro σ
    rw [hY, Matrix.sub_mul, Matrix.smul_mul, mom_mul_perm d m h σ, symProj_mul_perm]
  have hYT : ∀ U, Y * T d m h U = 0 := by
    intro U
    rw [hY, Matrix.sub_mul, Matrix.smul_mul, mom_mul_T d m h U, symProj_mul_T, sub_self]
  have hY0 : Y = 0 := by
    ext i j
    have hw := polarization_unit d m (@Classical.arbitrary (Fin d) h) (fun j => Y i j)
      (fun σ j => by
        have := congrFun (congrFun (hYperm σ.symm) i) j
        rw [mul_perm_apply, Equiv.symm_symm] at this
        exact this)
      (fun U => by
        obtain ⟨k, hk⟩ := orbit_ne_zero d h U
        have h1 := congrFun (congrFun (hYT U) i) (fun _ => k)
        rw [mul_apply] at h1
        simp only [Matrix.zero_apply] at h1
        unfold T at h1
        simp only [tP_pure_apply] at h1
        have h2 : (∑ j, Y i j * ∏ t, ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
            Pi.single (@Classical.arbitrary (Fin d) h) 1) (j t)) *
            conj (∏ _t : Fin m, ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
            Pi.single (@Classical.arbitrary (Fin d) h) 1) k) = 0 := by
          rw [Finset.sum_mul]
          rw [← h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exfalso
          have h4 : (∏ _t : Fin m, ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
              Pi.single (@Classical.arbitrary (Fin d) h) 1) k) = 0 := by simpa using h3
          rw [Finset.prod_const] at h4
          exact hk (pow_eq_zero_iff'.mp h4).1)
    exact congrFun hw j
  have : X = Y + c • symProjector (Fin d) m := by rw [hY]; abel
  rw [this, hY0, zero_add]

end MomentFormula

namespace WTB
attribute [local instance] Classical.propDecidable Classical.decEq
variable {a : Type} [Fintype a]

lemma wtb_permMatrix_mul (m : ℕ) (p q : Equiv.Perm (Fin m)) :
    permMatrix (a := a) m p * permMatrix m q = permMatrix m (p * q) := by
  ext i j
  simp only [mul_apply, permMatrix]
  rw [Finset.sum_eq_single (j ∘ q.symm)]
  · rw [if_pos rfl, mul_one]
    rfl
  · intro x _ hx
    rw [if_neg hx, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `P_p Π = Π`. -/
lemma wtb_perm_mul_symProjector (m : ℕ) (p : Equiv.Perm (Fin m)) :
    permMatrix (a := a) m p * symProjector a m = symProjector a m := by
  unfold symProjector
  rw [Matrix.mul_smul, Matrix.mul_sum]
  simp only [wtb_permMatrix_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q => permMatrix (a := a) m q)

/-- `Π_m² = Π_m`. -/
lemma wtb_symProjector_mul_self (m : ℕ) :
    symProjector a m * symProjector a m = symProjector a m := by
  calc symProjector a m * symProjector a m
      = (((Nat.factorial m : ℂ)⁻¹) • ∑ p : Equiv.Perm (Fin m), permMatrix (a := a) m p) *
          symProjector a m := rfl
    _ = ((Nat.factorial m : ℂ)⁻¹) • ∑ p : Equiv.Perm (Fin m),
          (permMatrix (a := a) m p * symProjector a m) := by
        rw [Matrix.smul_mul, Finset.sum_mul]
    _ = ((Nat.factorial m : ℂ)⁻¹) • ∑ _p : Equiv.Perm (Fin m), symProjector a m := by
        simp only [wtb_perm_mul_symProjector]
    _ = symProjector a m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m), one_smul]

/-- `tr(M P_σ) = Σ_i M_{i, i∘σ⁻¹}`. -/
lemma wtb_trace_mul_perm (m : ℕ) (M : Op (Word a m)) (σ : Equiv.Perm (Fin m)) :
    (M * permMatrix m σ).trace = ∑ i : Word a m, M i (i ∘ σ.symm) := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, permMatrix]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (i ∘ σ.symm)]
  · rw [if_pos rfl, mul_one]
  · intro x _ hx
    rw [if_neg hx, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The unnormalised permutation sum `Σ_σ Σ_i M_{i, i∘σ}`. -/
def wtbS (m : ℕ) (M : Op (Word a m)) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m), ∑ i : Word a m, M i (i ∘ σ)

lemma wtb_trace_mul_symProjector (m : ℕ) (M : Op (Word a m)) :
    (M * symProjector a m).trace = ((Nat.factorial m : ℂ))⁻¹ * wtbS m M := by
  unfold symProjector
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  simp only [wtb_trace_mul_perm]
  unfold wtbS
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun σ => ∑ i : Word a m, M i (i ∘ σ))

omit [Fintype a] in
lemma wtb_app1_snoc (m : ℕ) (Y : Op (Word a m)) (w : Word a m) (z : a) (j : Word a (m+1)) :
    appendIdentity m 1 Y (Fin.snoc w z) j =
      Y w (Fin.init j) * if z = j (Fin.last m) then 1 else 0 := by
  have h1 : (fun t : Fin m => (Fin.snoc w z : Word a (m+1)) (Fin.castAdd 1 t)) = w := by
    funext t
    exact Fin.snoc_castSucc (α := fun _ => a) (p := w) (x := z) (i := t)
  have h3 : ((fun t : Fin 1 => (Fin.snoc w z : Word a (m+1)) (Fin.natAdd m t)) =
      fun t => j (Fin.natAdd m t)) ↔ z = j (Fin.last m) := by
    have hl : Fin.natAdd m (0 : Fin 1) = Fin.last m := rfl
    constructor
    · intro h
      have := congrFun h 0
      simp only [hl, Fin.snoc_last] at this
      exact this
    · intro h
      funext t
      obtain rfl : t = 0 := Subsingleton.elim _ _
      simp only [hl, Fin.snoc_last]
      exact h
  simp only [appendIdentity]
  rw [h1]
  congr 1
  by_cases h : z = j (Fin.last m)
  · rw [if_pos h, if_pos (h3.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (h3.mp h'))]

lemma wtb_sum_snoc (m : ℕ) (F : Word a (m+1) → ℂ) :
    ∑ i : Word a (m+1), F i = ∑ z : a, ∑ w : Word a m, F (Fin.snoc w z) := by
  calc ∑ i : Word a (m+1), F i = ∑ p : a × Word a m, F (Fin.snoc p.2 p.1) :=
        (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (m+1) => a) F).symm
    _ = ∑ z : a, ∑ w : Word a m, F (Fin.snoc w z) := Fintype.sum_prod_type _

/-- Permutations of `Fin (m+1)` split by the image of the last point (`swap none x * e`). -/
def wtbE (m : ℕ) : Equiv.Perm (Fin (m+1)) ≃ Option (Fin m) × Equiv.Perm (Fin m) :=
  (Equiv.permCongr finSuccEquivLast).trans Equiv.Perm.decomposeOption

lemma wtbE_last (m : ℕ) (x : Option (Fin m)) (e : Equiv.Perm (Fin m)) :
    (wtbE m).symm (x, e) (Fin.last m) = finSuccEquivLast.symm x := by
  simp [wtbE]

lemma wtbE_none_castSucc (m : ℕ) (e : Equiv.Perm (Fin m)) (u : Fin m) :
    (wtbE m).symm (none, e) (Fin.castSucc u) = Fin.castSucc (e u) := by
  simp [wtbE]

lemma wtbE_some_castSucc (m : ℕ) (s : Fin m) (e : Equiv.Perm (Fin m)) (u : Fin m) :
    (wtbE m).symm (some s, e) (Fin.castSucc u) =
      if e u = s then Fin.last m else Fin.castSucc (e u) := by
  by_cases h : e u = s
  · simp [wtbE, h]
  · rw [if_neg h]
    have h' : (some (e u) : Option (Fin m)) ≠ some s := fun h'' => h (Option.some_injective _ h'')
    simp [wtbE, Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none (e u)) h']

lemma wtb_S_none (m : ℕ) (Y : Op (Word a m)) (e : Equiv.Perm (Fin m)) :
    ∑ i : Word a (m+1), appendIdentity m 1 Y i (i ∘ (wtbE m).symm (none, e)) =
      (Fintype.card a : ℂ) * ∑ w : Word a m, Y w (w ∘ e) := by
  rw [wtb_sum_snoc]
  have key : ∀ (z : a) (w : Word a m), appendIdentity m 1 Y (Fin.snoc w z)
      ((Fin.snoc w z : Word a (m+1)) ∘ (wtbE m).symm (none, e)) = Y w (w ∘ e) := by
    intro z w
    rw [wtb_app1_snoc]
    have h1 : Fin.init ((Fin.snoc w z : Word a (m+1)) ∘ (wtbE m).symm (none, e)) = w ∘ e := by
      funext u
      simp only [Fin.init, Function.comp_apply, wtbE_none_castSucc, Fin.snoc_castSucc]
    have h2 : ((Fin.snoc w z : Word a (m+1)) ∘ (wtbE m).symm (none, e)) (Fin.last m) = z := by
      simp only [Function.comp_apply, wtbE_last, finSuccEquivLast_symm_none, Fin.snoc_last]
    rw [h1, h2, if_pos rfl, mul_one]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma wtb_S_some (m : ℕ) (Y : Op (Word a m)) (s : Fin m) (e : Equiv.Perm (Fin m)) :
    ∑ i : Word a (m+1), appendIdentity m 1 Y i (i ∘ (wtbE m).symm (some s, e)) =
      ∑ w : Word a m, Y w (w ∘ e) := by
  rw [wtb_sum_snoc, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [wtb_app1_snoc]
  have h2 : ∀ z : a, ((Fin.snoc w z : Word a (m+1)) ∘ (wtbE m).symm (some s, e)) (Fin.last m) =
      w s := by
    intro z
    simp only [Function.comp_apply, wtbE_last, finSuccEquivLast_symm_some, Fin.snoc_castSucc]
  simp only [h2]
  rw [Finset.sum_eq_single (w s)]
  · rw [if_pos rfl, mul_one]
    congr 1
    funext u
    simp only [Fin.init, Function.comp_apply, wtbE_some_castSucc]
    by_cases h : e u = s
    · rw [if_pos h, Fin.snoc_last, h]
    · rw [if_neg h, Fin.snoc_castSucc]
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma wtb_S_succ (m : ℕ) (Y : Op (Word a m)) :
    wtbS (m+1) (appendIdentity m 1 Y) = ((Fintype.card a : ℂ) + m) * wtbS m Y := by
  unfold wtbS
  rw [← (wtbE m).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [wtb_S_none, wtb_S_some]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

lemma wtb_step (m : ℕ) (Y : Op (Word a m)) :
    ((m : ℂ) + 1) * (appendIdentity m 1 Y * symProjector a (m+1)).trace =
      ((m : ℂ) + Fintype.card a) * (Y * symProjector a m).trace := by
  rw [wtb_trace_mul_symProjector, wtb_trace_mul_symProjector, wtb_S_succ, Nat.factorial_succ]
  push_cast
  have h1 : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h2 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  ring

lemma wtb_dim (D m : ℕ) :
    (m + 1) * symDimension D (m+1) = (m + D) * symDimension D m := by
  unfold symDimension
  rcases D with _ | d
  · rcases m with _ | m
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), mul_zero,
        mul_zero]
  · have h1 : m + 1 + (d + 1) - 1 = m + d + 1 := by omega
    have h2 : m + (d + 1) - 1 = m + d := by omega
    have h3 : m + (d + 1) = m + d + 1 := by omega
    rw [h1, h2, h3, Nat.add_one_mul_choose_eq]
    ring


omit [Fintype a] in
lemma wtb_app_one (m : ℕ) : appendIdentity m 1 (1 : Op (Word a m)) = 1 := by
  ext i j
  simp only [appendIdentity, one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    by_cases h1 : (fun t : Fin m => i (Fin.castAdd 1 t)) = (fun t => j (Fin.castAdd 1 t))
    · rw [if_pos h1, one_mul]
      rw [if_neg]
      intro h2
      apply hij
      funext s
      refine Fin.addCases (fun t => ?_) (fun t => ?_) s
      · exact congrFun h1 t
      · exact congrFun h2 t
    · rw [if_neg h1, zero_mul]

lemma trace_symProjector (m : ℕ) :
    (symProjector a m).trace = (symDimension (Fintype.card a) m : ℂ) := by
  induction m with
  | zero =>
    have h := wtb_trace_mul_symProjector (a := a) 0 1
    rw [Matrix.one_mul] at h
    rw [h]
    simp only [wtbS, symDimension, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [Matrix.one_apply, if_pos (Subsingleton.elim _ _)]
    simp
  | succ m ih =>
    have h := wtb_step (a := a) m 1
    rw [wtb_app_one, Matrix.one_mul, Matrix.one_mul, ih] at h
    have hdim := wtb_dim (Fintype.card a) m
    have hdimC : ((m : ℂ) + 1) * (symDimension (Fintype.card a) (m + 1) : ℂ) =
        ((m : ℂ) + Fintype.card a) * (symDimension (Fintype.card a) m : ℂ) := by
      exact_mod_cast hdim
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    apply mul_left_cancel₀ hm
    rw [h, hdimC]

end WTB

open MomentFormula in
lemma mom_trace (d m : ℕ) (h : Nonempty (Fin d)) :
    (opIntegral (uniformPure (Fin d))
      (fun u => tensorPower m (MixedCloning.Optimal.pure u))).trace = 1 := by
  have hdiag : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∑ i, T d m h U i i = 1 := by
    intro U
    unfold T
    simp only [tP_pure_apply, map_prod]
    rw [show (∑ i : Word (Fin d) m, (∏ t, ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Fin d) h) 1) (i t)) *
        ∏ t, conj (((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Fin d) h) 1) (i t))) =
      ∑ i : Word (Fin d) m, ∏ t, (((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Fin d) h) 1) (i t) *
        conj (((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Fin d) h) 1) (i t))) by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_mul_distrib]]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (k : Fin d) => ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Fin d) h) 1) k *
        conj (((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Fin d) h) 1) k))]
    have hsum : ∑ k : Fin d, ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Fin d) h) 1) k *
        conj (((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Fin d) h) 1) k)
        = 1 := by
      have h1 := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U)
        (@Classical.arbitrary (Fin d) h)) (@Classical.arbitrary (Fin d) h)
      rw [mul_apply, one_apply_eq] at h1
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [orbit_apply, Matrix.star_apply, RCLike.star_def]
      ring
    rw [hsum, Finset.prod_const_one]
  unfold Matrix.trace
  simp only [Matrix.diag, mom_apply d m h]
  rw [← integral_finsetSum _ (fun i _ => T_integrable d m h i i)]
  simp only [hdiag]
  simp

/-- The Haar moment formula `∫ |u⟩⟨u|^{⊗m} du = Π_sym / d[m]`. -/
theorem moment_formula (d m : ℕ) (hd : 1 ≤ d) :
    opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) =
      ((symDim (Fin d) m : ℂ))⁻¹ • symProjector (Fin d) m := by
  have h : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hX := MomentFormula.mom_eq_smul d m h
  set c := opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
    (fun _ => @Classical.arbitrary (Fin d) h) (fun _ => @Classical.arbitrary (Fin d) h) with hc
  have htr := mom_trace d m h
  rw [hX, Matrix.trace_smul, WTB.trace_symProjector, Fintype.card_fin, smul_eq_mul] at htr
  have hpos : 0 < symDimension d m := by
    unfold symDimension
    exact Nat.choose_pos (by omega)
  have hne : (symDimension d m : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc' : c = ((symDimension d m : ℂ))⁻¹ := by
    exact eq_inv_of_mul_eq_one_left htr
  rw [hX, hc']
  simp [symDim]

namespace L54

lemma p26_permMatrix_apply {a : Type} [DecidableEq a] {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Word a n) :
    permMatrix (a := a) n π i j = if i ∘ π = j then 1 else 0 := by
  unfold permMatrix
  by_cases h : i ∘ π = j
  · rw [if_pos h, if_pos]
    subst h
    funext x
    simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    subst h'
    funext x
    simp

lemma p26_permMatrix_one {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) :
    permMatrix (a := a) n 1 = 1 := by
  ext i j
  rw [p26_permMatrix_apply, Matrix.one_apply]
  simp

lemma p26_permMatrix_mul {a : Type} [Fintype a] [DecidableEq a] (n : ℕ)
    (g h : Equiv.Perm (Fin n)) :
    permMatrix (a := a) n (g * h) = permMatrix n g * permMatrix n h := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [p26_permMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Equiv.Perm.coe_mul]
  rfl

/-- `π ↦ P(π)` as a monoid homomorphism. -/
noncomputable def p26Hom (a : Type) [Fintype a] [DecidableEq a] (n : ℕ) :
    Equiv.Perm (Fin n) →* Op (Word a n) where
  toFun := permMatrix n
  map_one' := p26_permMatrix_one n
  map_mul' := p26_permMatrix_mul n

lemma p26_permAction_eq {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (x : SymAlg n) :
    permAction (a := a) x =
      MonoidAlgebra.lift ℂ (Op (Word a n)) (Equiv.Perm (Fin n)) (p26Hom a n) x := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · rfl
  · intro i; simp

lemma p26_permAction_mul {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (x y : SymAlg n) :
    permAction (a := a) (x * y) = permAction x * permAction y := by
  simp only [p26_permAction_eq, map_mul]

lemma p26_permAction_smul {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (c : ℂ)
    (x : SymAlg n) : permAction (a := a) (c • x) = c • permAction x := by
  simp only [p26_permAction_eq, map_smul]


lemma list_ofFn_smul_prod {A : Type*} [Ring A] [Algebra ℂ A] (k : ℕ) (c : Fin k → ℂ)
    (x : Fin k → A) :
    (List.ofFn fun j => c j • x j).prod = (∏ j, c j) • (List.ofFn x).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ih (fun j => c j.succ) (fun j => x j.succ), Fin.prod_univ_succ, smul_mul_smul_comm]

lemma jmUpperScaled_eq (n k : ℕ) :
    jmUpperScaled n k = (((n + k).descFactorial k : ℕ) : ℂ)⁻¹ • jmUpper n k := by
  unfold jmUpperScaled jmUpper
  rw [list_ofFn_smul_prod]
  congr 1
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod]
  congr 2
  rw [Fin.prod_univ_eq_prod_range (fun i => n + k - i) k, ← Nat.descFactorial_eq_prod_range]

lemma dim_identity (d n k : ℕ) :
    symDimension d n * (d + n).ascFactorial k =
      symDimension d (n + k) * (n + k).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, show n + (k + 1) = (n + k) + 1 by ring,
      Nat.succ_descFactorial_succ]
    have hd := WTB.wtb_dim d (n + k)
    calc symDimension d n * ((d + n + k) * (d + n).ascFactorial k)
        = (d + n + k) * (symDimension d n * (d + n).ascFactorial k) := by ring
      _ = (d + n + k) * (symDimension d (n + k) * (n + k).descFactorial k) := by rw [ih]
      _ = ((n + k + 1) * symDimension d (n + k + 1)) * (n + k).descFactorial k := by
          rw [hd]; ring
      _ = symDimension d (n + k + 1) * ((n + k + 1) * (n + k).descFactorial k) := by ring

end L54

open L54 in
/-- Lemma 5.4 (proved above). -/
theorem lemma54 (d n k : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ((symDim (Fin d) n : ℂ) * ((d + n).ascFactorial k : ℂ)) •
        opIntegral (uniformPure (Fin d)) (fun u => tensorPower (n + k) (pure u)) =
      permAction (jmUpper n k) *
        tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) k)) := by
  rw [moment_formula d (n + k) (by omega), smul_smul,
    MixedTomoReduction.proposition_2_6 d n k hn (by omega), jmUpperScaled_eq,
    p26_permAction_smul, Matrix.smul_mul, smul_smul]
  have hid := dim_identity d n k
  have hidC : (symDimension d n : ℂ) * ((d + n).ascFactorial k : ℂ) =
      (symDimension d (n + k) : ℂ) * (((n + k).descFactorial k : ℕ) : ℂ) := by
    exact_mod_cast hid
  have hne1 : (symDimension d (n + k) : ℂ) ≠ 0 := by
    have : 0 < symDimension d (n + k) := by
      unfold symDimension; exact Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  have hne2 : (((n + k).descFactorial k : ℕ) : ℂ) ≠ 0 := by
    have : 0 < (n + k).descFactorial k := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this.ne'
  have hcoef : (symDim (Fin d) n : ℂ) * ((d + n).ascFactorial k : ℂ) *
      ((symDim (Fin d) (n + k) : ℂ))⁻¹ * (((n + k).descFactorial k : ℕ) : ℂ)⁻¹ = 1 := by
    simp only [symDim, Fintype.card_fin]
    rw [hidC]
    field_simp
  rw [hcoef, one_smul]

namespace L55

lemma p53_integrable (d : ℕ) (g : (Fin d → ℂ) → ℂ) (hg : Continuous g) :
    Integrable g (uniformPure (Fin d)) := by
  unfold uniformPure
  split_ifs with h
  · rw [integrable_map_measure hg.aestronglyMeasurable (continuous_orbit _ _).aemeasurable]
    exact (hg.comp (continuous_orbit _ _)).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  · exact integrable_zero_measure

lemma tensorAppend_tP {a : Type} (n k : ℕ) (A : Op a) :
    tensorAppend (tensorPower n A) (tensorPower k A) = tensorPower (n + k) A := by
  ext i j
  simp only [tensorAppend, tensorPower]
  rw [Fin.prod_univ_add]

lemma tP_one_reg {a : Type} (X : Op a) (i j : Word a 1) :
    tensorPower 1 X i j = X (i 0) (j 0) := by
  simp [tensorPower]

lemma tensorAppend_one_reg_sub {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (A : Op (Word a n)) (α β : ℂ) (P : Op a) :
    tensorAppend A (tensorPower 1 (α • P - β • (1 : Op a))) =
      α • tensorAppend A (tensorPower 1 P) - β • tensorAppend A (1 : Op (Word a 1)) := by
  ext i j
  simp only [tensorAppend, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, tP_one_reg]
  have h1 : (1 : Op (Word a 1)) (fun t => i (Fin.natAdd n t)) (fun t => j (Fin.natAdd n t)) =
      (1 : Op a) (i (Fin.natAdd n 0)) (j (Fin.natAdd n 0)) := by
    rw [← MomentFormula.tP_one (a := a) 1, tP_one_reg]
  rw [h1]
  ring

lemma permAction_one {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) :
    permAction (a := a) (1 : SymAlg n) = 1 := by
  rw [L54.p26_permAction_eq, map_one]

lemma permAction_add {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (x y : SymAlg n) :
    permAction (a := a) (x + y) = permAction x + permAction y := by
  simp only [L54.p26_permAction_eq, map_add]

lemma jmUpper_one (n : ℕ) : jmUpper n 1 = 1 + jm (n + 1) (Fin.last n) := by
  unfold jmUpper
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

end L55

open L54 L55 MomentFormula in
/-- Lemma 5.5 (p. 32): `M^{(1)}_mom = (1/n) X_{n+1} (Π^n_sym ⊗ I)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma55 (d n : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    momentOp (a := Fin d) n 1 =
      ((n : ℂ)⁻¹) • (permAction (jm (n + 1) (Fin.last n)) *
        tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) 1))) := by
  have h : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcard : (Fintype.card (Fin d) : ℂ) = d := by simp
  set α : ℂ := ((Fintype.card (Fin d) : ℂ) + n) / n with hα
  set β : ℂ := ((n : ℂ))⁻¹ with hβ
  set μ := uniformPure (Fin d) with hμ
  set Xn := opIntegral μ (fun u => tensorPower n (MixedCloning.Optimal.pure u)) with hXn
  set Xn1 := opIntegral μ (fun u => tensorPower (n + 1) (MixedCloning.Optimal.pure u)) with hXn1
  set Z := tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) 1)) with hZ
  -- the integrand
  have hint : ∀ u : Fin d → ℂ,
      tensorAppend (tensorPower n (MixedCloning.Optimal.pure u)) (tensorPower 1 (gpsEst n u)) =
        α • tensorPower (n + 1) (MixedCloning.Optimal.pure u) -
          β • tensorAppend (tensorPower n (MixedCloning.Optimal.pure u)) (1 : Op (Word (Fin d) 1)) := by
    intro u
    unfold gpsEst
    rw [tensorAppend_one_reg_sub, tensorAppend_tP]
  -- integrate
  have hI : opIntegral μ (fun u => tensorAppend (tensorPower n (MixedCloning.Optimal.pure u))
      (tensorPower 1 (gpsEst n u))) =
      α • Xn1 - β • tensorAppend Xn (1 : Op (Word (Fin d) 1)) := by
    simp only [hint]
    ext i j
    simp only [opIntegral, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, tensorAppend, hXn, hXn1]
    have hi1 : Integrable (fun u : Fin d → ℂ =>
        tensorPower (n + 1) (MixedCloning.Optimal.pure u) i j) μ :=
      p53_integrable d _ (contP d (n + 1) i j)
    have hi2 : Integrable (fun u : Fin d → ℂ =>
        tensorPower n (MixedCloning.Optimal.pure u) (fun t => i (Fin.castAdd 1 t))
          (fun t => j (Fin.castAdd 1 t))) μ :=
      p53_integrable d _ (contP d n _ _)
    rw [integral_sub (hi1.const_mul α) ((hi2.mul_const _).const_mul β),
      integral_const_mul, integral_const_mul, integral_mul_const]
  -- the two moment integrals
  have hXn_eq : Xn = ((symDim (Fin d) n : ℂ))⁻¹ • symProjector (Fin d) n :=
    moment_formula d n (by omega)
  have h54 := lemma54 d n 1 hn hd le_rfl
  rw [jmUpper_one, Nat.ascFactorial_succ, Nat.ascFactorial_zero, add_zero, mul_one] at h54
  have hd0 : ((d : ℂ) + n) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) + n := by positivity
    exact_mod_cast this.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsd : (symDim (Fin d) n : ℂ) ≠ 0 := by
    have : 0 < symDim (Fin d) n := by
      simp only [symDim, Fintype.card_fin]
      unfold symDimension; exact Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  unfold momentOp
  rw [hI, smul_sub, smul_smul, smul_smul, hXn_eq]
  have hTA : tensorAppend (((symDim (Fin d) n : ℂ))⁻¹ • symProjector (Fin d) n)
      (1 : Op (Word (Fin d) 1)) = ((symDim (Fin d) n : ℂ))⁻¹ • Z := by
    ext i j
    simp only [tensorAppend, Matrix.smul_apply, smul_eq_mul, hZ]
    ring
  rw [hTA, smul_smul]
  have hX1 : ((symDim (Fin d) n : ℂ) * α) • Xn1 =
      ((n : ℂ))⁻¹ • ((1 + permAction (jm (n + 1) (Fin.last n))) * Z) := by
    have : ((symDim (Fin d) n : ℂ) * α) =
        ((n : ℂ))⁻¹ * ((symDim (Fin d) n : ℂ) * (((d + n : ℕ)) : ℂ)) := by
      rw [hα, hcard]
      push_cast
      field_simp
    rw [this, ← smul_smul]
    congr 1
    rw [h54, permAction_add, permAction_one]
  rw [hX1]
  have hc : (symDim (Fin d) n : ℂ) * β * ((symDim (Fin d) n : ℂ))⁻¹ = ((n : ℂ))⁻¹ := by
    rw [hβ]
    field_simp
  rw [hc, Matrix.add_mul, Matrix.one_mul, smul_add]
  abel

namespace L57

lemma last_eq_natAdd (n : ℕ) : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
  ext; simp

lemma append_comp_swap {a : Type} (n : ℕ) (z : Word a n) (i : Word a 1) (j : Fin n) :
    (Fin.append z i : Word a (n + 1)) ∘ Equiv.swap (Fin.castSucc j) (Fin.last n) =
      Fin.append (Function.update z j (i 0)) (fun _ => z j) := by
  funext t
  refine Fin.lastCases ?_ (fun s => ?_) t
  · simp only [Function.comp_apply, Equiv.swap_apply_right]
    rw [last_eq_natAdd, Fin.append_right]
    exact Fin.append_left z i j
  · simp only [Function.comp_apply]
    by_cases hs : s = j
    · subst hs
      rw [Equiv.swap_apply_left, last_eq_natAdd, Fin.append_right]
      have := Fin.append_left (Function.update z s (i 0)) (fun _ : Fin 1 => z s) s
      rw [show Fin.castSucc s = Fin.castAdd 1 s from rfl, this, Function.update_self]
    · have h1 : Fin.castSucc s ≠ Fin.castSucc j := fun h => hs (Fin.castSucc_injective _ h)
      have h2 : Fin.castSucc s ≠ Fin.last n := Fin.castSucc_ne_last s
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [show Fin.castSucc s = Fin.castAdd 1 s from rfl, Fin.append_left, Fin.append_left,
        Function.update_of_ne hs]

lemma tensorAppend_one_apply {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) (X : Op (Word a n))
    (z w : Word a n) (u v : Word a 1) :
    tensorAppend X (1 : Op (Word a 1)) (Fin.append z u) (Fin.append w v) =
      X z w * (if u 0 = v 0 then 1 else 0) := by
  simp only [tensorAppend]
  have h1 : (fun t => (Fin.append z u : Word a (n + 1)) (Fin.castAdd 1 t)) = z := by
    funext t; exact Fin.append_left z u t
  have h2 : (fun t => (Fin.append w v : Word a (n + 1)) (Fin.castAdd 1 t)) = w := by
    funext t; exact Fin.append_left w v t
  have h3 : (fun t => (Fin.append z u : Word a (n + 1)) (Fin.natAdd n t)) = u := by
    funext t; exact Fin.append_right z u t
  have h4 : (fun t => (Fin.append w v : Word a (n + 1)) (Fin.natAdd n t)) = v := by
    funext t; exact Fin.append_right w v t
  rw [h1, h2, h3, h4, one_apply]
  congr 1
  have : (u = v) ↔ (u 0 = v 0) := by
    constructor
    · intro h; rw [h]
    · intro h; funext t; rw [Subsingleton.elim t 0]; exact h
  by_cases huv : u = v
  · rw [if_pos huv, if_pos (this.mp huv)]
  · rw [if_neg huv, if_neg (fun h => huv (this.mpr h))]

lemma permMatrix_apply' {a : Type} [DecidableEq a] {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Word a n) :
    permMatrix (a := a) n π i j = if i ∘ π = j then 1 else 0 := by
  unfold permMatrix
  by_cases h : i ∘ π = j
  · rw [if_pos h, if_pos]
    subst h
    funext x
    simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    subst h'
    funext x
    simp

lemma perm_mul_apply {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Op (Word a n)) (x y : Word a n) :
    (permMatrix (a := a) n π * M) x y = M (x ∘ π) y := by
  rw [mul_apply]
  simp only [permMatrix_apply', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

lemma mul_perm_apply' {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Op (Word a n)) (x y : Word a n) :
    (M * permMatrix (a := a) n π) x y = M x (y ∘ π.symm) := by
  rw [mul_apply]
  rw [Finset.sum_eq_single (y ∘ π.symm)]
  · rw [permMatrix_apply', if_pos (by funext t; simp), mul_one]
  · intro w _ hw
    rw [permMatrix_apply', if_neg, mul_zero]
    intro h
    apply hw
    rw [← h]
    funext t
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatrix_conjTranspose {a : Type} [DecidableEq a] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permMatrix (a := a) n π)ᴴ = permMatrix n π⁻¹ := by
  ext x y
  rw [conjTranspose_apply, permMatrix_apply', permMatrix_apply']
  have : (y ∘ π = x) ↔ (x ∘ ⇑π⁻¹ = y) := by
    constructor
    · intro h; rw [← h]; funext t; simp
    · intro h; rw [← h]; funext t; simp
  by_cases h : y ∘ π = x
  · rw [if_pos h, if_pos (this.mp h), star_one]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h')), star_zero]

/-- A symmetric state is invariant under simultaneous relabelling of both indices. -/
lemma sym_invariant {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (ψ : Op (Word a n))
    (hP : ∀ σ : Equiv.Perm (Fin n), permMatrix n σ * ψ = ψ) (hH : ψᴴ = ψ)
    (σ : Equiv.Perm (Fin n)) (x y : Word a n) : ψ (x ∘ σ) (y ∘ σ) = ψ x y := by
  have hQ : ∀ τ : Equiv.Perm (Fin n), ψ * permMatrix n τ = ψ := by
    intro τ
    have h1 : (permMatrix n τ⁻¹ * ψ)ᴴ = ψᴴ := by rw [hP]
    rw [conjTranspose_mul, hH, permMatrix_conjTranspose, inv_inv] at h1
    exact h1
  have h1 : ψ (x ∘ σ) (y ∘ σ) = ψ x (y ∘ σ) := by
    have := congrFun (congrFun (hP σ) x) (y ∘ σ)
    rw [perm_mul_apply] at this
    exact this
  have h2 : ψ x (y ∘ σ) = ψ x y := by
    have := congrFun (congrFun (hQ σ) x) (y ∘ σ)
    rw [mul_perm_apply'] at this
    rw [← this]
    congr 1
    funext t
    simp
  rw [h1, h2]

/-- The site-`j` marginal of a symmetric state equals the first-site marginal. -/
lemma site_marginal {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (hn : 1 ≤ n)
    (ψ : Op (Word a n)) (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word a n),
      ψ (x ∘ σ) (y ∘ σ) = ψ x y) (j : Fin n) (x y : a) :
    ∑ z : Word a n, (if z j = y then ψ (Function.update z j x) z else 0) =
      marginal1 ψ x y := by
  set o : Fin n := ⟨0, hn⟩ with ho
  set σ : Equiv.Perm (Fin n) := Equiv.swap j o with hσ
  -- move site `j` to site `0`
  have hstep : ∑ z : Word a n, (if z j = y then ψ (Function.update z j x) z else 0) =
      ∑ z : Word a n, (if z o = y then ψ (Function.update z o x) z else 0) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl a)) _ _ (fun z => ?_)
    have hz : (Equiv.arrowCongr σ (Equiv.refl a)) z = z ∘ σ.symm := by
      funext t; simp [Equiv.arrowCongr_apply]
    rw [hz]
    have h1 : (z ∘ σ.symm) o = z j := by
      simp [hσ, Equiv.swap_apply_right]
    rw [h1]
    by_cases hzy : z j = y
    · rw [if_pos hzy, if_pos hzy]
      have h2 : Function.update (z ∘ σ.symm) o x = (Function.update z j x) ∘ σ.symm := by
        rw [Function.update_comp_equiv]
        congr 1
        simp [hσ, Equiv.swap_apply_right]
      rw [h2]
      exact (hinv σ.symm _ _).symm
    · rw [if_neg hzy, if_neg hzy]
  rw [hstep]
  -- identify with `marginal1`
  unfold marginal1 ofOne marginal
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun w => joinAt 1 (fun _ => y) w)
    (fun z => fun s : Fin (n - 1) => z ⟨s.val + 1, by have := s.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [joinAt, ho]
  · intro z _
    exact Finset.mem_univ _
  · intro w _
    funext s
    simp [joinAt]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext t
    simp only [joinAt]
    split_ifs with ht
    · rw [← hz]
      congr 1
      ext
      simp [ho]
      omega
    · congr 1
      ext
      simp
      omega
  · intro w _
    congr 1
    funext t
    simp only [joinAt, Function.update_apply]
    by_cases ht : t = o
    · subst ht
      simp [ho]
    · rw [if_neg ht]
      have : ¬ t.val < 1 := by
        intro h1
        apply ht
        ext
        simp [ho]
        omega
      rw [dif_neg this, dif_neg this]

end L57

namespace L57b

def p53_split (a : Type) (n k : ℕ) : Word a (n + k) ≃ Word a n × Word a k where
  toFun c := (fun t => c (Fin.castAdd k t), fun t => c (Fin.natAdd n t))
  invFun p := Fin.append p.1 p.2
  left_inv c := Fin.append_castAdd_natAdd
  right_inv p := by
    ext t
    · simp [Fin.append_left]
    · simp [Fin.append_right]



lemma tensorAppend_mul {a : Type} [Fintype a] [DecidableEq a] {n k : ℕ}
    (A C : Op (Word a n)) (B D : Op (Word a k)) :
    tensorAppend A B * tensorAppend C D = tensorAppend (A * C) (B * D) := by
  ext i j
  rw [mul_apply, ← (p53_split a n k).symm.sum_comp, Fintype.sum_prod_type]
  simp only [p53_split, Equiv.coe_fn_symm_mk, tensorAppend, Fin.append_left, Fin.append_right,
    mul_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
  ring

lemma permAction_perm {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permAction (a := a) (perm π) = permMatrix n π := by
  rw [L54.p26_permAction_eq]
  unfold perm
  rw [MonoidAlgebra.lift_of]
  rfl

lemma permAction_jm_last {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) :
    permAction (a := a) (jm (n + 1) (Fin.last n)) =
      ∑ j : Fin n, permMatrix (n + 1) (Equiv.swap (Fin.castSucc j) (Fin.last n)) := by
  unfold jm
  rw [L54.p26_permAction_eq, map_sum]
  simp only [← L54.p26_permAction_eq, transp, permAction_perm]
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

lemma traceFirst_jm {d n : ℕ} (hn : 1 ≤ n) (ψ : Op (Word (Fin d) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Fin d) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (i i' : Word (Fin d) 1) :
    traceFirst n 1 (permAction (jm (n + 1) (Fin.last n)) *
        tensorAppend ψ (1 : Op (Word (Fin d) 1))) i i' =
      (n : ℂ) * marginal1 ψ (i 0) (i' 0) := by
  rw [permAction_jm_last, Finset.sum_mul]
  unfold traceFirst
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin n, ∑ z : Word (Fin d) n,
      ((permMatrix (a := Fin d) (n + 1) (Equiv.swap (Fin.castSucc j) (Fin.last n)) *
        tensorAppend ψ (1 : Op (Word (Fin d) 1)) : Op (Word (Fin d) (n + 1)))) (Fin.append z i)
          (Fin.append z i') =
      marginal1 ψ (i 0) (i' 0) := by
    intro j
    rw [← L57.site_marginal hn ψ hinv j (i 0) (i' 0)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [L57.perm_mul_apply, L57.append_comp_swap, L57.tensorAppend_one_apply]
    by_cases hz : z j = i' 0
    · rw [if_pos hz, if_pos hz, mul_one]
    · rw [if_neg hz, if_neg hz, mul_zero]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end L57b


namespace L56

open L54 L55 L57b MomentFormula

/-- The embedded transposition: `swap a b` on the first `n+1` sites, extended by a fixed last site. -/
lemma tensorAppend_perm_swap {d n : ℕ} (a b : Fin (n + 1)) :
    tensorAppend (n := n + 1) (k := 1) (permMatrix (a := Fin d) (n + 1) (Equiv.swap a b))
      (1 : Op (Word (Fin d) 1)) =
      permMatrix (n + 1 + 1) (Equiv.swap (Fin.castSucc a) (Fin.castSucc b)) := by
  ext x y
  simp only [tensorAppend, L57.permMatrix_apply', one_apply]
  have key : (x ∘ ⇑(Equiv.swap (Fin.castSucc a) (Fin.castSucc b)) = y) ↔
      ((fun t => x (Fin.castAdd 1 t)) ∘ ⇑(Equiv.swap a b) = (fun t => y (Fin.castAdd 1 t)) ∧
        (fun t : Fin 1 => x (Fin.natAdd (n + 1) t)) = (fun t => y (Fin.natAdd (n + 1) t))) := by
    constructor
    · intro h
      subst h
      refine ⟨?_, ?_⟩
      · funext t
        simp only [Function.comp_apply]
        congr 1
        exact ((Fin.castSucc_injective _).swap_apply a b t).symm
      · funext t
        simp only [Function.comp_apply]
        congr 1
        have h1 : Fin.natAdd (n + 1) t = Fin.last (n + 1) := by
          ext; simp [Subsingleton.elim t 0]
        rw [h1]
        exact (Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
          (Fin.castSucc_ne_last b).symm).symm
    · rintro ⟨h1, h2⟩
      funext s
      refine Fin.lastCases ?_ (fun u => ?_) s
      · simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
          (Fin.castSucc_ne_last b).symm]
        have := congrFun h2 0
        exact this
      · simp only [Function.comp_apply]
        rw [(Fin.castSucc_injective _).swap_apply a b u]
        have := congrFun h1 u
        exact this
  by_cases h : x ∘ ⇑(Equiv.swap (Fin.castSucc a) (Fin.castSucc b)) = y
  · obtain ⟨h1, h2⟩ := key.mp h
    rw [if_pos h, if_pos h1, if_pos h2, mul_one]
  · rw [if_neg h]
    by_cases h1 : (fun t => x (Fin.castAdd 1 t)) ∘ ⇑(Equiv.swap a b) = (fun t => y (Fin.castAdd 1 t))
    · rw [if_pos h1, one_mul, if_neg (fun h2 => h (key.mpr ⟨h1, h2⟩))]
    · rw [if_neg h1, zero_mul]

lemma tensorAppend_add_left {a : Type} {n k : ℕ} (A B : Op (Word a n)) (C : Op (Word a k)) :
    tensorAppend (A + B) C = tensorAppend A C + tensorAppend B C := by
  ext x y; simp only [tensorAppend, Matrix.add_apply]; ring

lemma tensorAppend_sub_left {a : Type} {n k : ℕ} (A B : Op (Word a n)) (C : Op (Word a k)) :
    tensorAppend (A - B) C = tensorAppend A C - tensorAppend B C := by
  ext x y; simp only [tensorAppend, Matrix.sub_apply]; ring

lemma tensorAppend_smul_left {a : Type} {n k : ℕ} (c : ℂ) (A : Op (Word a n)) (C : Op (Word a k)) :
    tensorAppend (c • A) C = c • tensorAppend A C := by
  ext x y; simp only [tensorAppend, Matrix.smul_apply, smul_eq_mul]; ring

lemma tensorAppend_sum_left {a : Type} {n k : ℕ} {ι : Type} (s : Finset ι) (A : ι → Op (Word a n))
    (C : Op (Word a k)) :
    tensorAppend (∑ j ∈ s, A j) C = ∑ j ∈ s, tensorAppend (A j) C := by
  ext x y; simp only [tensorAppend, Matrix.sum_apply, Finset.sum_mul]

lemma tensorAppend_one_one {a : Type} [DecidableEq a] {n k : ℕ} :
    tensorAppend (1 : Op (Word a n)) (1 : Op (Word a k)) = 1 := by
  ext x y
  simp only [tensorAppend, one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    by_cases h1 : (fun t => x (Fin.castAdd k t)) = (fun t => y (Fin.castAdd k t))
    · rw [if_pos h1, one_mul, if_neg]
      intro h2
      apply hxy
      funext s
      refine Fin.addCases (fun t => ?_) (fun t => ?_) s
      · exact congrFun h1 t
      · exact congrFun h2 t
    · rw [if_neg h1, zero_mul]

lemma castSucc_last_eq (n : ℕ) : (Fin.castSucc (Fin.last n) : Fin (n + 1 + 1)) = ⟨n, by omega⟩ := by
  ext; simp

lemma permAction_jm_mid {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) :
    permAction (a := a) (jm (n + 2) ⟨n, by omega⟩) =
      ∑ j : Fin n, permMatrix (n + 2)
        (Equiv.swap (Fin.castSucc (Fin.castSucc j)) (Fin.castSucc (Fin.last n))) := by
  unfold jm
  rw [L54.p26_permAction_eq, map_sum]
  simp only [← L54.p26_permAction_eq, transp, permAction_perm]
  rw [Finset.sum_filter]
  rw [show (Finset.univ : Finset (Fin (n + 2))) = Finset.univ from rfl]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ¬ (Fin.last (n + 1) < (⟨n, by omega⟩ : Fin (n + 2))) := by
    simp [Fin.lt_def]
  have h2 : ¬ (Fin.castSucc (Fin.last n) < (⟨n, by omega⟩ : Fin (n + 2))) := by
    simp [Fin.lt_def]
  have h3 : ∀ j : Fin n, Fin.castSucc (Fin.castSucc j) < (⟨n, by omega⟩ : Fin (n + 2)) := by
    intro j; simp [Fin.lt_def]
  rw [if_neg h1, if_neg h2, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos (h3 j), castSucc_last_eq]

lemma embed_jm {d n : ℕ} :
    tensorAppend (n := n + 1) (k := 1)
      (permAction (a := Fin d) (1 + jm (n + 1) (Fin.last n))) (1 : Op (Word (Fin d) 1)) =
      permAction (a := Fin d) (1 + jm (n + 2) ⟨n, by omega⟩) := by
  rw [permAction_add, permAction_one, permAction_add, permAction_one, tensorAppend_add_left,
    tensorAppend_one_one, permAction_jm_last, permAction_jm_mid, tensorAppend_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact tensorAppend_perm_swap (Fin.castSucc j) (Fin.last n)

lemma tensorAppend_assoc_one {d n : ℕ} (A : Op (Word (Fin d) n)) :
    tensorAppend (n := n + 1) (k := 1) (tensorAppend A (1 : Op (Word (Fin d) 1)))
      (1 : Op (Word (Fin d) 1)) = tensorAppend (n := n) (k := 2) A (1 : Op (Word (Fin d) 2)) := by
  ext x y
  simp only [tensorAppend, one_apply]
  have e1 : (fun t => (fun t => x (Fin.castAdd 1 t)) (Fin.castAdd 1 t)) =
      (fun t => x (Fin.castAdd 2 t)) := by funext t; rfl
  have e2 : (fun t => (fun t => y (Fin.castAdd 1 t)) (Fin.castAdd 1 t)) =
      (fun t => y (Fin.castAdd 2 t)) := by funext t; rfl
  simp only [e1, e2]
  rw [mul_assoc]
  congr 1
  have key : ((fun t : Fin 2 => x (Fin.natAdd n t)) = fun t => y (Fin.natAdd n t)) ↔
      (((fun t : Fin 1 => (fun t => x (Fin.castAdd 1 t)) (Fin.natAdd n t)) =
        fun t => (fun t => y (Fin.castAdd 1 t)) (Fin.natAdd n t)) ∧
       ((fun t : Fin 1 => x (Fin.natAdd (n + 1) t)) = fun t => y (Fin.natAdd (n + 1) t))) := by
    constructor
    · intro h
      refine ⟨funext fun t => ?_, funext fun t => ?_⟩
      · have := congrFun h 0
        rw [Subsingleton.elim t 0]
        exact this
      · have := congrFun h 1
        rw [Subsingleton.elim t 0]
        exact this
    · rintro ⟨h1, h2⟩
      funext t
      fin_cases t
      · exact congrFun h1 0
      · exact congrFun h2 0
  by_cases h : (fun t : Fin 2 => x (Fin.natAdd n t)) = fun t => y (Fin.natAdd n t)
  · obtain ⟨h1, h2⟩ := key.mp h
    rw [if_pos h, if_pos h1, if_pos h2, mul_one]
  · rw [if_neg h]
    by_cases h1 : ((fun t : Fin 1 => (fun t => x (Fin.castAdd 1 t)) (Fin.natAdd n t)) =
        fun t => (fun t => y (Fin.castAdd 1 t)) (Fin.natAdd n t))
    · rw [if_pos h1, one_mul, if_neg (fun h2 => h (key.mpr ⟨h1, h2⟩))]
    · rw [if_neg h1, zero_mul]

/-! ### Group-algebra identities in `ℂ[S_{n+2}]` -/

lemma perm_mul_perm {n : ℕ} (π σ : Equiv.Perm (Fin n)) : perm π * perm σ = perm (π * σ) := by
  unfold perm
  rw [← map_mul]

lemma transp_mul_self {n : ℕ} (i j : Fin n) : transp i j * transp i j = 1 := by
  unfold transp
  rw [perm_mul_perm, Equiv.swap_mul_self]
  unfold perm
  exact map_one _

lemma sum_filter_lt_last {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (n + 1) → M) :
    ∑ j ∈ Finset.univ.filter (· < Fin.last n), f j = ∑ j : Fin n, f (Fin.castSucc j) := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

lemma sum_filter_lt_mid {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (n + 2) → M) :
    ∑ j ∈ Finset.univ.filter (· < (⟨n, by omega⟩ : Fin (n + 2))), f j =
      ∑ j : Fin n, f (Fin.castSucc (Fin.castSucc j)) := by
  rw [Finset.sum_filter]
  rw [show (Finset.univ : Finset (Fin (n + 2))) = Finset.univ from rfl]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ¬ (Fin.last (n + 1) < (⟨n, by omega⟩ : Fin (n + 2))) := by simp [Fin.lt_def]
  have h2 : ¬ (Fin.castSucc (Fin.last n) < (⟨n, by omega⟩ : Fin (n + 2))) := by
    simp [Fin.lt_def]
  have h3 : ∀ j : Fin n, Fin.castSucc (Fin.castSucc j) < (⟨n, by omega⟩ : Fin (n + 2)) := by
    intro j; simp [Fin.lt_def]
  rw [if_neg h1, if_neg h2, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos (h3 j)]

/-- `τ (e + X_{n+1}) τ = e + X_{n+2} − τ` with `τ = (n+1, n+2)`. -/
lemma conj_jm (n : ℕ) :
    transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) * (1 + jm (n + 2) ⟨n, by omega⟩) *
        transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) =
      1 + jm (n + 2) (Fin.last (n + 1)) - transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) := by
  set τ := transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) with hτ
  have hJ1 : jm (n + 2) ⟨n, by omega⟩ =
      ∑ j : Fin n, transp (Fin.castSucc (Fin.castSucc j)) (⟨n, by omega⟩ : Fin (n + 2)) := by
    unfold jm
    exact sum_filter_lt_mid n (fun j => transp j ⟨n, by omega⟩)
  have hJ2 : jm (n + 2) (Fin.last (n + 1)) =
      ∑ j : Fin n, transp (Fin.castSucc (Fin.castSucc j)) (Fin.last (n + 1)) + τ := by
    unfold jm
    rw [sum_filter_lt_last (n + 1) (fun j => transp j (Fin.last (n + 1))), Fin.sum_univ_castSucc]
    congr 1
  have hconj : ∀ j : Fin n, τ * transp (Fin.castSucc (Fin.castSucc j)) (⟨n, by omega⟩ : Fin (n + 2)) * τ =
      transp (Fin.castSucc (Fin.castSucc j)) (Fin.last (n + 1)) := by
    intro j
    rw [hτ]
    unfold transp
    rw [perm_mul_perm, perm_mul_perm]
    congr 1
    have hxy : Fin.castSucc (Fin.castSucc j) ≠ (⟨n, by omega⟩ : Fin (n + 2)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hxz : Fin.castSucc (Fin.castSucc j) ≠ Fin.last (n + 1) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Equiv.swap_mul_swap_mul_swap hxy hxz, Equiv.swap_comm]
  rw [mul_add, add_mul, mul_one, transp_mul_self, hJ1, Finset.mul_sum, Finset.sum_mul]
  simp only [hconj]
  rw [hJ2]
  abel

/-- `jmUpper n 2 = (e + X_{n+2})(e + X_{n+1})`. -/
lemma jmUpper_two (n : ℕ) :
    jmUpper n 2 = (1 + jm (n + 2) (Fin.last (n + 1))) * (1 + jm (n + 2) ⟨n, by omega⟩) := by
  unfold jmUpper
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-! ### Index bookkeeping on `n + 2` sites -/

lemma ix1 (n : ℕ) (t : Fin n) :
    (Fin.castAdd 1 (Fin.castSucc t) : Fin (n + 1 + 1)) = Fin.castAdd 2 t := by ext; simp
lemma ix2 (n : ℕ) : (Fin.castAdd 1 (Fin.last n) : Fin (n + 1 + 1)) = Fin.natAdd n (0 : Fin 2) := by
  ext; simp
lemma ix3 (n : ℕ) : (Fin.natAdd (n + 1) (0 : Fin 1) : Fin (n + 1 + 1)) = Fin.natAdd n (1 : Fin 2) := by
  ext; simp

/-- The swap of the last two sites. -/
abbrev τs (n : ℕ) : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n 1)

lemma τs_castAdd (n : ℕ) (t : Fin n) : τs n (Fin.castAdd 2 t) = Fin.castAdd 2 t := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega

lemma τs_zero (n : ℕ) : τs n (Fin.natAdd n 0) = Fin.natAdd n 1 := Equiv.swap_apply_left _ _
lemma τs_one (n : ℕ) : τs n (Fin.natAdd n 1) = Fin.natAdd n 0 := Equiv.swap_apply_right _ _

lemma one_word1 {a : Type} [DecidableEq a] (v w : Word a 1) :
    (1 : Op (Word a 1)) v w = (1 : Op a) (v 0) (w 0) := by
  rw [one_apply, one_apply]
  by_cases h : v = w
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h0; apply h; funext t; rw [Subsingleton.elim t 0]; exact h0

lemma one_word2 {a : Type} [Fintype a] [DecidableEq a] (v w : Word a 2) :
    (1 : Op (Word a 2)) v w = (1 : Op a) (v 0) (w 0) * (1 : Op a) (v 1) (w 1) := by
  rw [← MomentFormula.tP_one (a := a) 2]
  simp [tensorPower, Fin.prod_univ_two]

lemma Y1_apply {d n : ℕ} (P : Op (Fin d)) (x y : Word (Fin d) (n + 2)) :
    tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) P) (1 : Op (Word (Fin d) 1)) x y =
      (∏ t : Fin n, P (x (Fin.castAdd 2 t)) (y (Fin.castAdd 2 t))) *
        P (x (Fin.natAdd n 0)) (y (Fin.natAdd n 0)) *
        (1 : Op (Fin d)) (x (Fin.natAdd n 1)) (y (Fin.natAdd n 1)) := by
  simp only [tensorAppend, tensorPower]
  rw [Fin.prod_univ_castSucc, one_word1]
  simp only [ix1, ix2]
  rfl

/-- The integrand of `M^{(2)}_mom`, expanded. -/
lemma pointwise {d n : ℕ} (u : Fin d → ℂ) (α β : ℂ) (x y : Word (Fin d) (n + 2)) :
    tensorAppend (n := n) (k := 2) (tensorPower n (MixedCloning.Optimal.pure u))
        (tensorPower 2 (α • MixedCloning.Optimal.pure u - β • (1 : Op (Fin d)))) x y =
      α ^ 2 * tensorPower (n + 2) (MixedCloning.Optimal.pure u) x y -
        α * β * (tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) (MixedCloning.Optimal.pure u))
            (1 : Op (Word (Fin d) 1)) x y +
          tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) (MixedCloning.Optimal.pure u))
            (1 : Op (Word (Fin d) 1)) (x ∘ τs n) (y ∘ τs n)) +
        β ^ 2 * tensorAppend (n := n) (k := 2) (tensorPower n (MixedCloning.Optimal.pure u))
          (1 : Op (Word (Fin d) 2)) x y := by
  set P := MixedCloning.Optimal.pure u with hP
  set A := ∏ t : Fin n, P (x (Fin.castAdd 2 t)) (y (Fin.castAdd 2 t)) with hA
  set p0 := P (x (Fin.natAdd n 0)) (y (Fin.natAdd n 0)) with hp0
  set p1 := P (x (Fin.natAdd n 1)) (y (Fin.natAdd n 1)) with hp1
  set δ0 := (1 : Op (Fin d)) (x (Fin.natAdd n 0)) (y (Fin.natAdd n 0)) with hδ0
  set δ1 := (1 : Op (Fin d)) (x (Fin.natAdd n 1)) (y (Fin.natAdd n 1)) with hδ1
  have hL : tensorAppend (n := n) (k := 2) (tensorPower n P)
      (tensorPower 2 (α • P - β • (1 : Op (Fin d)))) x y = A * ((α * p0 - β * δ0) * (α * p1 - β * δ1)) := by
    simp only [tensorAppend, tensorPower, Fin.prod_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    rfl
  have hT : tensorPower (n + 2) P x y = A * (p0 * p1) := by
    simp only [tensorPower]
    rw [Fin.prod_univ_add, Fin.prod_univ_two]
  have hY1 : tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) P) (1 : Op (Word (Fin d) 1)) x y =
      A * p0 * δ1 := Y1_apply P x y
  have hY1' : tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) P) (1 : Op (Word (Fin d) 1))
      (x ∘ τs n) (y ∘ τs n) = A * p1 * δ0 := by
    rw [Y1_apply, hp1, hδ0, hA, one_apply, one_apply]
    simp only [Function.comp_apply, τs_castAdd, τs_zero, τs_one]
  have hY0 : tensorAppend (n := n) (k := 2) (tensorPower n P) (1 : Op (Word (Fin d) 2)) x y =
      A * (δ0 * δ1) := by
    simp only [tensorAppend, tensorPower]
    rw [one_word2]
  rw [hL, hT, hY1, hY1', hY0]
  ring

lemma τs_eq (n : ℕ) : τs n = Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) := by
  have h1 : (Fin.natAdd n (0 : Fin 2) : Fin (n + 2)) = ⟨n, by omega⟩ := by ext; simp
  have h2 : (Fin.natAdd n (1 : Fin 2) : Fin (n + 2)) = Fin.last (n + 1) := by ext; simp
  rw [τs, h1, h2]

lemma τs_symm (n : ℕ) : (τs n).symm = τs n := Equiv.symm_swap _ _

lemma S_mul_S {d n : ℕ} : permMatrix (a := Fin d) (n + 2) (τs n) * permMatrix (n + 2) (τs n) = 1 := by
  rw [MomentFormula.permMatrix_mul', Equiv.swap_mul_self, L54.p26_permMatrix_one]

lemma S_sandwich_apply {d n : ℕ} (M : Op (Word (Fin d) (n + 2))) (x y : Word (Fin d) (n + 2)) :
    ((permMatrix (a := Fin d) (n + 2) (τs n) * M * permMatrix (n + 2) (τs n) :
      Op (Word (Fin d) (n + 2)))) x y = M (x ∘ τs n) (y ∘ τs n) := by
  rw [L57.mul_perm_apply', L57.perm_mul_apply, τs_symm]

lemma S_Z_S {d n : ℕ} :
    permMatrix (a := Fin d) (n + 2) (τs n) *
        tensorAppend (n := n) (k := 2) (symProjector (Fin d) n) (1 : Op (Word (Fin d) 2)) *
        permMatrix (n + 2) (τs n) =
      tensorAppend (n := n) (k := 2) (symProjector (Fin d) n) (1 : Op (Word (Fin d) 2)) := by
  ext x y
  rw [S_sandwich_apply]
  simp only [tensorAppend]
  have hx : (fun t => (x ∘ τs n) (Fin.castAdd 2 t)) = fun t => x (Fin.castAdd 2 t) := by
    funext t; simp only [Function.comp_apply, τs_castAdd]
  have hy : (fun t => (y ∘ τs n) (Fin.castAdd 2 t)) = fun t => y (Fin.castAdd 2 t) := by
    funext t; simp only [Function.comp_apply, τs_castAdd]
  rw [hx, hy, one_word2, one_word2, one_apply, one_apply, one_apply, one_apply]
  simp only [Function.comp_apply, τs_zero, τs_one]
  ring

lemma S_eq_permAction {d n : ℕ} :
    permMatrix (a := Fin d) (n + 2) (τs n) =
      permAction (a := Fin d) (transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1))) := by
  rw [transp, permAction_perm, τs_eq]

end L56

open L54 L55 L57b L56 MomentFormula in
/-- Lemma 5.6 (p. 32): `M^{(2)}_mom = (1/n²)(X_{n+2}X_{n+1} + (n+1, n+2))(Π^n_sym ⊗ I^{⊗2}) − Lower_mom`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma56 (d n : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    momentOp (a := Fin d) n 2 =
      (((n : ℂ) ^ 2)⁻¹) • (permAction (jm (n + 2) (Fin.last (n + 1)) * jm (n + 2) ⟨n, by omega⟩ +
          transp ⟨n, by omega⟩ (Fin.last (n + 1))) *
        tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) 2))) -
      lowerMom n := by
  have h : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcard : (Fintype.card (Fin d) : ℂ) = d := by simp
  set α : ℂ := ((Fintype.card (Fin d) : ℂ) + n) / n with hα
  set β : ℂ := ((n : ℂ))⁻¹ with hβ
  set μ := uniformPure (Fin d) with hμ
  set D : ℂ := (symDim (Fin d) n : ℂ) with hD
  set X0 := opIntegral μ (fun u => tensorPower n (MixedCloning.Optimal.pure u)) with hX0
  set X1 := opIntegral μ (fun u => tensorPower (n + 1) (MixedCloning.Optimal.pure u)) with hX1
  set X2 := opIntegral μ (fun u => tensorPower (n + 2) (MixedCloning.Optimal.pure u)) with hX2
  set Y1 : Op (Word (Fin d) (n + 2)) :=
    tensorAppend (n := n + 1) (k := 1) X1 (1 : Op (Word (Fin d) 1)) with hY1
  set Y0 : Op (Word (Fin d) (n + 2)) :=
    tensorAppend (n := n) (k := 2) X0 (1 : Op (Word (Fin d) 2)) with hY0
  set S := permMatrix (a := Fin d) (n + 2) (τs n) with hS
  set Z := tensorAppend (n := n) (k := 2) (symProjector (Fin d) n) (1 : Op (Word (Fin d) 2))
    with hZ
  set J1 := jm (n + 2) (⟨n, by omega⟩ : Fin (n + 2)) with hJ1
  set J2 := jm (n + 2) (Fin.last (n + 1)) with hJ2
  set τ := transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) with hτ
  have hd0 : ((d : ℂ) + n) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) + n := by positivity
    exact_mod_cast this.ne'
  have hd1 : ((d : ℂ) + n + 1) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) + n + 1 := by positivity
    exact_mod_cast this.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hD0 : D ≠ 0 := by
    have : 0 < symDim (Fin d) n := by
      simp only [symDim, Fintype.card_fin]
      unfold symDimension; exact Nat.choose_pos (by omega)
    rw [hD]; exact_mod_cast this.ne'
  -- integrability
  have hint : ∀ (m : ℕ) (v w : Word (Fin d) m),
      Integrable (fun u : Fin d → ℂ => tensorPower m (MixedCloning.Optimal.pure u) v w) μ :=
    fun m v w => p53_integrable d _ (contP d m v w)
  -- (E1) the expansion of the moment operator
  have hE1 : momentOp (a := Fin d) n 2 =
      D • (α ^ 2 • X2 - (α * β) • (Y1 + S * Y1 * S) + β ^ 2 • Y0) := by
    unfold momentOp
    rw [← hD]
    congr 1
    ext x y
    have hg : ∀ u : Fin d → ℂ, gpsEst n u = α • MixedCloning.Optimal.pure u - β • (1 : Op (Fin d)) := by
      intro u; rfl
    simp only [opIntegral, hg, pointwise]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hS, S_sandwich_apply]
    simp only [hY1, hY0, hX1, hX0, hX2, tensorAppend, opIntegral]
    rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add, integral_mul_const, integral_mul_const, integral_mul_const]
    · exact (hint _ _ _).mul_const _
    · exact (hint _ _ _).mul_const _
    · exact (hint _ _ _).const_mul _
    · exact (((hint _ _ _).mul_const _).add ((hint _ _ _).mul_const _)).const_mul _
    · exact ((hint _ _ _).const_mul _).sub
        ((((hint _ _ _).mul_const _).add ((hint _ _ _).mul_const _)).const_mul _)
    · exact ((hint _ _ _).mul_const _).const_mul _
  -- (E2) the identity-tail term
  have hXn_eq : X0 = D⁻¹ • symProjector (Fin d) n := moment_formula d n (by omega)
  have hE2 : D • Y0 = Z := by
    rw [hY0, hXn_eq, tensorAppend_smul_left, smul_smul, mul_inv_cancel₀ hD0, one_smul]
  -- (E3) the first mixed term
  have h54a := lemma54 d n 1 hn (by omega) le_rfl
  rw [jmUpper_one, Nat.ascFactorial_succ, Nat.ascFactorial_zero, add_zero, mul_one] at h54a
  have hE3 : D • Y1 = (((d : ℂ) + n))⁻¹ • (permAction (a := Fin d) (1 + J1) * Z) := by
    have hX1' : D • X1 = (((d : ℂ) + n))⁻¹ •
        (permAction (a := Fin d) (1 + jm (n + 1) (Fin.last n)) *
          tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) 1))) := by
      rw [← h54a, smul_smul]
      have : ((((d + n : ℕ)) : ℂ))⁻¹ * (D * (((d + n : ℕ)) : ℂ)) = D := by
        have hdn : (((d + n : ℕ)) : ℂ) ≠ 0 := by push_cast; exact hd0
        field_simp
      push_cast at this ⊢
      rw [this]
    rw [hY1, ← tensorAppend_smul_left, hX1', tensorAppend_smul_left]
    congr 1
    have hm := tensorAppend_mul (permAction (a := Fin d) (1 + jm (n + 1) (Fin.last n)))
      (tensorAppend (symProjector (Fin d) n) (1 : Op (Word (Fin d) 1)))
      (1 : Op (Word (Fin d) 1)) (1 : Op (Word (Fin d) 1))
    rw [Matrix.one_mul] at hm
    rw [← hm, embed_jm, tensorAppend_assoc_one]
  -- (E4) the swapped mixed term
  have hSS : S * S = 1 := S_mul_S
  have hSZS : S * Z * S = Z := S_Z_S
  have hSP : ∀ x : MixedTomoReduction.SymAlg (n + 2), S * permAction (a := Fin d) x * S = permAction (τ * x * τ) := by
    intro x
    rw [hS, S_eq_permAction, ← p26_permAction_mul, ← p26_permAction_mul]
  have hE4 : D • (S * Y1 * S) = (((d : ℂ) + n))⁻¹ • (permAction (a := Fin d) (1 + J2 - τ) * Z) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hE3, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc S * (permAction (a := Fin d) (1 + J1) * Z) * S
        = (S * permAction (a := Fin d) (1 + J1) * S) * (S * Z * S) := by
          rw [show (S * permAction (a := Fin d) (1 + J1) * S) * (S * Z * S) =
              S * permAction (a := Fin d) (1 + J1) * (S * S) * Z * S by
                simp only [Matrix.mul_assoc]]
          rw [hSS, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = permAction (a := Fin d) (1 + J2 - τ) * Z := by
          rw [hSP, hSZS, hτ, hJ1, hJ2, conj_jm]
  -- (E5) the top term
  have h54b := lemma54 d n 2 hn (by omega) (by norm_num)
  rw [jmUpper_two] at h54b
  have hasc : ((d + n).ascFactorial 2 : ℂ) = ((d : ℂ) + n) * ((d : ℂ) + n + 1) := by
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
    push_cast; ring
  have hE5 : D • X2 = (((d : ℂ) + n) * ((d : ℂ) + n + 1))⁻¹ •
      (permAction (a := Fin d) ((1 + J2) * (1 + J1)) * Z) := by
    have h' : (D * (((d : ℂ) + n) * ((d : ℂ) + n + 1))) • X2 =
        permAction (a := Fin d) ((1 + J2) * (1 + J1)) * Z := by
      rw [← hasc]; exact h54b
    rw [← h', smul_smul]
    congr 1
    field_simp
  -- (E6) the lower term
  have hE6 : lowerMom (a := Fin d) n = ((((d : ℂ) + n) / (n : ℂ) ^ 2)) • (D • X2) := by
    unfold lowerMom
    rw [smul_smul, hcard]
  -- linear bookkeeping
  have hLadd : ∀ x y : MixedTomoReduction.SymAlg (n + 2), permAction (a := Fin d) (x + y) * Z =
      permAction (a := Fin d) x * Z + permAction (a := Fin d) y * Z := by
    intro x y; rw [permAction_add, Matrix.add_mul]
  have hLsub : ∀ x y : MixedTomoReduction.SymAlg (n + 2), permAction (a := Fin d) (x - y) * Z =
      permAction (a := Fin d) x * Z - permAction (a := Fin d) y * Z := by
    intro x y; rw [p26_permAction_eq, map_sub, ← p26_permAction_eq, ← p26_permAction_eq,
      Matrix.sub_mul]
  have hLsmul : ∀ (c : ℂ) (x : MixedTomoReduction.SymAlg (n + 2)), permAction (a := Fin d) (c • x) * Z =
      c • (permAction (a := Fin d) x * Z) := by
    intro c x; rw [p26_permAction_smul, Matrix.smul_mul]
  have hLone : permAction (a := Fin d) (1 : MixedTomoReduction.SymAlg (n + 2)) * Z = Z := by
    rw [permAction_one, Matrix.one_mul]
  -- the scalar identities
  have hαc : α = ((d : ℂ) + n) / n := by rw [hα, hcard]
  have hc1 : α ^ 2 * (((d : ℂ) + n) * ((d : ℂ) + n + 1))⁻¹ +
      ((d : ℂ) + n) / (n : ℂ) ^ 2 * (((d : ℂ) + n) * ((d : ℂ) + n + 1))⁻¹ = ((n : ℂ) ^ 2)⁻¹ := by
    rw [hαc]; field_simp
  have hc2 : α * β * (((d : ℂ) + n))⁻¹ = ((n : ℂ) ^ 2)⁻¹ := by
    rw [hαc, hβ]; field_simp
  have hc3 : β ^ 2 = ((n : ℂ) ^ 2)⁻¹ := by rw [hβ]; field_simp
  -- the group-algebra identity
  have hK : (1 + J2) * (1 + J1) - ((1 + J1) + (1 + J2 - τ)) + 1 = J2 * J1 + τ := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    abel
  have key : momentOp (a := Fin d) n 2 + lowerMom n =
      ((n : ℂ) ^ 2)⁻¹ • (permAction (a := Fin d) (J2 * J1 + τ) * Z) := by
    rw [hE1, hE6]
    have e1 : D • (α ^ 2 • X2 - (α * β) • (Y1 + S * Y1 * S) + β ^ 2 • Y0) =
        α ^ 2 • (D • X2) - (α * β) • (D • Y1 + D • (S * Y1 * S)) + β ^ 2 • (D • Y0) := by
      simp only [smul_add, smul_sub]
      rw [smul_comm D (α ^ 2) X2, smul_comm D (α * β) Y1, smul_comm D (α * β) (S * Y1 * S),
        smul_comm D (β ^ 2) Y0]
    have hT : permAction (a := Fin d) ((1 + J2) * (1 + J1) - ((1 + J1) + (1 + J2 - τ)) + 1) * Z =
        permAction (a := Fin d) ((1 + J2) * (1 + J1)) * Z -
          (permAction (a := Fin d) (1 + J1) * Z + permAction (a := Fin d) (1 + J2 - τ) * Z) + Z := by
      rw [hLadd ((1 + J2) * (1 + J1) - ((1 + J1) + (1 + J2 - τ))) 1,
        hLsub ((1 + J2) * (1 + J1)) ((1 + J1) + (1 + J2 - τ)), hLadd (1 + J1) (1 + J2 - τ), hLone]
    rw [e1, hE2, hE3, hE4, hE5, ← hK, hT]
    set a := permAction (a := Fin d) ((1 + J2) * (1 + J1)) * Z
    set b := permAction (a := Fin d) (1 + J1) * Z
    set c := permAction (a := Fin d) (1 + J2 - τ) * Z
    set c₂ : ℂ := (((d : ℂ) + n) * ((d : ℂ) + n + 1))⁻¹
    set e : ℂ := (((d : ℂ) + n))⁻¹
    have hfin : α ^ 2 • (c₂ • a) - (α * β) • (e • b + e • c) + β ^ 2 • Z +
        (((d : ℂ) + n) / (n : ℂ) ^ 2) • (c₂ • a) =
        (α ^ 2 * c₂ + ((d : ℂ) + n) / (n : ℂ) ^ 2 * c₂) • a - (α * β * e) • (b + c) + β ^ 2 • Z := by
      module
    rw [hfin, hc1, hc2, hc3]
    module
  rw [← key]
  abel


namespace L58

open L54 L55 L57b L56 MomentFormula

lemma tensorAppend_one2_apply {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) (X : Op (Word a n))
    (z w : Word a n) (u v : Word a 2) :
    tensorAppend X (1 : Op (Word a 2)) (Fin.append z u) (Fin.append w v) =
      X z w * (if u = v then 1 else 0) := by
  simp only [tensorAppend]
  have h1 : (fun t => (Fin.append z u : Word a (n + 2)) (Fin.castAdd 2 t)) = z := by
    funext t; exact Fin.append_left z u t
  have h2 : (fun t => (Fin.append w v : Word a (n + 2)) (Fin.castAdd 2 t)) = w := by
    funext t; exact Fin.append_left w v t
  have h3 : (fun t => (Fin.append z u : Word a (n + 2)) (Fin.natAdd n t)) = u := by
    funext t; exact Fin.append_right z u t
  have h4 : (fun t => (Fin.append w v : Word a (n + 2)) (Fin.natAdd n t)) = v := by
    funext t; exact Fin.append_right w v t
  rw [h1, h2, h3, h4, one_apply]

/-- Case (D): the swap of the two new registers. -/
lemma append_comp_τs {a : Type} (n : ℕ) (z : Word a n) (w : Word a 2) :
    (Fin.append z w : Word a (n + 2)) ∘ τs n = Fin.append z (w ∘ Equiv.swap 0 1) := by
  funext t
  refine Fin.addCases (fun s => ?_) (fun s => ?_) t
  · simp only [Function.comp_apply, τs_castAdd, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]
    fin_cases s
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [show Fin.natAdd n (0 : Fin 2) = Fin.natAdd n 0 from rfl, τs_zero, Fin.append_right]
      simp
    · simp only [Fin.mk_one, Fin.isValue]
      rw [τs_one, Fin.append_right]
      simp

lemma ca_ne_na (n : ℕ) (s : Fin n) (r : Fin 2) :
    (Fin.castAdd 2 s : Fin (n + 2)) ≠ Fin.natAdd n r := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma ca_inj (n : ℕ) (s j : Fin n) :
    (Fin.castAdd 2 s : Fin (n + 2)) = Fin.castAdd 2 j ↔ s = j := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simpa using this
  · intro h; rw [h]

lemma p0_ne_p1 (n : ℕ) : (Fin.natAdd n (0 : Fin 2) : Fin (n + 2)) ≠ Fin.natAdd n 1 := by
  intro h; have := congrArg Fin.val h; simp at this

/-- Case (B): `(j, n+2)(j, n+1)`. -/
lemma append_comp_B {a : Type} (n : ℕ) (z : Word a n) (w : Word a 2) (j : Fin n) :
    (Fin.append z w : Word a (n + 2)) ∘
        ⇑(Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) =
      Fin.append (Function.update z j (w 0)) ![w 1, z j] := by
  funext t
  refine Fin.addCases (fun s => ?_) (fun s => ?_) t
  · simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    by_cases hs : s = j
    · subst hs
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ca_ne_na n s 0).symm (p0_ne_p1 n),
        Fin.append_right, Fin.append_left, Function.update_self]
    · have h1 : (Fin.castAdd 2 s : Fin (n + 2)) ≠ Fin.castAdd 2 j := fun h => hs ((ca_inj n s j).mp h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 (ca_ne_na n s 0),
        Equiv.swap_apply_of_ne_of_ne h1 (ca_ne_na n s 1), Fin.append_left, Fin.append_left,
        Function.update_of_ne hs]
  · simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    fin_cases s
    · show (Fin.append z w : Word a (n + 2)) ((Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 1))
          ((Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) (Fin.natAdd n 0))) = _
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left, Fin.append_right, Fin.append_right]
      rfl
    · show (Fin.append z w : Word a (n + 2)) ((Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 1))
          ((Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) (Fin.natAdd n 1))) = _
      rw [Equiv.swap_apply_of_ne_of_ne (ca_ne_na n j 1).symm (p0_ne_p1 n).symm,
        Equiv.swap_apply_right, Fin.append_left, Fin.append_right]
      rfl

/-- Case (C): `(n+1, n+2)(j, n+1)`. -/
lemma append_comp_C {a : Type} (n : ℕ) (z : Word a n) (w : Word a 2) (j : Fin n) :
    (Fin.append z w : Word a (n + 2)) ∘
        ⇑(Equiv.swap (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) *
          Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) =
      Fin.append (Function.update z j (w 1)) ![z j, w 0] := by
  funext t
  refine Fin.addCases (fun s => ?_) (fun s => ?_) t
  · simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    by_cases hs : s = j
    · subst hs
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Fin.append_right, Fin.append_left,
        Function.update_self]
    · have h1 : (Fin.castAdd 2 s : Fin (n + 2)) ≠ Fin.castAdd 2 j := fun h => hs ((ca_inj n s j).mp h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 (ca_ne_na n s 0),
        Equiv.swap_apply_of_ne_of_ne (ca_ne_na n s 0) (ca_ne_na n s 1), Fin.append_left,
        Fin.append_left, Function.update_of_ne hs]
  · simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    fin_cases s
    · show (Fin.append z w : Word a (n + 2)) ((Equiv.swap (Fin.natAdd n 0) (Fin.natAdd n 1))
          ((Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) (Fin.natAdd n 0))) = _
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ca_ne_na n j 0) (ca_ne_na n j 1),
        Fin.append_left, Fin.append_right]
      rfl
    · show (Fin.append z w : Word a (n + 2)) ((Equiv.swap (Fin.natAdd n 0) (Fin.natAdd n 1))
          ((Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) (Fin.natAdd n 1))) = _
      rw [Equiv.swap_apply_of_ne_of_ne (ca_ne_na n j 1).symm (p0_ne_p1 n).symm,
        Equiv.swap_apply_right, Fin.append_right, Fin.append_right]
      rfl

/-- Case (A): `(i, n+2)(j, n+1)` with `i ≠ j`. -/
lemma append_comp_A {a : Type} (n : ℕ) (z : Word a n) (w : Word a 2) (i j : Fin n) (hij : i ≠ j) :
    (Fin.append z w : Word a (n + 2)) ∘
        ⇑(Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) =
      Fin.append (Function.update (Function.update z j (w 0)) i (w 1)) ![z j, z i] := by
  have hij' : (Fin.castAdd 2 i : Fin (n + 2)) ≠ Fin.castAdd 2 j := fun h => hij ((ca_inj n i j).mp h)
  funext t
  refine Fin.addCases (fun s => ?_) (fun s => ?_) t
  · simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    by_cases hs : s = j
    · subst hs
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ca_ne_na n i 0).symm (p0_ne_p1 n),
        Fin.append_right, Fin.append_left, Function.update_of_ne (Ne.symm hij), Function.update_self]
    · by_cases hsi : s = i
      · subst hsi
        rw [Equiv.swap_apply_of_ne_of_ne hij' (ca_ne_na n s 0), Equiv.swap_apply_left,
          Fin.append_right, Fin.append_left, Function.update_self]
      · have h1 : (Fin.castAdd 2 s : Fin (n + 2)) ≠ Fin.castAdd 2 j := fun h => hs ((ca_inj n s j).mp h)
        have h2 : (Fin.castAdd 2 s : Fin (n + 2)) ≠ Fin.castAdd 2 i := fun h => hsi ((ca_inj n s i).mp h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 (ca_ne_na n s 0),
          Equiv.swap_apply_of_ne_of_ne h2 (ca_ne_na n s 1), Fin.append_left, Fin.append_left,
          Function.update_of_ne hsi, Function.update_of_ne hs]
  · simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    fin_cases s
    · show (Fin.append z w : Word a (n + 2)) ((Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd n 1))
          ((Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) (Fin.natAdd n 0))) = _
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hij') (ca_ne_na n j 1),
        Fin.append_left, Fin.append_right]
      rfl
    · show (Fin.append z w : Word a (n + 2)) ((Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd n 1))
          ((Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) (Fin.natAdd n 1))) = _
      rw [Equiv.swap_apply_of_ne_of_ne (ca_ne_na n j 1).symm (p0_ne_p1 n).symm,
        Equiv.swap_apply_right, Fin.append_left, Fin.append_right]
      rfl

lemma vec2_eq_iff {a : Type} (p q : a) (v : Word a 2) : (![p, q] : Word a 2) = v ↔ p = v 0 ∧ q = v 1 := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨h0, h1⟩; funext t; fin_cases t <;> simp [h0, h1]

lemma caseB {d n : ℕ} (hn : 1 ≤ n) (ψ : Op (Word (Fin d) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Fin d) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (j : Fin n) (w w' : Word (Fin d) 2) :
    traceFirst n 2 (permMatrix (a := Fin d) (n + 2)
        (Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        tensorAppend ψ (1 : Op (Word (Fin d) 2))) w w' =
      (if w 1 = w' 0 then 1 else 0) * marginal1 ψ (w 0) (w' 1) := by
  unfold traceFirst
  rw [← L57.site_marginal hn ψ hinv j (w 0) (w' 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [L57.perm_mul_apply, append_comp_B, tensorAppend_one2_apply]
  by_cases h1 : w 1 = w' 0
  · by_cases h2 : z j = w' 1
    · rw [if_pos ((vec2_eq_iff _ _ _).mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 ((vec2_eq_iff _ _ _).mp h).2), if_neg h2]; ring
  · rw [if_neg (fun h => h1 ((vec2_eq_iff _ _ _).mp h).1), if_neg h1]; ring

lemma caseC {d n : ℕ} (hn : 1 ≤ n) (ψ : Op (Word (Fin d) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Fin d) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (j : Fin n) (w w' : Word (Fin d) 2) :
    traceFirst n 2 (permMatrix (a := Fin d) (n + 2)
        (Equiv.swap (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) *
          Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        tensorAppend ψ (1 : Op (Word (Fin d) 2))) w w' =
      (if w 0 = w' 1 then 1 else 0) * marginal1 ψ (w 1) (w' 0) := by
  unfold traceFirst
  rw [← L57.site_marginal hn ψ hinv j (w 1) (w' 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [L57.perm_mul_apply, append_comp_C, tensorAppend_one2_apply]
  by_cases h1 : w 0 = w' 1
  · by_cases h2 : z j = w' 0
    · rw [if_pos ((vec2_eq_iff _ _ _).mpr ⟨h2, h1⟩), if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 ((vec2_eq_iff _ _ _).mp h).1), if_neg h2]; ring
  · rw [if_neg (fun h => h1 ((vec2_eq_iff _ _ _).mp h).2), if_neg h1]; ring

lemma caseD {d n : ℕ} (ψ : Op (Word (Fin d) n)) (w w' : Word (Fin d) 2) :
    traceFirst n 2 (permMatrix (a := Fin d) (n + 2) (τs n) *
        tensorAppend ψ (1 : Op (Word (Fin d) 2))) w w' = ψ.trace * swapOp (Fin d) w w' := by
  unfold traceFirst swapOp
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [L57.perm_mul_apply, append_comp_τs, tensorAppend_one2_apply, L57.permMatrix_apply']
  rfl

/-- The marginal of a symmetric state on two distinct sites is the first-two-sites marginal. -/
lemma two_site {a : Type} [Fintype a] [DecidableEq a] {n : ℕ} (ψ : Op (Word a n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word a n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (i j : Fin n) (hij : i ≠ j) (w w' : Word a 2) :
    ∑ z : Word a n, (if z j = w' 0 ∧ z i = w' 1 then
        ψ (Function.update (Function.update z j (w 0)) i (w 1)) z else 0) = marginal 2 ψ w w' := by
  have hn2 : 2 ≤ n := by
    by_contra h
    push Not at h
    apply hij
    ext
    have := i.isLt; have := j.isLt
    omega
  set o0 : Fin n := ⟨0, by omega⟩ with ho0
  set o1 : Fin n := ⟨1, by omega⟩ with ho1
  have h01 : o0 ≠ o1 := by intro h; have := congrArg Fin.val h; simp [ho0, ho1] at this
  set i' := Equiv.swap o0 j i with hi'
  have hi'0 : i' ≠ o0 := by
    intro h
    apply hij
    have := congrArg (Equiv.swap o0 j) h
    rw [hi', Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact this
  set σ : Equiv.Perm (Fin n) := Equiv.swap o0 j * Equiv.swap o1 i' with hσ
  have hσ0 : σ o0 = j := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hi'0.symm, Equiv.swap_apply_left]
  have hσ1 : σ o1 = i := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hi', Equiv.swap_apply_self]
  -- move the two sites to the front
  have hstep : ∑ z : Word a n, (if z j = w' 0 ∧ z i = w' 1 then
        ψ (Function.update (Function.update z j (w 0)) i (w 1)) z else 0) =
      ∑ z : Word a n, (if z o0 = w' 0 ∧ z o1 = w' 1 then
        ψ (Function.update (Function.update z o0 (w 0)) o1 (w 1)) z else 0) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl a)) _ _ (fun z => ?_)
    have hz : (Equiv.arrowCongr σ.symm (Equiv.refl a)) z = z ∘ σ := by
      funext t; simp [Equiv.arrowCongr_apply]
    rw [hz]
    simp only [Function.comp_apply, hσ0, hσ1]
    by_cases hc : z j = w' 0 ∧ z i = w' 1
    · rw [if_pos hc, if_pos hc]
      have h2 : Function.update (Function.update (z ∘ σ) o0 (w 0)) o1 (w 1) =
          (Function.update (Function.update z j (w 0)) i (w 1)) ∘ σ := by
        rw [Function.update_comp_equiv, Function.update_comp_equiv]
        congr 1
        · congr 1
          rw [← hσ0, Equiv.symm_apply_apply]
        · rw [← hσ1, Equiv.symm_apply_apply]
      rw [h2]
      exact (hinv σ _ _).symm
    · rw [if_neg hc, if_neg hc]
  rw [hstep]
  unfold marginal
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun y => joinAt 2 w' y)
    (fun z => fun s : Fin (n - 2) => z ⟨s.val + 2, by have := s.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro y _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [joinAt, ho0, ho1]
  · intro z _
    exact Finset.mem_univ _
  · intro y _
    funext s
    simp [joinAt]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext t
    simp only [joinAt]
    split_ifs with ht
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h0 | h1
      · have e : (⟨t.val, ht⟩ : Fin 2) = 0 := by ext; simp; omega
        rw [e, show t = o0 by ext; simp [ho0]; omega, hz.1]
      · have e : (⟨t.val, ht⟩ : Fin 2) = 1 := by ext; simp; omega
        rw [e, show t = o1 by ext; simp [ho1]; omega, hz.2]
    · congr 1
      ext
      simp
      omega
  · intro y _
    congr 1
    funext t
    simp only [joinAt, Function.update_apply]
    by_cases ht1 : t = o1
    · subst ht1
      simp [ho1]
    · rw [if_neg ht1]
      by_cases ht0 : t = o0
      · subst ht0
        simp [ho0]
      · rw [if_neg ht0]
        have : ¬ t.val < 2 := by
          intro h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h0 | h1
          · apply ht0; ext; simp [ho0]; omega
          · apply ht1; ext; simp [ho1]; omega
        rw [dif_neg this, dif_neg this]

lemma caseA {d n : ℕ} (ψ : Op (Word (Fin d) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Fin d) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (i j : Fin n) (hij : i ≠ j) (w w' : Word (Fin d) 2) :
    traceFirst n 2 (permMatrix (a := Fin d) (n + 2)
        (Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        tensorAppend ψ (1 : Op (Word (Fin d) 2))) w w' = marginal 2 ψ w w' := by
  unfold traceFirst
  rw [← two_site ψ hinv i j hij w w']
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [L57.perm_mul_apply, append_comp_A n z w i j hij, tensorAppend_one2_apply]
  by_cases hc : z j = w' 0 ∧ z i = w' 1
  · rw [if_pos ((vec2_eq_iff _ _ _).mpr hc), if_pos hc, mul_one]
  · rw [if_neg (fun h => hc ((vec2_eq_iff _ _ _).mp h)), if_neg hc, mul_zero]

lemma jm_last_split (n : ℕ) :
    jm (n + 2) (Fin.last (n + 1)) =
      ∑ i : Fin n, transp (Fin.castAdd 2 i) (Fin.natAdd n (1 : Fin 2)) +
        transp (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) := by
  unfold jm
  rw [sum_filter_lt_last (n + 1) (fun j => transp j (Fin.last (n + 1))), Fin.sum_univ_castSucc]
  rfl

lemma jm_mid_split (n : ℕ) :
    jm (n + 2) (⟨n, by omega⟩ : Fin (n + 2)) =
      ∑ j : Fin n, transp (Fin.castAdd 2 j) (Fin.natAdd n (0 : Fin 2)) := by
  unfold jm
  rw [sum_filter_lt_mid n (fun j => transp j ⟨n, by omega⟩)]
  rfl

lemma permAction_tt {a : Type} [Fintype a] [DecidableEq a] {m : ℕ} (x y u v : Fin m) :
    permAction (a := a) (transp x y * transp u v) = permMatrix m (Equiv.swap x y * Equiv.swap u v) := by
  unfold transp
  rw [perm_mul_perm, permAction_perm]

lemma traceFirst_add {a : Type} [Fintype a] {n k : ℕ} (X Y : Op (Word a (n + k))) :
    traceFirst n k (X + Y) = traceFirst n k X + traceFirst n k Y := by
  ext i j; simp only [traceFirst, Matrix.add_apply, Finset.sum_add_distrib]

lemma traceFirst_sum {a : Type} [Fintype a] {n k : ℕ} {ι : Type} (s : Finset ι)
    (X : ι → Op (Word a (n + k))) :
    traceFirst n k (∑ i ∈ s, X i) = ∑ i ∈ s, traceFirst n k (X i) := by
  ext i j; simp only [traceFirst, Matrix.sum_apply]; rw [Finset.sum_comm]

lemma trace_JJ {d n : ℕ} (hn : 1 ≤ n) (ψ : Op (Word (Fin d) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Fin d) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (w w' : Word (Fin d) 2) :
    traceFirst n 2 (permAction (a := Fin d) (jm (n + 2) (Fin.last (n + 1)) * jm (n + 2) ⟨n, by omega⟩ +
        transp ⟨n, by omega⟩ (Fin.last (n + 1))) * tensorAppend ψ (1 : Op (Word (Fin d) 2))) w w' =
      ((n : ℂ) * ((n : ℂ) - 1)) * marginal 2 ψ w w' +
        (n : ℂ) * ((if w 1 = w' 0 then 1 else 0) * marginal1 ψ (w 0) (w' 1)) +
        (n : ℂ) * ((if w 0 = w' 1 then 1 else 0) * marginal1 ψ (w 1) (w' 0)) +
        ψ.trace * swapOp (Fin d) w w' := by
  set M := tensorAppend ψ (1 : Op (Word (Fin d) 2)) with hM
  have hτ : transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) =
      transp (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) := rfl
  rw [jm_last_split, jm_mid_split, hτ, add_mul, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [p26_permAction_eq, map_add, map_add, map_sum, map_sum]
  simp only [map_sum]
  simp only [← p26_permAction_eq, permAction_tt]
  rw [transp, permAction_perm]
  simp only [Matrix.add_mul, Finset.sum_mul, traceFirst_add, traceFirst_sum, Matrix.add_apply,
    Matrix.sum_apply]
  -- evaluate the four cases
  have hB : ∀ j : Fin n, traceFirst n 2 (permMatrix (a := Fin d) (n + 2)
      (Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        M) w w' = (if w 1 = w' 0 then 1 else 0) * marginal1 ψ (w 0) (w' 1) :=
    fun j => caseB hn ψ hinv j w w'
  have hA : ∀ i j : Fin n, i ≠ j → traceFirst n 2 (permMatrix (a := Fin d) (n + 2)
      (Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        M) w w' = marginal 2 ψ w w' := fun i j hij => caseA ψ hinv i j hij w w'
  have hC : ∀ j : Fin n, traceFirst n 2 (permMatrix (a := Fin d) (n + 2)
      (Equiv.swap (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) *
        Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) * M) w w' =
      (if w 0 = w' 1 then 1 else 0) * marginal1 ψ (w 1) (w' 0) := fun j => caseC hn ψ hinv j w w'
  have hD : traceFirst n 2 (permMatrix (a := Fin d) (n + 2) (τs n) * M) w w' =
      ψ.trace * swapOp (Fin d) w w' := caseD ψ w w'
  have hrow : ∀ i : Fin n, ∑ j : Fin n, traceFirst n 2 (permMatrix (a := Fin d) (n + 2)
      (Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        M) w w' = (if w 1 = w' 0 then 1 else 0) * marginal1 ψ (w 0) (w' 1) +
          ((n : ℂ) - 1) * marginal 2 ψ w w' := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hB i]
    congr 1
    rw [Finset.sum_congr rfl (fun j hj => hA i j (Ne.symm (Finset.ne_of_mem_erase hj))),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]
    simp
  simp only [hrow, hC]
  rw [show permMatrix (a := Fin d) (n + 2) (Equiv.swap (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)))
      = permMatrix (n + 2) (τs n) from rfl, hD]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- A swap-symmetric operator whose realignment is a positive semidefinite Gram matrix is a sum of
Hermitian squares. -/
lemma sos_of_gram {d : ℕ} (L : Op (Word (Fin d) 2))
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hG : G.PosSemidef)
    (hLG : ∀ w w' : Word (Fin d) 2, L w w' = G (w 0, w' 0) (w' 1, w 1))
    (hsym : ∀ w w' : Word (Fin d) 2, L w w' = L (w ∘ Equiv.swap 0 1) (w' ∘ Equiv.swap 0 1)) :
    L ∈ SoS (Fin d) := by
  classical
  have hH := hG.1
  set U := hH.eigenvectorUnitary with hU
  set lam := hH.eigenvalues with hlam
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => hG.eigenvalues_nonneg k
  have hspec : ∀ p q, G p q = ∑ k, (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) p k *
      ((lam k : ℝ) : ℂ) * star ((U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) q k) := by
    intro p q
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, Matrix.star_apply]
    rfl
  set Y : Fin (d * d) → Op (Fin d) := fun t a b =>
    ((Real.sqrt (lam (finProdFinEquiv.symm t)) : ℝ) : ℂ) *
      (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a, b) (finProdFinEquiv.symm t) with hY
  have hG' : ∀ p q, G p q = ∑ t : Fin (d * d), Y t p.1 p.2 * star (Y t q.1 q.2) := by
    intro p q
    rw [hspec, ← (finProdFinEquiv (m := d) (n := d)).symm.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hY, Prod.mk.eta, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (lam (finProdFinEquiv.symm t)) : ℝ) : ℂ) *
        ((Real.sqrt (lam (finProdFinEquiv.symm t)) : ℝ) : ℂ) = ((lam (finProdFinEquiv.symm t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 _)]
    rw [← hsq]
    ring
  have hL1 : ∀ w w' : Word (Fin d) 2, L w w' = ∑ t, tensor2 (Y t) (Y t)ᴴ w w' := by
    intro w w'
    rw [hLG, hG']
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [tensor2, conjTranspose_apply]
  have hL2 : ∀ w w' : Word (Fin d) 2, L w w' = ∑ t, tensor2 (Y t)ᴴ (Y t) w w' := by
    intro w w'
    rw [hsym, hL1]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [tensor2, conjTranspose_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
  set A : Fin (d * d) → Op (Fin d) := fun t => ((1 : ℂ) / 2) • (Y t + (Y t)ᴴ) with hA
  set B : Fin (d * d) → Op (Fin d) := fun t => (-(Complex.I / 2)) • (Y t - (Y t)ᴴ) with hB
  have hAh : ∀ t, (A t).IsHermitian := by
    intro t
    show (((1 : ℂ) / 2) • (Y t + (Y t)ᴴ))ᴴ = ((1 : ℂ) / 2) • (Y t + (Y t)ᴴ)
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  have hBh : ∀ t, (B t).IsHermitian := by
    intro t
    show ((-(Complex.I / 2)) • (Y t - (Y t)ᴴ))ᴴ = (-(Complex.I / 2)) • (Y t - (Y t)ᴴ)
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have : star (-(Complex.I / 2)) = -(-(Complex.I / 2)) := by
      rw [Complex.star_def, map_neg, map_div₀, Complex.conj_I, neg_neg, map_ofNat]
      ring
    rw [this, neg_smul, ← smul_neg, neg_sub]
  have hAB : ∀ t w w', tensor2 (Y t) (Y t)ᴴ w w' + tensor2 (Y t)ᴴ (Y t) w w' =
      2 * (tensor2 (A t) (A t) w w' + tensor2 (B t) (B t) w w') := by
    intro t w w'
    simp only [tensor2, hA, hB, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(1 : ℂ) / 2 * (Y t (w 0) (w' 0) - (Y t)ᴴ (w 0) (w' 0)) *
      (Y t (w 1) (w' 1) - (Y t)ᴴ (w 1) (w' 1))) * hI
  have hL : ∀ w w' : Word (Fin d) 2, L w w' =
      ∑ t, (tensor2 (A t) (A t) w w' + tensor2 (B t) (B t) w w') := by
    intro w w'
    have h2 : (2 : ℂ) * L w w' = ∑ t, 2 * (tensor2 (A t) (A t) w w' + tensor2 (B t) (B t) w w') := by
      rw [two_mul]
      nth_rewrite 1 [hL1]
      rw [hL2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => hAB t w w'
    rw [← Finset.mul_sum] at h2
    exact mul_left_cancel₀ two_ne_zero h2
  refine ⟨d * d + d * d, fun _ => 1, Fin.append A B, fun t => ⟨zero_le_one, ?_⟩, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) t
    · rw [Fin.append_left]; exact hAh s
    · rw [Fin.append_right]; exact hBh s
  · ext w w'
    rw [hL, Matrix.sum_apply, Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.append_left, Fin.append_right, Complex.ofReal_one, one_smul]

lemma nonneg_integral_complex {X : Type} [MeasurableSpace X] (μ : Measure X) (g : X → ℂ)
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ ∫ x, g x ∂μ := by
  have hre : ∀ x, g x = ((g x).re : ℂ) := by
    intro x
    have h := hg x
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact (Complex.nonneg_iff.mp h).2.symm
  have : (fun x => g x) = fun x => (((g x).re : ℝ) : ℂ) := funext hre
  rw [this, integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun x => (Complex.nonneg_iff.mp (hg x)).1)

lemma trace_tP_nonneg {d n : ℕ} (ψ : Op (Word (Fin d) n)) (hψ : ψ.PosSemidef) (u : Fin d → ℂ) :
    0 ≤ (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace := by
  set v : Word (Fin d) n → ℂ := fun i => ∏ t, u (i t) with hv
  have h1 : (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace = star v ⬝ᵥ (ψ *ᵥ v) := by
    simp only [Matrix.trace, Matrix.diag, mul_apply, tP_pure_apply, dotProduct, mulVec, hv,
      Pi.star_apply, Complex.star_def, map_prod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1]
  exact hψ.dotProduct_mulVec_nonneg v

lemma pure_herm {d : ℕ} (u : Fin d → ℂ) (a b : Fin d) :
    star (MixedCloning.Optimal.pure u b a) = MixedCloning.Optimal.pure u a b := by
  simp only [MixedCloning.Optimal.pure, star_mul', Complex.star_def, Complex.conj_conj]
  ring

lemma pointwise_lower {d n : ℕ} (ψ : Op (Word (Fin d) n)) (P : Op (Fin d)) (w w' : Word (Fin d) 2) :
    ∑ z : Word (Fin d) n, ∑ v : Word (Fin d) (n + 2),
      tensorPower (n + 2) P (Fin.append z w) v * tensorAppend ψ (1 : Op (Word (Fin d) 2)) v (Fin.append z w') =
      (tensorPower n P * ψ).trace * (P (w 0) (w' 0) * P (w 1) (w' 1)) := by
  have hsplit : ∀ z : Word (Fin d) n, ∑ v : Word (Fin d) (n + 2),
      tensorPower (n + 2) P (Fin.append z w) v * tensorAppend ψ (1 : Op (Word (Fin d) 2)) v (Fin.append z w') =
      ∑ v₁ : Word (Fin d) n, tensorPower n P z v₁ * ψ v₁ z * (P (w 0) (w' 0) * P (w 1) (w' 1)) := by
    intro z
    rw [← (p53_split (Fin d) n 2).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    simp only [p53_split, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_eq_single w']
    · rw [tensorAppend_one2_apply, if_pos rfl, mul_one]
      simp only [tensorPower]
      rw [Fin.prod_univ_add, Fin.prod_univ_two]
      simp only [Fin.append_left, Fin.append_right]
      ring
    · intro v₂ _ hv
      rw [tensorAppend_one2_apply, if_neg hv, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hsplit, ← Finset.sum_mul]
  congr 1

lemma contF {d n : ℕ} (ψ : Op (Word (Fin d) n)) :
    Continuous fun u : Fin d → ℂ => (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace := by
  simp only [Matrix.trace, Matrix.diag, mul_apply]
  unfold tensorPower MixedCloning.Optimal.pure
  fun_prop

lemma contPure {d : ℕ} (a b : Fin d) :
    Continuous fun u : Fin d → ℂ => MixedCloning.Optimal.pure u a b := by
  unfold MixedCloning.Optimal.pure
  fun_prop

/-- `Lower_mom` traced against a symmetric state lies in `SoS(d)`. -/
lemma lower_sos {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (ψ : Op (Word (Fin d) n)) (hψ : ψ.PosSemidef) :
    traceFirst n 2 (lowerMom (a := Fin d) n * tensorAppend ψ (1 : Op (Word (Fin d) 2))) ∈ SoS (Fin d) := by
  set μ := uniformPure (Fin d) with hμ
  set c : ℂ := (((Fintype.card (Fin d) : ℂ) + n) / (n : ℂ) ^ 2) * (symDim (Fin d) n : ℂ) with hc
  set f : (Fin d → ℂ) → ℂ := fun u => (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace with hf
  have hf0 : ∀ u, 0 ≤ f u := fun u => trace_tP_nonneg ψ hψ u
  have hfs : ∀ u, star (f u) = f u := by
    intro u
    have h := hf0 u
    apply Complex.ext
    · simp
    · simp only [Complex.star_def, Complex.conj_im]
      have := (Complex.nonneg_iff.mp h).2
      rw [← this]; simp
  have hc0 : 0 ≤ c := by
    rw [hc]
    have : (0 : ℝ) ≤ (((Fintype.card (Fin d) : ℝ) + n) / (n : ℝ) ^ 2) * (symDim (Fin d) n : ℝ) := by
      positivity
    have e : c = (((((Fintype.card (Fin d) : ℝ) + n) / (n : ℝ) ^ 2) * (symDim (Fin d) n : ℝ) : ℝ) : ℂ) := by
      rw [hc]; push_cast; ring
    rw [← hc, e]
    exact Complex.zero_le_real.mpr this
  have hcs : star c = c := by
    rw [hc]; simp [Complex.ext_iff]
  have hint : ∀ (a b e g : Fin d), Integrable (fun u => f u *
      (MixedCloning.Optimal.pure u a b * star (MixedCloning.Optimal.pure u e g))) μ := by
    intro a b e g
    apply p53_integrable
    have h1 := contF ψ
    have h2 := contPure a b
    have h3 := (contPure (d := d) e g).star
    exact h1.mul (h2.mul h3)
  -- the entries of the traced lower term
  have happly : ∀ w w' : Word (Fin d) 2,
      traceFirst n 2 (lowerMom (a := Fin d) n * tensorAppend ψ (1 : Op (Word (Fin d) 2))) w w' =
        c * ∫ u, f u * (MixedCloning.Optimal.pure u (w 0) (w' 0) *
          MixedCloning.Optimal.pure u (w 1) (w' 1)) ∂μ := by
    intro w w'
    unfold lowerMom
    rw [Matrix.smul_mul]
    simp only [traceFirst, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← hc]
    congr 1
    simp only [mul_apply, opIntegral]
    have hexch : ∀ z : Word (Fin d) n, ∑ v : Word (Fin d) (n + 2),
        (∫ u, tensorPower (n + 2) (MixedCloning.Optimal.pure u) (Fin.append z w) v ∂uniformPure (Fin d)) *
          tensorAppend ψ (1 : Op (Word (Fin d) 2)) v (Fin.append z w') =
        ∫ u, ∑ v : Word (Fin d) (n + 2), tensorPower (n + 2) (MixedCloning.Optimal.pure u) (Fin.append z w) v *
          tensorAppend ψ (1 : Op (Word (Fin d) 2)) v (Fin.append z w') ∂uniformPure (Fin d) := by
      intro z
      rw [integral_finsetSum _ (fun v _ => (p53_integrable d _ (contP d (n + 2) _ _)).mul_const _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_mul_const]
    simp only [hexch]
    rw [← integral_finsetSum _ (fun z _ => integrable_finsetSum _
      (fun v _ => (p53_integrable d _ (contP d (n + 2) _ _)).mul_const _))]
    congr 1
    funext u
    rw [pointwise_lower]
  set G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun p q =>
    c * ∫ u, f u * (MixedCloning.Optimal.pure u p.1 p.2 * star (MixedCloning.Optimal.pure u q.1 q.2)) ∂μ
    with hG
  apply sos_of_gram _ G
  · -- positive semidefinite
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext p q
      rw [conjTranspose_apply]
      simp only [hG]
      rw [star_mul', hcs, RCLike.star_def, ← integral_conj]
      congr 1
      congr 1
      funext u
      rw [map_mul, map_mul, ← RCLike.star_def, hfs, star_star]
      ring
    · intro x
      have hexpand : star x ⬝ᵥ (G *ᵥ x) = c * ∫ u, f u *
          ((∑ p, star (x p) * MixedCloning.Optimal.pure u p.1 p.2) *
            star (∑ p, star (x p) * MixedCloning.Optimal.pure u p.1 p.2)) ∂μ := by
        simp only [dotProduct, mulVec, hG, Pi.star_apply]

        have : ∀ p, star (x p) * ∑ q, c * (∫ u, f u * (MixedCloning.Optimal.pure u p.1 p.2 *
            star (MixedCloning.Optimal.pure u q.1 q.2)) ∂μ) * x q =
            c * ∫ u, ∑ q, star (x p) * (f u * (MixedCloning.Optimal.pure u p.1 p.2 *
              star (MixedCloning.Optimal.pure u q.1 q.2))) * x q ∂μ := by
          intro p
          rw [integral_finsetSum _ (fun q _ => ((hint _ _ _ _).const_mul _).mul_const _),
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [integral_mul_const, integral_const_mul]
          ring
        simp only [this, ← Finset.mul_sum]
        congr 1
        rw [← integral_finsetSum _ (fun p _ => integrable_finsetSum _
          (fun q _ => ((hint _ _ _ _).const_mul _).mul_const _))]
        congr 1
        funext u
        rw [star_sum, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [star_mul', star_star]
        ring
      rw [hexpand]
      apply mul_nonneg hc0
      apply nonneg_integral_complex
      intro u
      apply mul_nonneg (hf0 u)
      rw [RCLike.star_def, Complex.mul_conj]
      exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
  · -- realignment
    intro w w'
    rw [happly, hG]
    congr 1
    congr 1
    funext u
    rw [pure_herm]
  · -- swap symmetry
    intro w w'
    rw [happly, happly]
    congr 1
    congr 1
    funext u
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring

lemma t2_swap_left {d : ℕ} (A : Op (Fin d)) (w w' : Word (Fin d) 2) :
    (tensor2 A (1 : Op (Fin d)) * swapOp (Fin d)) w w' =
      (if w 1 = w' 0 then 1 else 0) * A (w 0) (w' 1) := by
  unfold swapOp
  rw [L57.mul_perm_apply']
  simp only [tensor2, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, one_apply]
  ring

lemma t2_swap_right {d : ℕ} (A : Op (Fin d)) (w w' : Word (Fin d) 2) :
    (tensor2 (1 : Op (Fin d)) A * swapOp (Fin d)) w w' =
      (if w 0 = w' 1 then 1 else 0) * A (w 1) (w' 0) := by
  unfold swapOp
  rw [L57.mul_perm_apply']
  simp only [tensor2, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, one_apply]

end L58

open L54 L55 L57b L56 L58 MomentFormula in
/-- Lemma 5.8 (p. 34): the second moment of `σ̂_v` on a symmetric state, remainder in `SoS(d)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (ψ : Op (Word (Fin d) n))
    (hψ : IsSymState n ψ) :
    ∃ Lower ∈ SoS (Fin d),
      hayashiMean n ψ (fun v => tensor2 (gpsEst n v) (gpsEst n v)) =
        (((n : ℂ) - 1) / n) • marginal 2 ψ +
          ((n : ℂ)⁻¹) • ((tensor2 (marginal1 ψ) 1 + tensor2 1 (marginal1 ψ)) * swapOp (Fin d)) +
          (((n : ℂ) ^ 2)⁻¹) • swapOp (Fin d) - Lower := by
  obtain ⟨hdens, hsym⟩ := hψ
  have hH : ψᴴ = ψ := hdens.1.isHermitian.eq
  have hP : ∀ σ : Equiv.Perm (Fin n), permMatrix n σ * ψ = ψ := by
    intro σ
    rw [← hsym, ← Matrix.mul_assoc, WTB.wtb_perm_mul_symProjector]
  have hinv := L57.sym_invariant ψ hP hH
  refine ⟨traceFirst n 2 (lowerMom (a := Fin d) n * tensorAppend ψ (1 : Op (Word (Fin d) 2))),
    lower_sos hd hn ψ hdens.1, ?_⟩
  have h53 := MixedTomoReduction.proposition_5_3 d n 2 hd hn (by norm_num) ψ ⟨hdens, hsym⟩
  rw [lemma56 d n hn hd] at h53
  have hT2 : (fun v : Fin d → ℂ => tensor2 (gpsEst n v) (gpsEst n v)) =
      fun v : Fin d → ℂ => tensorPower 2 (gpsEst n v) := by
    funext v
    ext i j
    simp [tensor2, tensorPower, Fin.prod_univ_two]
  rw [hT2, h53]
  set M := tensorAppend ψ (1 : Op (Word (Fin d) 2)) with hM
  set Z := tensorAppend (n := n) (k := 2) (symProjector (Fin d) n) (1 : Op (Word (Fin d) 2)) with hZ
  have hZM : Z * M = M := by
    rw [hZ, hM, tensorAppend_mul, hsym, Matrix.one_mul]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hZM]
  have htf_sub : ∀ X Y : Op (Word (Fin d) (n + 2)),
      traceFirst n 2 (X - Y) = traceFirst n 2 X - traceFirst n 2 Y := by
    intro X Y; ext i j; simp only [traceFirst, Matrix.sub_apply, Finset.sum_sub_distrib]
  have htf_smul : ∀ (c : ℂ) (X : Op (Word (Fin d) (n + 2))),
      traceFirst n 2 (c • X) = c • traceFirst n 2 X := by
    intro c X; ext i j; simp only [traceFirst, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [htf_sub, htf_smul]
  congr 1
  ext w w'
  rw [Matrix.smul_apply, smul_eq_mul, trace_JJ hn ψ hinv w w', hdens.2]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_mul, t2_swap_left,
    t2_swap_right]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp
  ring

