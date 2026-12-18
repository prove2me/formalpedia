-- Prove2me | solution 1 for MixedTomoReduction.proposition_1_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:00:30.857672+00:00
-- url     : https://prove2.me/submissions/6eb87d3b-d617-40a4-be23-96935ba78bfd

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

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


namespace P14

lemma integrable_up {d : ℕ} (g : (Fin d → ℂ) → ℂ) (hg : Continuous g) :
    Integrable g (uniformPure (Fin d)) := by
  unfold uniformPure
  split_ifs with h
  · rw [integrable_map_measure hg.aestronglyMeasurable (continuous_orbit _ _).aemeasurable]
    exact (hg.comp (continuous_orbit _ _)).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  · exact integrable_zero_measure

lemma unit_sum {d : ℕ} (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    ∑ k, φ k * star (φ k) = 1 := by
  have h : ∑ k, ((‖φ k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]; unfold IsUnitVec at hφ; rw [hφ]; simp
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma tP_pure_eq {d n : ℕ} (φ : Fin d → ℂ) (p q : Word (Fin d) n) :
    tensorPower n (MixedCloning.Optimal.pure φ) p q = ∏ t, (φ (p t) * star (φ (q t))) := by
  simp only [tensorPower, MixedCloning.Optimal.pure, RCLike.star_def]

lemma perm_mul_apply {d n : ℕ} (π : Equiv.Perm (Fin n)) (M : Op (Word (Fin d) n))
    (x y : Word (Fin d) n) : (permMatrix (a := Fin d) n π * M) x y = M (x ∘ π) y := by
  rw [mul_apply]
  rw [Finset.sum_eq_single (x ∘ π)]
  · unfold permMatrix
    rw [if_pos (by funext t; simp), one_mul]
  · intro w _ hw
    unfold permMatrix
    rw [if_neg, zero_mul]
    intro h
    apply hw
    rw [h]
    funext t
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isSymState_pure {d n : ℕ} (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    IsSymState n (tensorPower n (MixedCloning.Optimal.pure φ)) := by
  set v : Word (Fin d) n → ℂ := fun i => ∏ t, φ (i t) with hv
  have hvec : tensorPower n (MixedCloning.Optimal.pure φ) = vecMulVec v (star v) := by
    ext p q
    rw [tP_pure_eq, vecMulVec_apply, Finset.prod_mul_distrib]
    simp only [hv, Pi.star_apply, star_prod]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hvec]; exact posSemidef_vecMulVec_self_star v
  · unfold Matrix.trace
    simp only [Matrix.diag, tP_pure_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (k : Fin d) => φ k * star (φ k)), unit_sum φ hφ,
      Finset.prod_const_one]
  · have hP : ∀ σ : Equiv.Perm (Fin n), permMatrix (a := Fin d) n σ *
        tensorPower n (MixedCloning.Optimal.pure φ) = tensorPower n (MixedCloning.Optimal.pure φ) := by
      intro σ
      ext x y
      rw [perm_mul_apply, tP_pure_eq, tP_pure_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      exact Equiv.prod_comp σ (fun t => φ (x t))
    unfold symProjector
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp only [hP]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_smul]


lemma trace_tP {a : Type} [Fintype a] (m : ℕ) (C : Op a) :
    (tensorPower m C).trace = C.trace ^ m := by
  unfold Matrix.trace
  simp only [Matrix.diag, tensorPower]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (k : a) => C k k), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

lemma trace_pure_pure {d : ℕ} (u ψ : Fin d → ℂ) :
    (MixedCloning.Optimal.pure u * MixedCloning.Optimal.pure ψ).trace =
      ((‖braket u ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ((‖braket u ψ‖ ^ 2 : ℝ) : ℂ) = braket u ψ * star (braket u ψ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  unfold braket
  simp only [Matrix.trace, Matrix.diag, mul_apply, MixedCloning.Optimal.pure, dotProduct,
    Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul_sum, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_conj]
  ring

lemma weight_eq {d n : ℕ} (u ψ : Fin d → ℂ) :
    hayashiWeight n (tensorPower n (MixedCloning.Optimal.pure ψ)) u =
      (symDim (Fin d) n : ℝ) * (‖braket u ψ‖ ^ 2) ^ n := by
  unfold hayashiWeight
  rw [MomentFormula.tP_mul, trace_tP, trace_pure_pure, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma moment_t {d m : ℕ} (hd : 1 ≤ d) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    ∫ u, (‖braket u ψ‖ ^ 2) ^ m ∂uniformPure (Fin d) = ((symDim (Fin d) m : ℝ))⁻¹ := by
  set Pψ := tensorPower m (MixedCloning.Optimal.pure ψ) with hPψ
  have hX := moment_formula d m hd
  have hint : ∀ i k : Word (Fin d) m, Integrable (fun u : Fin d → ℂ =>
      tensorPower m (MixedCloning.Optimal.pure u) i k * Pψ k i) (uniformPure (Fin d)) := by
    intro i k
    exact integrable_up _ ((MomentFormula.contP d m i k).mul continuous_const)
  have hS := isSymState_pure (n := m) ψ hψ
  have h1 : ∀ u : Fin d → ℂ, ((((‖braket u ψ‖ ^ 2) ^ m : ℝ)) : ℂ) =
      (tensorPower m (MixedCloning.Optimal.pure u) * Pψ).trace := by
    intro u
    rw [hPψ, MomentFormula.tP_mul, trace_tP, trace_pure_pure, Complex.ofReal_pow]
  have hC : ∫ u, ((((‖braket u ψ‖ ^ 2) ^ m : ℝ)) : ℂ) ∂uniformPure (Fin d) =
      (((symDim (Fin d) m : ℝ))⁻¹ : ℝ) := by
    simp only [h1]
    simp only [Matrix.trace, Matrix.diag, mul_apply]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hint i k))]
    simp only [fun i => integral_finsetSum _ (fun k (_ : k ∈ Finset.univ) => hint i k)]
    have hX' : ∀ i k : Word (Fin d) m, ∫ u, tensorPower m (MixedCloning.Optimal.pure u) i k * Pψ k i
        ∂uniformPure (Fin d) =
        opIntegral (uniformPure (Fin d)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) i k *
          Pψ k i := by
      intro i k
      rw [integral_mul_const]
      rfl
    simp only [hX', hX]
    have hT : ∑ i : Word (Fin d) m, ∑ k : Word (Fin d) m,
        ((((symDim (Fin d) m : ℂ))⁻¹ • symProjector (Fin d) m) i k * Pψ k i) =
        ((symDim (Fin d) m : ℂ))⁻¹ * (symProjector (Fin d) m * Pψ).trace := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hT, hS.2, hS.1.2, mul_one]
    push_cast
    rfl
  have hR : ((∫ u, (‖braket u ψ‖ ^ 2) ^ m ∂uniformPure (Fin d) : ℝ) : ℂ) =
      (((symDim (Fin d) m : ℝ))⁻¹ : ℝ) := by
    rw [← hC, integral_complex_ofReal]
  exact_mod_cast hR

lemma choose_double (m : ℕ) : ∀ e : ℕ, Nat.choose (2 * m + e) e ≤ 2 ^ e * Nat.choose (m + e) e
  | 0 => by simp
  | e + 1 => by
    have ih := choose_double m e
    have h1 := Nat.add_one_mul_choose_eq (2 * m + e) e
    have h2 := Nat.add_one_mul_choose_eq (m + e) e
    have key : (e + 1) * Nat.choose (2 * m + e + 1) (e + 1) ≤
        (e + 1) * (2 ^ (e + 1) * Nat.choose (m + e + 1) (e + 1)) := by
      have e1 : (e + 1) * Nat.choose (2 * m + e + 1) (e + 1) = (2 * m + e + 1) * Nat.choose (2 * m + e) e := by
        rw [h1]; ring
      have e2 : (e + 1) * (2 ^ (e + 1) * Nat.choose (m + e + 1) (e + 1)) =
          2 ^ (e + 1) * ((m + e + 1) * Nat.choose (m + e) e) := by
        rw [h2]; ring
      rw [e1, e2]
      calc (2 * m + e + 1) * Nat.choose (2 * m + e) e
          ≤ (2 * m + e + 1) * (2 ^ e * Nat.choose (m + e) e) := Nat.mul_le_mul_left _ ih
        _ ≤ (2 * (m + e + 1)) * (2 ^ e * Nat.choose (m + e) e) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (e + 1) * ((m + e + 1) * Nat.choose (m + e) e) := by ring
    have := Nat.le_of_mul_le_mul_left key (by omega)
    rw [show 2 * m + (e + 1) = 2 * m + e + 1 by ring, show m + (e + 1) = m + e + 1 by ring]
    exact this

lemma symDim_ratio (D n m : ℕ) (hD : 1 ≤ D) (hnm : n ≤ 2 * m) :
    symDimension D n ≤ 2 ^ (D - 1) * symDimension D m := by
  unfold symDimension
  obtain ⟨e, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show n + (e + 1) - 1 = n + e by omega, show m + (e + 1) - 1 = m + e by omega,
    Nat.choose_symm_add, Nat.choose_symm_add]
  calc Nat.choose (n + e) e ≤ Nat.choose (2 * m + e) e := Nat.choose_le_choose _ (by omega)
    _ ≤ 2 ^ e * Nat.choose (m + e) e := choose_double m e

lemma integrable_upR {d : ℕ} (g : (Fin d → ℂ) → ℝ) (hg : Continuous g) :
    Integrable g (uniformPure (Fin d)) := by
  unfold uniformPure
  split_ifs with h
  · rw [integrable_map_measure hg.aestronglyMeasurable (continuous_orbit _ _).aemeasurable]
    exact (hg.comp (continuous_orbit _ _)).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  · exact integrable_zero_measure

lemma final_ineq (d k : ℕ) (ε δ L : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hL : L = Real.log (1 / δ)) (hk : (d : ℝ) + L ≤ ε * k) :
    (2 : ℝ) ^ (d - 1) * (1 - ε) ^ k ≤ δ := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : (1 - ε) ≤ Real.exp (-ε) := by
    have := Real.add_one_le_exp (-ε); linarith
  have hA : (2 : ℝ) ^ (d - 1) ≤ Real.exp ((d : ℝ) - 1 + 1) := by
    calc (2 : ℝ) ^ (d - 1) ≤ Real.exp 1 ^ (d - 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((d - 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp ((d : ℝ) - 1 + 1) := by
          apply Real.exp_le_exp.mpr
          rcases Nat.eq_zero_or_pos d with h | h
          · subst h; simp
          · rw [Nat.cast_sub h]; push_cast; linarith
  have hB : (1 - ε) ^ k ≤ Real.exp (-ε * k) := by
    calc (1 - ε) ^ k ≤ Real.exp (-ε) ^ k := pow_le_pow_left₀ (by linarith) h1 _
      _ = Real.exp (-ε * k) := by rw [← Real.exp_nat_mul]; ring_nf
  have hδL : Real.exp (-L) = δ := by
    rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  calc (2 : ℝ) ^ (d - 1) * (1 - ε) ^ k ≤ Real.exp ((d : ℝ) - 1 + 1) * Real.exp (-ε * k) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = Real.exp ((d : ℝ) - ε * k) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := hδL

end P14

open P14 in
/-- Proposition 1.4 (p. 6): Hayashi's algorithm succeeds with probability `1 − δ` from
`n = O((d + log(1/δ))/ε)` copies.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 1 ≤ d → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ n : ℕ, C * ((d : ℝ) + Real.log (1 / δ)) / ε ≤ n →
        ∀ ψ : Fin d → ℂ, IsUnitVec ψ →
          hayashiLaw n (tensorPower n (pure ψ)) {v | ‖braket v ψ‖ ^ 2 < 1 - ε} ≤
            ENNReal.ofReal δ := by
  refine ⟨4, by norm_num, ?_⟩
  intro d hd ε δ hε hε1 hδ hδ1 n hn ψ hψ
  set L := Real.log (1 / δ) with hL
  have hLpos : 0 < L := by
    rw [hL]; apply Real.log_pos; rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : 4 * ((d : ℝ) + L) ≤ ε * n := by
    have := hn; rw [div_le_iff₀ hε] at this; linarith
  set k := n / 2 with hk
  set m := n - k with hm
  have hnm : n ≤ 2 * m := by omega
  have hkm : k + m = n := by omega
  have hk2 : (n : ℝ) - 1 ≤ 2 * k := by
    have : n ≤ 2 * k + 1 := by omega
    have : (n : ℝ) ≤ 2 * k + 1 := by exact_mod_cast this
    linarith
  have hεk : (d : ℝ) + L ≤ ε * k := by nlinarith
  set t : (Fin d → ℂ) → ℝ := fun u => ‖braket u ψ‖ ^ 2 with ht
  have htc : Continuous t := by
    simp only [ht, braket, dotProduct, Pi.star_apply]; fun_prop
  have hSm : MeasurableSet {v : Fin d → ℂ | ‖braket v ψ‖ ^ 2 < 1 - ε} :=
    (isOpen_lt htc continuous_const).measurableSet
  unfold hayashiLaw
  rw [withDensity_apply _ hSm]
  set c : ℝ := (symDim (Fin d) n : ℝ) * (1 - ε) ^ k with hc
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hpt : ∀ u ∈ {v : Fin d → ℂ | ‖braket v ψ‖ ^ 2 < 1 - ε},
      ENNReal.ofReal (hayashiWeight n (tensorPower n (MixedCloning.Optimal.pure ψ)) u) ≤
        ENNReal.ofReal (c * t u ^ m) := by
    intro u hu
    apply ENNReal.ofReal_le_ofReal
    rw [weight_eq]
    have ht0 : 0 ≤ t u := by rw [ht]; positivity
    have htu : t u ≤ 1 - ε := le_of_lt hu
    calc (symDim (Fin d) n : ℝ) * (‖braket u ψ‖ ^ 2) ^ n
        = (symDim (Fin d) n : ℝ) * (t u ^ k * t u ^ m) := by rw [← pow_add, hkm]
      _ ≤ (symDim (Fin d) n : ℝ) * ((1 - ε) ^ k * t u ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ ht0 htu k
      _ = c * t u ^ m := by rw [hc]; ring
  have hmeas : Measurable fun u => ENNReal.ofReal (c * t u ^ m) :=
    ENNReal.measurable_ofReal.comp ((continuous_const.mul (htc.pow m)).measurable)
  have hint : Integrable (fun u => c * t u ^ m) (uniformPure (Fin d)) :=
    integrable_upR _ (continuous_const.mul (htc.pow m))
  have hdm : (0 : ℝ) < symDim (Fin d) m := by
    have : 0 < symDimension (Fintype.card (Fin d)) m := by
      unfold symDimension; exact Nat.choose_pos (by rw [Fintype.card_fin]; omega)
    exact_mod_cast this
  have hratio : (symDim (Fin d) n : ℝ) ≤ 2 ^ (d - 1) * symDim (Fin d) m := by
    have := symDim_ratio d n m hd hnm
    simp only [symDim, Fintype.card_fin]
    exact_mod_cast this
  calc ∫⁻ u in {v | ‖braket v ψ‖ ^ 2 < 1 - ε},
        ENNReal.ofReal (hayashiWeight n (tensorPower n (MixedCloning.Optimal.pure ψ)) u) ∂uniformPure (Fin d)
      ≤ ∫⁻ u in {v | ‖braket v ψ‖ ^ 2 < 1 - ε}, ENNReal.ofReal (c * t u ^ m) ∂uniformPure (Fin d) :=
        setLIntegral_mono hmeas hpt
    _ ≤ ∫⁻ u, ENNReal.ofReal (c * t u ^ m) ∂uniformPure (Fin d) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ u, c * t u ^ m ∂uniformPure (Fin d)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        exact Filter.Eventually.of_forall (fun u => mul_nonneg hc0 (pow_nonneg (by rw [ht]; positivity) _))
    _ = ENNReal.ofReal (c * ((symDim (Fin d) m : ℝ))⁻¹) := by
        rw [integral_const_mul, ht]
        simp only []
        rw [moment_t hd ψ hψ]
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        calc c * ((symDim (Fin d) m : ℝ))⁻¹ = (symDim (Fin d) n : ℝ) / symDim (Fin d) m * (1 - ε) ^ k := by
              rw [hc]; field_simp
          _ ≤ 2 ^ (d - 1) * (1 - ε) ^ k := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
              rw [div_le_iff₀ hdm]; exact hratio
          _ ≤ δ := final_ineq d k ε δ L hε hε1 hδ hL hεk
