-- Prove2me | solution 1 for MixedTomoReduction.theorem_6_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:30:26.87655+00:00
-- url     : https://prove2.me/submissions/d7fedc46-00a3-4f87-a060-ca4108dc44c5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur
import Theorems.hex_5e.hex_08.Thm_MixedTomoReduction_lemma_3_2
import Theorems.hex_75.hex_22.Thm_MixedTomoReduction_lemma_3_6
import Theorems.hex_9f.hex_38.Thm_MixedTomoReduction_lemma_6_2
import Theorems.hex_90.hex_05.Thm_MixedTomoReduction_proposition_2_1
import Theorems.hex_af.hex_8c.Thm_MixedTomoReduction_proposition_2_5

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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
lemma exists_unitary_mulVec (Al : Type) [Fintype Al] [DecidableEq Al] (i₀ : Al) (u : Al → ℂ)
    (hu : ∑ k, Complex.normSq (u k) = 1) :
    ∃ U : Matrix.unitaryGroup (Al) ℂ, (U : Matrix (Al) (Al) ℂ) *ᵥ Pi.single i₀ 1 = u := by
  let x : EuclideanSpace ℂ (Al) := WithLp.toLp 2 u
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ i, ‖x i‖ ^ 2 = 1 := by
      rw [← hu]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_norm_sq]
    rw [this, Real.sqrt_one]
  let v : Al → EuclideanSpace ℂ (Al) := fun _ => x
  have hv : Orthonormal ℂ (({i₀} : Set (Al)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [if_pos rfl]
    show inner ℂ x x = 1
    rw [inner_self_eq_norm_sq_to_K, hx]
    simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨(EuclideanSpace.basisFun (Al) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Al) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  ext i
  rw [mulVec_single]
  simp only [MulOpposite.op_one, one_smul, col_apply]
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hb i₀ rfl]

/-- A symmetric coefficient family whose polynomial vanishes identically is zero. -/
lemma polarization (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (w : Word (Al) m → ℂ)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) (j : Word (Al) m), w (j ∘ σ) = w j)
    (hv : ∀ v : Al → ℂ, ∑ j, w j * ∏ t, v (j t) = 0) : w = 0 := by
  classical
  set p : MvPolynomial (Al) ℂ := ∑ j, MvPolynomial.C (w j) * ∏ t, MvPolynomial.X (j t) with hpdef
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [hpdef, map_zero, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    exact hv x
  have hX : ∀ j : Word (Al) m, (∏ t, MvPolynomial.X (j t) : MvPolynomial (Al) ℂ) =
      MvPolynomial.monomial (∑ t, Finsupp.single (j t) 1) 1 := by
    intro j
    rw [MvPolynomial.monomial_sum_one]
    rfl
  funext j₀
  set α : Al →₀ ℕ := ∑ t, Finsupp.single (j₀ t) 1 with hα
  have hcoeff : MvPolynomial.coeff α p =
      ∑ j, w j * (if (∑ t, Finsupp.single (j t) 1) = α then 1 else 0) := by
    rw [hpdef, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul, hX j, MvPolynomial.coeff_monomial]
  rw [hp, MvPolynomial.coeff_zero] at hcoeff
  have hsame : ∀ j : Word (Al) m, (∑ t, Finsupp.single (j t) 1) = α → w j = w j₀ := by
    intro j hj
    have hcard : ∀ k, Fintype.card {t // j t = k} = Fintype.card {t // j₀ t = k} := by
      intro k
      have h1 := congrArg (fun f : Al →₀ ℕ => f k) hj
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
        (fun j : Word (Al) m => (∑ t, Finsupp.single (j t) 1) = α)).card : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [hsame j h]; simp
    · simp
  rw [hsum] at hcoeff
  have hpos : 0 < (Finset.univ.filter
      (fun j : Word (Al) m => (∑ t, Finsupp.single (j t) 1) = α)).card := by
    apply Finset.card_pos.mpr
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hne : ((Finset.univ.filter
      (fun j : Word (Al) m => (∑ t, Finsupp.single (j t) 1) = α)).card : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have := mul_eq_zero.mp hcoeff.symm
  rcases this with h | h
  · simpa using h
  · exact absurd h hne

/-- Vanishing on the orbit of a basis vector suffices. -/
lemma polarization_unit (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (i₀ : Al) (w : Word (Al) m → ℂ)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) (j : Word (Al) m), w (j ∘ σ) = w j)
    (hU : ∀ U : Matrix.unitaryGroup (Al) ℂ,
      ∑ j, w j * ∏ t, ((U : Matrix (Al) (Al) ℂ) *ᵥ Pi.single i₀ 1) (j t) = 0) : w = 0 := by
  apply polarization Al m w hsym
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
    · have : ∀ j : Word (Al) m, ∏ t, v (j t) = 0 := by
        intro j
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (hvz _)
      simp [this]
  · have hpos : 0 < ∑ k, Complex.normSq (v k) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (v k))) (Ne.symm hv0)
    set r : ℝ := Real.sqrt (∑ k, Complex.normSq (v k)) with hr
    have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = ∑ k, Complex.normSq (v k) := Real.sq_sqrt hpos.le
    set u : Al → ℂ := fun k => ((r : ℂ))⁻¹ * v k with hu
    have hunorm : ∑ k, Complex.normSq (u k) = 1 := by
      simp only [hu, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal]
      rw [← Finset.mul_sum, ← hr2]
      field_simp
    obtain ⟨U, hUu⟩ := exists_unitary_mulVec Al i₀ u hunorm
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

lemma contP (Al : Type) [Fintype Al] [DecidableEq Al] (n : ℕ) (p q : Word (Al) n) :
    Continuous (fun u : Al → ℂ => tensorPower n (MixedCloning.Optimal.pure u) p q) := by
  unfold tensorPower MixedCloning.Optimal.pure
  fun_prop

instance haarU_leftInv (Al : Type) [Fintype Al] [DecidableEq Al] : (haarU (Al)).IsMulLeftInvariant := by
  unfold haarU; infer_instance

/-- `T(U) = (|U e₀⟩⟨U e₀|)^{⊗m}`. -/
noncomputable def T (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (U : Matrix.unitaryGroup (Al) ℂ) :
    Op (Word (Al) m) :=
  tensorPower m (MixedCloning.Optimal.pure
    ((U : Matrix (Al) (Al) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Al) h) 1))

lemma T_integrable (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (i j : Word (Al) m) :
    Integrable (fun U => T Al m h U i j) (haarU (Al)) := by
  unfold T
  exact ((contP Al m i j).comp (continuous_orbit _ _)).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

lemma mom_apply (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (i j : Word (Al) m) :
    opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) i j =
      ∫ U, T Al m h U i j ∂(haarU (Al)) := by
  unfold opIntegral uniformPure
  rw [dif_pos h]
  rw [integral_map (continuous_orbit _ _).aemeasurable (contP Al m i j).aestronglyMeasurable]
  rfl

lemma mom_sandwich (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (A B : Op (Word (Al) m)) :
    A * opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) * B =
      fun i j => ∫ U, (A * T Al m h U * B) i j ∂(haarU (Al)) := by
  ext i j
  simp only [mul_apply, mom_apply Al m h]
  rw [integral_finsetSum _ (fun l _ => (integrable_finsetSum _
    (fun k _ => (T_integrable Al m h k l).const_mul _)).mul_const _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_finsetSum _ (fun k _ => (T_integrable Al m h k l).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]

lemma T_conj (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (V U : Matrix.unitaryGroup (Al) ℂ) :
    tensorPower m (V : Op (Al)) * T Al m h U * (tensorPower m (V : Op (Al)))ᴴ =
      T Al m h (V * U) := by
  unfold T
  rw [tP_conjTranspose, tP_mul, tP_mul, pure_conj]
  congr 2
  rw [Matrix.mulVec_mulVec]
  rfl

/-- Unitary invariance of the moment operator. -/
lemma mom_invariant (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (V : Matrix.unitaryGroup (Al) ℂ) :
    tensorPower m (V : Op (Al)) *
      opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) *
        (tensorPower m (V : Op (Al)))ᴴ =
      opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) := by
  rw [mom_sandwich Al m h]
  ext i j
  simp only [T_conj]
  rw [mom_apply Al m h]
  exact integral_mul_left_eq_self (fun U => T Al m h U i j) V

/-- The weight argument: the moment operator maps `e₀^{⊗m}` to a multiple of itself. -/
lemma mom_weight (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (i : Word (Al) m)
    (hi : i ≠ fun _ => @Classical.arbitrary (Al) h) :
    opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) i
      (fun _ => @Classical.arbitrary (Al) h) = 0 := by
  set i₀ := @Classical.arbitrary (Al) h with hi₀
  set X := opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
    with hX
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (by omega)
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)
  have hζc : ζ * star ζ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]
    simp
  set v : Al → ℂ := fun k => if k = i₀ then 1 else ζ with hv
  have hvv : v * star v = 1 := by
    funext k
    simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, hv]
    split_ifs
    · simp
    · exact hζc
  have hDmem : diagonal v ∈ Matrix.unitaryGroup (Al) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    rw [show (fun i => v i * star v i) = v * star v from rfl, hvv]
    exact diagonal_one
  have hinv := mom_invariant Al m h ⟨diagonal v, hDmem⟩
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

lemma T_one_apply (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (k j : Word (Al) m) :
    T Al m h 1 k j = if k = (fun _ => @Classical.arbitrary (Al) h) ∧
      j = (fun _ => @Classical.arbitrary (Al) h) then 1 else 0 := by
  unfold T
  rw [tP_pure_apply]
  rw [show ((1 : Matrix.unitaryGroup (Al) ℂ) : Matrix (Al) (Al) ℂ) = 1 from rfl,
    one_mulVec]
  have hp : ∀ l : Word (Al) m, (∏ t, (Pi.single (@Classical.arbitrary (Al) h) (1 : ℂ) :
      Al → ℂ) (l t)) = if l = (fun _ => @Classical.arbitrary (Al) h) then 1 else 0 := by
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
lemma mom_mul_T (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (U : Matrix.unitaryGroup (Al) ℂ) :
    opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) *
        T Al m h U =
      (opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
        (fun _ => @Classical.arbitrary (Al) h) (fun _ => @Classical.arbitrary (Al) h)) •
        T Al m h U := by
  set X := opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
    with hX
  set c₀ : Word (Al) m := fun _ => @Classical.arbitrary (Al) h with hc₀
  have hU1 : tensorPower m (U : Op (Al)) * T Al m h 1 * (tensorPower m (U : Op (Al)))ᴴ =
      T Al m h U := by rw [T_conj, mul_one]
  have hUU : (tensorPower m (U : Op (Al)))ᴴ * tensorPower m (U : Op (Al)) = 1 := by
    rw [tP_conjTranspose, tP_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.UnitaryGroup.star_mul_self, tP_one]
  have hcomm : X * tensorPower m (U : Op (Al)) = tensorPower m (U : Op (Al)) * X := by
    have hinv := mom_invariant Al m h U
    calc X * tensorPower m (U : Op (Al))
        = (tensorPower m (U : Op (Al)) * X * (tensorPower m (U : Op (Al)))ᴴ) *
            tensorPower m (U : Op (Al)) := by rw [hinv]
      _ = tensorPower m (U : Op (Al)) * X *
            ((tensorPower m (U : Op (Al)))ᴴ * tensorPower m (U : Op (Al))) := by
          simp only [Matrix.mul_assoc]
      _ = tensorPower m (U : Op (Al)) * X := by rw [hUU, Matrix.mul_one]
  have hXE : X * T Al m h 1 = (X c₀ c₀) • T Al m h 1 := by
    ext i j
    rw [mul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c₀]
    · rw [T_one_apply, T_one_apply]
      by_cases hi : i = c₀
      · subst hi; simp
      · have hw : X i c₀ = 0 := mom_weight Al m h i hi
        rw [hw, zero_mul, if_neg (fun hh => hi hh.1), mul_zero]
    · intro k _ hk
      rw [T_one_apply, if_neg (fun hh => hk hh.1), mul_zero]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [← hU1]
  calc X * (tensorPower m (U : Op (Al)) * T Al m h 1 * (tensorPower m (U : Op (Al)))ᴴ)
      = (X * tensorPower m (U : Op (Al))) * T Al m h 1 * (tensorPower m (U : Op (Al)))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = tensorPower m (U : Op (Al)) * (X * T Al m h 1) * (tensorPower m (U : Op (Al)))ᴴ := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (X c₀ c₀) • (tensorPower m (U : Op (Al)) * T Al m h 1 *
          (tensorPower m (U : Op (Al)))ᴴ) := by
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

lemma T_reindex_right (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (U : Matrix.unitaryGroup (Al) ℂ)
    (τ : Equiv.Perm (Fin m)) (i j : Word (Al) m) :
    T Al m h U i (j ∘ τ) = T Al m h U i j := by
  unfold T
  rw [tP_pure_apply, tP_pure_apply]
  congr 2
  exact Equiv.prod_comp τ (fun t => ((U : Matrix (Al) (Al) ℂ) *ᵥ
    Pi.single (@Classical.arbitrary (Al) h) 1) (j t))

lemma T_reindex_left (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (U : Matrix.unitaryGroup (Al) ℂ)
    (τ : Equiv.Perm (Fin m)) (i j : Word (Al) m) :
    T Al m h U (i ∘ τ) j = T Al m h U i j := by
  unfold T
  rw [tP_pure_apply, tP_pure_apply]
  congr 1
  exact Equiv.prod_comp τ (fun t => ((U : Matrix (Al) (Al) ℂ) *ᵥ
    Pi.single (@Classical.arbitrary (Al) h) 1) (i t))

lemma T_mul_perm (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (U : Matrix.unitaryGroup (Al) ℂ)
    (σ : Equiv.Perm (Fin m)) : T Al m h U * permMatrix m σ = T Al m h U := by
  ext i j
  rw [mul_perm_apply, T_reindex_right]

lemma perm_mul_T (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (U : Matrix.unitaryGroup (Al) ℂ)
    (σ : Equiv.Perm (Fin m)) : permMatrix m σ * T Al m h U = T Al m h U := by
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

lemma symProj_mul_T (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (U : Matrix.unitaryGroup (Al) ℂ) :
    symProjector (Al) m * T Al m h U = T Al m h U := by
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

lemma mom_mul_perm (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) (σ : Equiv.Perm (Fin m)) :
    opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) *
        permMatrix m σ =
      opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) := by
  have h1 := mom_sandwich Al m h 1 (permMatrix m σ)
  rw [Matrix.one_mul] at h1
  rw [h1]
  ext i j
  simp only [Matrix.one_mul, T_mul_perm]
  rw [mom_apply Al m h]

lemma orbit_apply (Al : Type) [Fintype Al] [DecidableEq Al] (h : Nonempty Al) (U : Matrix.unitaryGroup (Al) ℂ) (k : Al) :
    ((U : Matrix (Al) (Al) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Al) h) 1) k =
      (U : Matrix (Al) (Al) ℂ) k (@Classical.arbitrary (Al) h) := by
  rw [mulVec_single]
  simp

lemma orbit_ne_zero (Al : Type) [Fintype Al] [DecidableEq Al] (h : Nonempty Al) (U : Matrix.unitaryGroup (Al) ℂ) :
    ∃ k, ((U : Matrix (Al) (Al) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Al) h) 1) k ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U)
    (@Classical.arbitrary (Al) h)) (@Classical.arbitrary (Al) h)
  rw [mul_apply, one_apply_eq] at h1
  have : ∑ k, (star (U : Matrix (Al) (Al) ℂ)) (@Classical.arbitrary (Al) h) k *
      (U : Matrix (Al) (Al) ℂ) k (@Classical.arbitrary (Al) h) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have := hall k
    rw [orbit_apply] at this
    rw [this, mul_zero]
  rw [this] at h1
  exact zero_ne_one h1

/-- The moment operator is a multiple of the symmetric projector. -/
lemma mom_eq_smul (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) :
    opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) =
      (opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
        (fun _ => @Classical.arbitrary (Al) h) (fun _ => @Classical.arbitrary (Al) h)) •
        symProjector (Al) m := by
  set X := opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
    with hX
  set c := X (fun _ => @Classical.arbitrary (Al) h) (fun _ => @Classical.arbitrary (Al) h)
    with hc
  set Y := X - c • symProjector (Al) m with hY
  have hYperm : ∀ σ : Equiv.Perm (Fin m), Y * permMatrix m σ = Y := by
    intro σ
    rw [hY, Matrix.sub_mul, Matrix.smul_mul, mom_mul_perm Al m h σ, symProj_mul_perm]
  have hYT : ∀ U, Y * T Al m h U = 0 := by
    intro U
    rw [hY, Matrix.sub_mul, Matrix.smul_mul, mom_mul_T Al m h U, symProj_mul_T, sub_self]
  have hY0 : Y = 0 := by
    ext i j
    have hw := polarization_unit Al m (@Classical.arbitrary (Al) h) (fun j => Y i j)
      (fun σ j => by
        have := congrFun (congrFun (hYperm σ.symm) i) j
        rw [mul_perm_apply, Equiv.symm_symm] at this
        exact this)
      (fun U => by
        obtain ⟨k, hk⟩ := orbit_ne_zero Al h U
        have h1 := congrFun (congrFun (hYT U) i) (fun _ => k)
        rw [mul_apply] at h1
        simp only [Matrix.zero_apply] at h1
        unfold T at h1
        simp only [tP_pure_apply] at h1
        have h2 : (∑ j, Y i j * ∏ t, ((U : Matrix (Al) (Al) ℂ) *ᵥ
            Pi.single (@Classical.arbitrary (Al) h) 1) (j t)) *
            conj (∏ _t : Fin m, ((U : Matrix (Al) (Al) ℂ) *ᵥ
            Pi.single (@Classical.arbitrary (Al) h) 1) k) = 0 := by
          rw [Finset.sum_mul]
          rw [← h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exfalso
          have h4 : (∏ _t : Fin m, ((U : Matrix (Al) (Al) ℂ) *ᵥ
              Pi.single (@Classical.arbitrary (Al) h) 1) k) = 0 := by simpa using h3
          rw [Finset.prod_const] at h4
          exact hk (pow_eq_zero_iff'.mp h4).1)
    exact congrFun hw j
  have : X = Y + c • symProjector (Al) m := by rw [hY]; abel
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
lemma mom_trace (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (h : Nonempty (Al)) :
    (opIntegral (uniformPure (Al))
      (fun u => tensorPower m (MixedCloning.Optimal.pure u))).trace = 1 := by
  have hdiag : ∀ U : Matrix.unitaryGroup (Al) ℂ, ∑ i, T Al m h U i i = 1 := by
    intro U
    unfold T
    simp only [tP_pure_apply, map_prod]
    rw [show (∑ i : Word (Al) m, (∏ t, ((U : Matrix (Al) (Al) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Al) h) 1) (i t)) *
        ∏ t, conj (((U : Matrix (Al) (Al) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Al) h) 1) (i t))) =
      ∑ i : Word (Al) m, ∏ t, (((U : Matrix (Al) (Al) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Al) h) 1) (i t) *
        conj (((U : Matrix (Al) (Al) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Al) h) 1) (i t))) by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_mul_distrib]]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (k : Al) => ((U : Matrix (Al) (Al) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Al) h) 1) k *
        conj (((U : Matrix (Al) (Al) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Al) h) 1) k))]
    have hsum : ∑ k : Al, ((U : Matrix (Al) (Al) ℂ) *ᵥ
        Pi.single (@Classical.arbitrary (Al) h) 1) k *
        conj (((U : Matrix (Al) (Al) ℂ) *ᵥ Pi.single (@Classical.arbitrary (Al) h) 1) k)
        = 1 := by
      have h1 := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U)
        (@Classical.arbitrary (Al) h)) (@Classical.arbitrary (Al) h)
      rw [mul_apply, one_apply_eq] at h1
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [orbit_apply, Matrix.star_apply, RCLike.star_def]
      ring
    rw [hsum, Finset.prod_const_one]
  unfold Matrix.trace
  simp only [Matrix.diag, mom_apply Al m h]
  rw [← integral_finsetSum _ (fun i _ => T_integrable Al m h i i)]
  simp only [hdiag]
  simp

/-- The Haar moment formula `∫ |u⟩⟨u|^{⊗m} du = Π_sym / Al[m]`. -/
theorem moment_formula (Al : Type) [Fintype Al] [DecidableEq Al] (m : ℕ) (hd : 1 ≤ Fintype.card Al) :
    opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u)) =
      ((symDim (Al) m : ℂ))⁻¹ • symProjector (Al) m := by
  have h : Nonempty (Al) := Fintype.card_pos_iff.mp (by omega)
  have hX := MomentFormula.mom_eq_smul Al m h
  set c := opIntegral (uniformPure (Al)) (fun u => tensorPower m (MixedCloning.Optimal.pure u))
    (fun _ => @Classical.arbitrary (Al) h) (fun _ => @Classical.arbitrary (Al) h) with hc
  have htr := mom_trace Al m h
  rw [hX, Matrix.trace_smul, WTB.trace_symProjector, smul_eq_mul] at htr
  have hpos : 0 < symDimension (Fintype.card Al) m := by
    unfold symDimension
    exact Nat.choose_pos (by omega)
  have hne : (symDimension (Fintype.card Al) m : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc' : c = ((symDimension (Fintype.card Al) m : ℂ))⁻¹ := by
    exact eq_inv_of_mul_eq_one_left htr
  rw [hX, hc']

namespace P26G

/-! ### The group-algebra side -/

/-- `Σ π` over the permutations of `Fin n` fixing every point `x` with `t ≤ x`. -/
noncomputable def p26S (n t : ℕ) : SymAlg n :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ x : Fin n, t ≤ x.val → π x = x),
    perm π

/-- The factor `e + X_{i+1}` (registers indexed from `0`), and `e` out of range. -/
noncomputable def p26g (n i : ℕ) : SymAlg n :=
  if h : i < n then 1 + jm n ⟨i, h⟩ else 1

lemma p26_perm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : perm σ * perm τ = perm (σ * τ) := by
  unfold perm; rw [← map_mul]

/-- `(e + X_{t+1}) · Σ_{π ∈ S_t} π = Σ_{π ∈ S_{t+1}} π`. -/
lemma p26_step (n t : ℕ) (ht : t < n) :
    (1 + jm n ⟨t, ht⟩) * p26S n t = p26S n (t + 1) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Fin n, T = ⟨t, ht⟩ := ⟨_, rfl⟩
  have hTv : T.val = t := by rw [hT]
  rw [← hT]
  have h1 : (1 : SymAlg n) + jm n T =
      ∑ j ∈ insert T (Finset.univ.filter (· < T)), perm (Equiv.swap j T) := by
    rw [Finset.sum_insert (by simp), Equiv.swap_self]
    rfl
  rw [h1, p26S, p26S, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => Equiv.swap p.1 T * p.2)
    (fun π => (π T, Equiv.swap (π T) T * π)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    obtain ⟨hj, hσ⟩ := hp
    have hjv : j.val ≤ t := by
      rcases hj with rfl | hj
      · exact hTv.le
      · exact (Fin.lt_def.1 hj).le.trans hTv.le
    intro x hx
    rw [Equiv.Perm.mul_apply, hσ x (by omega)]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega)
      (fun h => by subst h; omega)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hπT : (π T).val ≤ t := by
      by_contra hc
      push Not at hc
      have h2 := hπ (π T) (by omega)
      have h3 : π T = T := π.injective h2
      rw [h3] at hc; omega
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨?_, ?_⟩
    · rcases Nat.lt_or_ge (π T).val t with h | h
      · right; exact Fin.lt_def.2 (by omega)
      · left; exact Fin.ext (by omega)
    · intro x hx
      rw [Equiv.Perm.mul_apply]
      rcases Nat.lt_or_ge t x.val with h | h
      · rw [hπ x (by omega)]
        exact Equiv.swap_apply_of_ne_of_ne (fun h' => by rw [h'] at h; omega)
          (fun h' => by rw [h'] at h; omega)
      · have hxT : x = T := Fin.ext (by omega)
        rw [hxT, Equiv.swap_apply_left]
  · rintro ⟨j, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    have hσT : σ T = T := hp.2 T (by omega)
    simp only [Equiv.Perm.mul_apply, hσT, Equiv.swap_apply_right, Equiv.swap_mul_self_mul]
  · intro π _
    simp only [Equiv.swap_mul_self_mul]
  · rintro ⟨j, σ⟩ _
    exact p26_perm_mul _ _

/-- Telescoping the scaled factors:
`((e+X_{t+k})/(t+k)) ⋯ ((e+X_{t+1})/(t+1)) · Σ_{S_t} = (t!/(t+k)!) Σ_{S_{t+k}}`. -/
lemma p26_list (n t : ℕ) : ∀ k, t + k ≤ n →
    (List.ofFn fun j : Fin k =>
        ((t + k - j.val : ℕ) : ℂ)⁻¹ • p26g n (t + k - 1 - j.val)).prod * p26S n t =
      ((t.factorial : ℂ) / ((t + k).factorial : ℂ)) • p26S n (t + k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.ofFn_zero, List.prod_nil, one_mul, Nat.add_zero]
    rw [div_self (by exact_mod_cast Nat.factorial_ne_zero _), one_smul]
  | succ k ih =>
    intro hk
    rw [List.ofFn_succ, List.prod_cons, mul_assoc]
    have e : (fun i : Fin k => ((t + (k + 1) - (Fin.succ i).val : ℕ) : ℂ)⁻¹ •
        p26g n (t + (k + 1) - 1 - (Fin.succ i).val)) =
        fun j : Fin k => ((t + k - j.val : ℕ) : ℂ)⁻¹ • p26g n (t + k - 1 - j.val) := by
      funext i
      simp only [Fin.val_succ]
      have h1 : t + (k + 1) - (i.val + 1) = t + k - i.val := by omega
      have h2 : t + (k + 1) - 1 - (i.val + 1) = t + k - 1 - i.val := by omega
      rw [h1, h2]
    rw [e, ih (by omega)]
    simp only [Fin.val_zero, Nat.sub_zero]
    rw [show t + (k + 1) - 1 = t + k by omega, p26g, dif_pos (by omega)]
    rw [smul_mul_assoc, mul_smul_comm, p26_step n (t + k) (by omega), smul_smul]
    rw [show t + (k + 1) = t + k + 1 by omega]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have h3 : ((t + k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h4 : ((t + k : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t + k)
    push_cast at h4
    field_simp

lemma p26_jmUpperScaled (m k : ℕ) :
    jmUpperScaled m k * p26S (m + k) m =
      ((m.factorial : ℂ) / ((m + k).factorial : ℂ)) • symSum (m + k) := by
  have h := p26_list (m + k) m k le_rfl
  have hJ : jmUpperScaled m k = (List.ofFn fun j : Fin k =>
        ((m + k - j.val : ℕ) : ℂ)⁻¹ • p26g (m + k) (m + k - 1 - j.val)).prod := by
    unfold jmUpperScaled
    congr 2
    funext j
    rw [p26g, dif_pos (by have := j.isLt; omega)]
  rw [hJ, h]
  congr 1
  unfold p26S symSum
  congr 1
  apply Finset.filter_true_of_mem
  intro π _ x hx
  exact absurd x.isLt (by omega)

/-! ### Permutation operators -/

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

lemma p26_permAction_sum {a : Type} [Fintype a] [DecidableEq a] {n : ℕ}
    (s : Finset (Equiv.Perm (Fin n))) :
    permAction (a := a) (∑ π ∈ s, perm π) = ∑ π ∈ s, permMatrix n π := by
  rw [p26_permAction_eq, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold perm
  rw [MonoidAlgebra.lift_of]
  rfl

/-! ### Embedding `S_m` into `S_{m+k}` -/

/-- `Fin m` as the first `m` points of `Fin (m + k)`. -/
def p26e (m k : ℕ) : Fin m ≃ {x : Fin (m + k) // x.val < m} where
  toFun y := ⟨Fin.castAdd k y, by simp⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv y := by ext; simp
  right_inv x := by ext; simp

/-- A permutation of the first `m` registers, extended by the identity on the last `k`. -/
def p26ext (m k : ℕ) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + k)) :=
  (Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin (m + k) => x.val < m)
    (Equiv.permCongr (p26e m k) p)).1

lemma p26ext_castAdd (m k : ℕ) (p : Equiv.Perm (Fin m)) (y : Fin m) :
    p26ext m k p (Fin.castAdd k y) = Fin.castAdd k (p y) := by
  unfold p26ext
  rw [Equiv.Perm.subtypeEquivSubtypePerm_apply_of_mem _ (by simp)]
  rw [Equiv.permCongr_apply]
  rfl

lemma p26ext_natAdd (m k : ℕ) (p : Equiv.Perm (Fin m)) (z : Fin k) :
    p26ext m k p (Fin.natAdd m z) = Fin.natAdd m z := by
  unfold p26ext
  rw [Equiv.Perm.subtypeEquivSubtypePerm_apply_of_not_mem _ (by simp)]

lemma p26_tensorAppend_permMatrix (Al : Type) [Fintype Al] [DecidableEq Al] (m k : ℕ) (p : Equiv.Perm (Fin m)) :
    tensorAppend (permMatrix (a := Al) m p) (1 : Op (Word (Al) k)) =
      permMatrix (m + k) (p26ext m k p) := by
  ext i j
  unfold tensorAppend
  rw [p26_permMatrix_apply, p26_permMatrix_apply, Matrix.one_apply]
  have key : i ∘ (p26ext m k p) = j ↔
      ((fun t => i (Fin.castAdd k t)) ∘ p = fun t => j (Fin.castAdd k t)) ∧
        ((fun t => i (Fin.natAdd m t)) = fun t => j (Fin.natAdd m t)) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · funext y
        have := congrFun h (Fin.castAdd k y)
        simp only [Function.comp_apply, p26ext_castAdd] at this
        simpa using this
      · funext z
        have := congrFun h (Fin.natAdd m z)
        simp only [Function.comp_apply, p26ext_natAdd] at this
        exact this
    · rintro ⟨h1, h2⟩
      funext x
      refine Fin.addCases (fun y => ?_) (fun z => ?_) x
      · have := congrFun h1 y
        simp only [Function.comp_apply] at this ⊢
        rw [p26ext_castAdd]
        exact this
      · have := congrFun h2 z
        simp only [Function.comp_apply] at this ⊢
        rw [p26ext_natAdd]
        exact this
  by_cases h : i ∘ (p26ext m k p) = j
  · rw [if_pos h, if_pos (key.1 h).1, if_pos (key.1 h).2, one_mul]
  · rw [if_neg h]
    by_cases h1 : (fun t => i (Fin.castAdd k t)) ∘ p = fun t => j (Fin.castAdd k t)
    · rw [if_pos h1, one_mul, if_neg]
      intro h2
      exact h (key.2 ⟨h1, h2⟩)
    · rw [if_neg h1, zero_mul]

lemma p26_sum_ext (Al : Type) [Fintype Al] [DecidableEq Al] (m k : ℕ) :
    ∑ p : Equiv.Perm (Fin m), permMatrix (a := Al) (m + k) (p26ext m k p) =
      permAction (a := Al) (p26S (m + k) m) := by
  classical
  rw [p26S, p26_permAction_sum]
  rw [Finset.sum_subtype (p := fun f : Equiv.Perm (Fin (m + k)) =>
      ∀ a : Fin (m + k), ¬ (a.val < m) → f a = a)]
  · refine Fintype.sum_equiv ((Equiv.permCongr (p26e m k)).trans
      (Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin (m + k) => x.val < m))) _ _ ?_
    intro p
    rfl
  · intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]


/-- Proposition 2.6 (p. 17), with `n = m + k`: for `n ≥ 2` and `1 ≤ m ≤ n`,
`Π^{n,Al}_sym = ((e + Xₙ)/n) ⋯ ((e + X_{m+1})/(m+1)) · Π^{m,Al}_sym ⊗ I_d^{⊗(n−m)}`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem prop26 (Al : Type) [Fintype Al] [DecidableEq Al] (m k : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ m + k) :
    symProjector (Al) (m + k) =
      permAction (jmUpperScaled m k) *
        tensorAppend (symProjector (Al) m) (1 : Op (Word (Al) k)) := by
  have hT : tensorAppend (symProjector (Al) m) (1 : Op (Word (Al) k)) =
      ((m.factorial : ℂ)⁻¹) • permAction (a := Al) (p26S (m + k) m) := by
    rw [← p26_sum_ext]
    simp_rw [← p26_tensorAppend_permMatrix]
    unfold symProjector
    ext i j
    simp only [tensorAppend, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  rw [hT, mul_smul_comm, ← p26_permAction_mul, p26_jmUpperScaled, p26_permAction_smul,
    smul_smul]
  unfold symProjector symSum
  rw [p26_permAction_sum]
  congr 1
  have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

end P26G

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
theorem lemma54 (Al : Type) [Fintype Al] [DecidableEq Al] (n k : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ Fintype.card Al) (hk : 1 ≤ k) :
    ((symDim (Al) n : ℂ) * ((Fintype.card Al + n).ascFactorial k : ℂ)) •
        opIntegral (uniformPure (Al)) (fun u => tensorPower (n + k) (pure u)) =
      permAction (jmUpper n k) *
        tensorAppend (symProjector (Al) n) (1 : Op (Word (Al) k)) := by
  rw [moment_formula Al (n + k) (by omega), smul_smul,
    P26G.prop26 Al n k hn (by omega), jmUpperScaled_eq,
    p26_permAction_smul, Matrix.smul_mul, smul_smul]
  have hid := dim_identity (Fintype.card Al) n k
  have hidC : (symDimension (Fintype.card Al) n : ℂ) * ((Fintype.card Al + n).ascFactorial k : ℂ) =
      (symDimension (Fintype.card Al) (n + k) : ℂ) * (((n + k).descFactorial k : ℕ) : ℂ) := by
    exact_mod_cast hid
  have hne1 : (symDimension (Fintype.card Al) (n + k) : ℂ) ≠ 0 := by
    have : 0 < symDimension (Fintype.card Al) (n + k) := by
      unfold symDimension; exact Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  have hne2 : (((n + k).descFactorial k : ℕ) : ℂ) ≠ 0 := by
    have : 0 < (n + k).descFactorial k := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this.ne'
  have hcoef : (symDim (Al) n : ℂ) * ((Fintype.card Al + n).ascFactorial k : ℂ) *
      ((symDim (Al) (n + k) : ℂ))⁻¹ * (((n + k).descFactorial k : ℕ) : ℂ)⁻¹ = 1 := by
    simp only [symDim]
    rw [hidC]
    field_simp
  rw [hcoef, one_smul]

namespace L55

lemma p53_integrable (Al : Type) [Fintype Al] [DecidableEq Al] (g : (Al → ℂ) → ℂ) (hg : Continuous g) :
    Integrable g (uniformPure (Al)) := by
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
theorem lemma55 (Al : Type) [Fintype Al] [DecidableEq Al] (n : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ Fintype.card Al) :
    momentOp (a := Al) n 1 =
      ((n : ℂ)⁻¹) • (permAction (jm (n + 1) (Fin.last n)) *
        tensorAppend (symProjector (Al) n) (1 : Op (Word (Al) 1))) := by
  have h : Nonempty (Al) := Fintype.card_pos_iff.mp (by omega)
  have hcard : (Fintype.card (Al) : ℂ) = (Fintype.card Al : ℂ) := rfl
  set α : ℂ := ((Fintype.card (Al) : ℂ) + n) / n with hα
  set β : ℂ := ((n : ℂ))⁻¹ with hβ
  set μ := uniformPure (Al) with hμ
  set Xn := opIntegral μ (fun u => tensorPower n (MixedCloning.Optimal.pure u)) with hXn
  set Xn1 := opIntegral μ (fun u => tensorPower (n + 1) (MixedCloning.Optimal.pure u)) with hXn1
  set Z := tensorAppend (symProjector (Al) n) (1 : Op (Word (Al) 1)) with hZ
  -- the integrand
  have hint : ∀ u : Al → ℂ,
      tensorAppend (tensorPower n (MixedCloning.Optimal.pure u)) (tensorPower 1 (gpsEst n u)) =
        α • tensorPower (n + 1) (MixedCloning.Optimal.pure u) -
          β • tensorAppend (tensorPower n (MixedCloning.Optimal.pure u)) (1 : Op (Word (Al) 1)) := by
    intro u
    unfold gpsEst
    rw [tensorAppend_one_reg_sub, tensorAppend_tP]
  -- integrate
  have hI : opIntegral μ (fun u => tensorAppend (tensorPower n (MixedCloning.Optimal.pure u))
      (tensorPower 1 (gpsEst n u))) =
      α • Xn1 - β • tensorAppend Xn (1 : Op (Word (Al) 1)) := by
    simp only [hint]
    ext i j
    simp only [opIntegral, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, tensorAppend, hXn, hXn1]
    have hi1 : Integrable (fun u : Al → ℂ =>
        tensorPower (n + 1) (MixedCloning.Optimal.pure u) i j) μ :=
      p53_integrable Al _ (contP Al (n + 1) i j)
    have hi2 : Integrable (fun u : Al → ℂ =>
        tensorPower n (MixedCloning.Optimal.pure u) (fun t => i (Fin.castAdd 1 t))
          (fun t => j (Fin.castAdd 1 t))) μ :=
      p53_integrable Al _ (contP Al n _ _)
    rw [integral_sub (hi1.const_mul α) ((hi2.mul_const _).const_mul β),
      integral_const_mul, integral_const_mul, integral_mul_const]
  -- the two moment integrals
  have hXn_eq : Xn = ((symDim (Al) n : ℂ))⁻¹ • symProjector (Al) n :=
    moment_formula Al n (by omega)
  have h54 := lemma54 Al n 1 hn hd le_rfl
  rw [jmUpper_one, Nat.ascFactorial_succ, Nat.ascFactorial_zero, add_zero, mul_one] at h54
  have hd0 : ((Fintype.card Al : ℂ) + n) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card Al : ℝ) + n := by positivity
    exact_mod_cast this.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsd : (symDim (Al) n : ℂ) ≠ 0 := by
    have : 0 < symDim (Al) n := by
      simp only [symDim, Fintype.card_fin]
      unfold symDimension; exact Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  unfold momentOp
  rw [hI, smul_sub, smul_smul, smul_smul, hXn_eq]
  have hTA : tensorAppend (((symDim (Al) n : ℂ))⁻¹ • symProjector (Al) n)
      (1 : Op (Word (Al) 1)) = ((symDim (Al) n : ℂ))⁻¹ • Z := by
    ext i j
    simp only [tensorAppend, Matrix.smul_apply, smul_eq_mul, hZ]
    ring
  rw [hTA, smul_smul]
  have hX1 : ((symDim (Al) n : ℂ) * α) • Xn1 =
      ((n : ℂ))⁻¹ • ((1 + permAction (jm (n + 1) (Fin.last n))) * Z) := by
    have : ((symDim (Al) n : ℂ) * α) =
        ((n : ℂ))⁻¹ * ((symDim (Al) n : ℂ) * (((Fintype.card Al + n : ℕ)) : ℂ)) := by
      rw [hα, hcard]
      push_cast
      field_simp
    rw [this, ← smul_smul]
    congr 1
    rw [h54, permAction_add, permAction_one]
  rw [hX1]
  have hc : (symDim (Al) n : ℂ) * β * ((symDim (Al) n : ℂ))⁻¹ = ((n : ℂ))⁻¹ := by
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

lemma traceFirst_jm {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (hn : 1 ≤ n) (ψ : Op (Word (Al) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Al) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (i i' : Word (Al) 1) :
    traceFirst n 1 (permAction (jm (n + 1) (Fin.last n)) *
        tensorAppend ψ (1 : Op (Word (Al) 1))) i i' =
      (n : ℂ) * marginal1 ψ (i 0) (i' 0) := by
  rw [permAction_jm_last, Finset.sum_mul]
  unfold traceFirst
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin n, ∑ z : Word (Al) n,
      ((permMatrix (a := Al) (n + 1) (Equiv.swap (Fin.castSucc j) (Fin.last n)) *
        tensorAppend ψ (1 : Op (Word (Al) 1)) : Op (Word (Al) (n + 1)))) (Fin.append z i)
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
lemma tensorAppend_perm_swap {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (a b : Fin (n + 1)) :
    tensorAppend (n := n + 1) (k := 1) (permMatrix (a := Al) (n + 1) (Equiv.swap a b))
      (1 : Op (Word (Al) 1)) =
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

lemma embed_jm {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} :
    tensorAppend (n := n + 1) (k := 1)
      (permAction (a := Al) (1 + jm (n + 1) (Fin.last n))) (1 : Op (Word (Al) 1)) =
      permAction (a := Al) (1 + jm (n + 2) ⟨n, by omega⟩) := by
  rw [permAction_add, permAction_one, permAction_add, permAction_one, tensorAppend_add_left,
    tensorAppend_one_one, permAction_jm_last, permAction_jm_mid, tensorAppend_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact tensorAppend_perm_swap (Fin.castSucc j) (Fin.last n)

lemma tensorAppend_assoc_one {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (A : Op (Word (Al) n)) :
    tensorAppend (n := n + 1) (k := 1) (tensorAppend A (1 : Op (Word (Al) 1)))
      (1 : Op (Word (Al) 1)) = tensorAppend (n := n) (k := 2) A (1 : Op (Word (Al) 2)) := by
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

lemma Y1_apply {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (P : Op (Al)) (x y : Word (Al) (n + 2)) :
    tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) P) (1 : Op (Word (Al) 1)) x y =
      (∏ t : Fin n, P (x (Fin.castAdd 2 t)) (y (Fin.castAdd 2 t))) *
        P (x (Fin.natAdd n 0)) (y (Fin.natAdd n 0)) *
        (1 : Op (Al)) (x (Fin.natAdd n 1)) (y (Fin.natAdd n 1)) := by
  simp only [tensorAppend, tensorPower]
  rw [Fin.prod_univ_castSucc, one_word1]
  simp only [ix1, ix2]
  rfl

/-- The integrand of `M^{(2)}_mom`, expanded. -/
lemma pointwise {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (u : Al → ℂ) (α β : ℂ) (x y : Word (Al) (n + 2)) :
    tensorAppend (n := n) (k := 2) (tensorPower n (MixedCloning.Optimal.pure u))
        (tensorPower 2 (α • MixedCloning.Optimal.pure u - β • (1 : Op (Al)))) x y =
      α ^ 2 * tensorPower (n + 2) (MixedCloning.Optimal.pure u) x y -
        α * β * (tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) (MixedCloning.Optimal.pure u))
            (1 : Op (Word (Al) 1)) x y +
          tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) (MixedCloning.Optimal.pure u))
            (1 : Op (Word (Al) 1)) (x ∘ τs n) (y ∘ τs n)) +
        β ^ 2 * tensorAppend (n := n) (k := 2) (tensorPower n (MixedCloning.Optimal.pure u))
          (1 : Op (Word (Al) 2)) x y := by
  set P := MixedCloning.Optimal.pure u with hP
  set A := ∏ t : Fin n, P (x (Fin.castAdd 2 t)) (y (Fin.castAdd 2 t)) with hA
  set p0 := P (x (Fin.natAdd n 0)) (y (Fin.natAdd n 0)) with hp0
  set p1 := P (x (Fin.natAdd n 1)) (y (Fin.natAdd n 1)) with hp1
  set δ0 := (1 : Op (Al)) (x (Fin.natAdd n 0)) (y (Fin.natAdd n 0)) with hδ0
  set δ1 := (1 : Op (Al)) (x (Fin.natAdd n 1)) (y (Fin.natAdd n 1)) with hδ1
  have hL : tensorAppend (n := n) (k := 2) (tensorPower n P)
      (tensorPower 2 (α • P - β • (1 : Op (Al)))) x y = A * ((α * p0 - β * δ0) * (α * p1 - β * δ1)) := by
    simp only [tensorAppend, tensorPower, Fin.prod_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    rfl
  have hT : tensorPower (n + 2) P x y = A * (p0 * p1) := by
    simp only [tensorPower]
    rw [Fin.prod_univ_add, Fin.prod_univ_two]
  have hY1 : tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) P) (1 : Op (Word (Al) 1)) x y =
      A * p0 * δ1 := Y1_apply P x y
  have hY1' : tensorAppend (n := n + 1) (k := 1) (tensorPower (n + 1) P) (1 : Op (Word (Al) 1))
      (x ∘ τs n) (y ∘ τs n) = A * p1 * δ0 := by
    rw [Y1_apply, hp1, hδ0, hA, one_apply, one_apply]
    simp only [Function.comp_apply, τs_castAdd, τs_zero, τs_one]
  have hY0 : tensorAppend (n := n) (k := 2) (tensorPower n P) (1 : Op (Word (Al) 2)) x y =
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

lemma S_mul_S {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} : permMatrix (a := Al) (n + 2) (τs n) * permMatrix (n + 2) (τs n) = 1 := by
  rw [MomentFormula.permMatrix_mul', Equiv.swap_mul_self, L54.p26_permMatrix_one]

lemma S_sandwich_apply {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (M : Op (Word (Al) (n + 2))) (x y : Word (Al) (n + 2)) :
    ((permMatrix (a := Al) (n + 2) (τs n) * M * permMatrix (n + 2) (τs n) :
      Op (Word (Al) (n + 2)))) x y = M (x ∘ τs n) (y ∘ τs n) := by
  rw [L57.mul_perm_apply', L57.perm_mul_apply, τs_symm]

lemma S_Z_S {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} :
    permMatrix (a := Al) (n + 2) (τs n) *
        tensorAppend (n := n) (k := 2) (symProjector (Al) n) (1 : Op (Word (Al) 2)) *
        permMatrix (n + 2) (τs n) =
      tensorAppend (n := n) (k := 2) (symProjector (Al) n) (1 : Op (Word (Al) 2)) := by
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

lemma S_eq_permAction {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} :
    permMatrix (a := Al) (n + 2) (τs n) =
      permAction (a := Al) (transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1))) := by
  rw [transp, permAction_perm, τs_eq]

end L56

open L54 L55 L57b L56 MomentFormula in
/-- Lemma 5.6 (p. 32): `M^{(2)}_mom = (1/n²)(X_{n+2}X_{n+1} + (n+1, n+2))(Π^n_sym ⊗ I^{⊗2}) − Lower_mom`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma56 (Al : Type) [Fintype Al] [DecidableEq Al] (n : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ Fintype.card Al) :
    momentOp (a := Al) n 2 =
      (((n : ℂ) ^ 2)⁻¹) • (permAction (jm (n + 2) (Fin.last (n + 1)) * jm (n + 2) ⟨n, by omega⟩ +
          transp ⟨n, by omega⟩ (Fin.last (n + 1))) *
        tensorAppend (symProjector (Al) n) (1 : Op (Word (Al) 2))) -
      lowerMom n := by
  have h : Nonempty (Al) := Fintype.card_pos_iff.mp (by omega)
  have hcard : (Fintype.card (Al) : ℂ) = (Fintype.card Al : ℂ) := rfl
  set α : ℂ := ((Fintype.card (Al) : ℂ) + n) / n with hα
  set β : ℂ := ((n : ℂ))⁻¹ with hβ
  set μ := uniformPure (Al) with hμ
  set D : ℂ := (symDim (Al) n : ℂ) with hD
  set X0 := opIntegral μ (fun u => tensorPower n (MixedCloning.Optimal.pure u)) with hX0
  set X1 := opIntegral μ (fun u => tensorPower (n + 1) (MixedCloning.Optimal.pure u)) with hX1
  set X2 := opIntegral μ (fun u => tensorPower (n + 2) (MixedCloning.Optimal.pure u)) with hX2
  set Y1 : Op (Word (Al) (n + 2)) :=
    tensorAppend (n := n + 1) (k := 1) X1 (1 : Op (Word (Al) 1)) with hY1
  set Y0 : Op (Word (Al) (n + 2)) :=
    tensorAppend (n := n) (k := 2) X0 (1 : Op (Word (Al) 2)) with hY0
  set S := permMatrix (a := Al) (n + 2) (τs n) with hS
  set Z := tensorAppend (n := n) (k := 2) (symProjector (Al) n) (1 : Op (Word (Al) 2))
    with hZ
  set J1 := jm (n + 2) (⟨n, by omega⟩ : Fin (n + 2)) with hJ1
  set J2 := jm (n + 2) (Fin.last (n + 1)) with hJ2
  set τ := transp (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) with hτ
  have hd0 : ((Fintype.card Al : ℂ) + n) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card Al : ℝ) + n := by positivity
    exact_mod_cast this.ne'
  have hd1 : ((Fintype.card Al : ℂ) + n + 1) ≠ 0 := by
    have : (0 : ℝ) < (Fintype.card Al : ℝ) + n + 1 := by positivity
    exact_mod_cast this.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hD0 : D ≠ 0 := by
    have : 0 < symDim (Al) n := by
      simp only [symDim, Fintype.card_fin]
      unfold symDimension; exact Nat.choose_pos (by omega)
    rw [hD]; exact_mod_cast this.ne'
  -- integrability
  have hint : ∀ (m : ℕ) (v w : Word (Al) m),
      Integrable (fun u : Al → ℂ => tensorPower m (MixedCloning.Optimal.pure u) v w) μ :=
    fun m v w => p53_integrable Al _ (contP Al m v w)
  -- (E1) the expansion of the moment operator
  have hE1 : momentOp (a := Al) n 2 =
      D • (α ^ 2 • X2 - (α * β) • (Y1 + S * Y1 * S) + β ^ 2 • Y0) := by
    unfold momentOp
    rw [← hD]
    congr 1
    ext x y
    have hg : ∀ u : Al → ℂ, gpsEst n u = α • MixedCloning.Optimal.pure u - β • (1 : Op (Al)) := by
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
  have hXn_eq : X0 = D⁻¹ • symProjector (Al) n := moment_formula Al n (by omega)
  have hE2 : D • Y0 = Z := by
    rw [hY0, hXn_eq, tensorAppend_smul_left, smul_smul, mul_inv_cancel₀ hD0, one_smul]
  -- (E3) the first mixed term
  have h54a := lemma54 Al n 1 hn (by omega) le_rfl
  rw [jmUpper_one, Nat.ascFactorial_succ, Nat.ascFactorial_zero, add_zero, mul_one] at h54a
  have hE3 : D • Y1 = (((Fintype.card Al : ℂ) + n))⁻¹ • (permAction (a := Al) (1 + J1) * Z) := by
    have hX1' : D • X1 = (((Fintype.card Al : ℂ) + n))⁻¹ •
        (permAction (a := Al) (1 + jm (n + 1) (Fin.last n)) *
          tensorAppend (symProjector (Al) n) (1 : Op (Word (Al) 1))) := by
      rw [← h54a, smul_smul]
      have : ((((Fintype.card Al + n : ℕ)) : ℂ))⁻¹ * (D * (((Fintype.card Al + n : ℕ)) : ℂ)) = D := by
        have hdn : (((Fintype.card Al + n : ℕ)) : ℂ) ≠ 0 := by push_cast; exact hd0
        field_simp
      push_cast at this ⊢
      rw [this]
    rw [hY1, ← tensorAppend_smul_left, hX1', tensorAppend_smul_left]
    congr 1
    have hm := tensorAppend_mul (permAction (a := Al) (1 + jm (n + 1) (Fin.last n)))
      (tensorAppend (symProjector (Al) n) (1 : Op (Word (Al) 1)))
      (1 : Op (Word (Al) 1)) (1 : Op (Word (Al) 1))
    rw [Matrix.one_mul] at hm
    rw [← hm, embed_jm, tensorAppend_assoc_one]
  -- (E4) the swapped mixed term
  have hSS : S * S = 1 := S_mul_S
  have hSZS : S * Z * S = Z := S_Z_S
  have hSP : ∀ x : MixedTomoReduction.SymAlg (n + 2), S * permAction (a := Al) x * S = permAction (τ * x * τ) := by
    intro x
    rw [hS, S_eq_permAction, ← p26_permAction_mul, ← p26_permAction_mul]
  have hE4 : D • (S * Y1 * S) = (((Fintype.card Al : ℂ) + n))⁻¹ • (permAction (a := Al) (1 + J2 - τ) * Z) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hE3, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc S * (permAction (a := Al) (1 + J1) * Z) * S
        = (S * permAction (a := Al) (1 + J1) * S) * (S * Z * S) := by
          rw [show (S * permAction (a := Al) (1 + J1) * S) * (S * Z * S) =
              S * permAction (a := Al) (1 + J1) * (S * S) * Z * S by
                simp only [Matrix.mul_assoc]]
          rw [hSS, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = permAction (a := Al) (1 + J2 - τ) * Z := by
          rw [hSP, hSZS, hτ, hJ1, hJ2, conj_jm]
  -- (E5) the top term
  have h54b := lemma54 Al n 2 hn (by omega) (by norm_num)
  rw [jmUpper_two] at h54b
  have hasc : ((Fintype.card Al + n).ascFactorial 2 : ℂ) = ((Fintype.card Al : ℂ) + n) * ((Fintype.card Al : ℂ) + n + 1) := by
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
    push_cast; ring
  have hE5 : D • X2 = (((Fintype.card Al : ℂ) + n) * ((Fintype.card Al : ℂ) + n + 1))⁻¹ •
      (permAction (a := Al) ((1 + J2) * (1 + J1)) * Z) := by
    have h' : (D * (((Fintype.card Al : ℂ) + n) * ((Fintype.card Al : ℂ) + n + 1))) • X2 =
        permAction (a := Al) ((1 + J2) * (1 + J1)) * Z := by
      rw [← hasc]; exact h54b
    rw [← h', smul_smul]
    congr 1
    field_simp
  -- (E6) the lower term
  have hE6 : lowerMom (a := Al) n = ((((Fintype.card Al : ℂ) + n) / (n : ℂ) ^ 2)) • (D • X2) := by
    unfold lowerMom
    rw [smul_smul, hcard]
  -- linear bookkeeping
  have hLadd : ∀ x y : MixedTomoReduction.SymAlg (n + 2), permAction (a := Al) (x + y) * Z =
      permAction (a := Al) x * Z + permAction (a := Al) y * Z := by
    intro x y; rw [permAction_add, Matrix.add_mul]
  have hLsub : ∀ x y : MixedTomoReduction.SymAlg (n + 2), permAction (a := Al) (x - y) * Z =
      permAction (a := Al) x * Z - permAction (a := Al) y * Z := by
    intro x y; rw [p26_permAction_eq, map_sub, ← p26_permAction_eq, ← p26_permAction_eq,
      Matrix.sub_mul]
  have hLsmul : ∀ (c : ℂ) (x : MixedTomoReduction.SymAlg (n + 2)), permAction (a := Al) (c • x) * Z =
      c • (permAction (a := Al) x * Z) := by
    intro c x; rw [p26_permAction_smul, Matrix.smul_mul]
  have hLone : permAction (a := Al) (1 : MixedTomoReduction.SymAlg (n + 2)) * Z = Z := by
    rw [permAction_one, Matrix.one_mul]
  -- the scalar identities
  have hαc : α = ((Fintype.card Al : ℂ) + n) / n := by rw [hα, hcard]
  have hc1 : α ^ 2 * (((Fintype.card Al : ℂ) + n) * ((Fintype.card Al : ℂ) + n + 1))⁻¹ +
      ((Fintype.card Al : ℂ) + n) / (n : ℂ) ^ 2 * (((Fintype.card Al : ℂ) + n) * ((Fintype.card Al : ℂ) + n + 1))⁻¹ = ((n : ℂ) ^ 2)⁻¹ := by
    rw [hαc]; field_simp
  have hc2 : α * β * (((Fintype.card Al : ℂ) + n))⁻¹ = ((n : ℂ) ^ 2)⁻¹ := by
    rw [hαc, hβ]; field_simp
  have hc3 : β ^ 2 = ((n : ℂ) ^ 2)⁻¹ := by rw [hβ]; field_simp
  -- the group-algebra identity
  have hK : (1 + J2) * (1 + J1) - ((1 + J1) + (1 + J2 - τ)) + 1 = J2 * J1 + τ := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    abel
  have key : momentOp (a := Al) n 2 + lowerMom n =
      ((n : ℂ) ^ 2)⁻¹ • (permAction (a := Al) (J2 * J1 + τ) * Z) := by
    rw [hE1, hE6]
    have e1 : D • (α ^ 2 • X2 - (α * β) • (Y1 + S * Y1 * S) + β ^ 2 • Y0) =
        α ^ 2 • (D • X2) - (α * β) • (D • Y1 + D • (S * Y1 * S)) + β ^ 2 • (D • Y0) := by
      simp only [smul_add, smul_sub]
      rw [smul_comm D (α ^ 2) X2, smul_comm D (α * β) Y1, smul_comm D (α * β) (S * Y1 * S),
        smul_comm D (β ^ 2) Y0]
    have hT : permAction (a := Al) ((1 + J2) * (1 + J1) - ((1 + J1) + (1 + J2 - τ)) + 1) * Z =
        permAction (a := Al) ((1 + J2) * (1 + J1)) * Z -
          (permAction (a := Al) (1 + J1) * Z + permAction (a := Al) (1 + J2 - τ) * Z) + Z := by
      rw [hLadd ((1 + J2) * (1 + J1) - ((1 + J1) + (1 + J2 - τ))) 1,
        hLsub ((1 + J2) * (1 + J1)) ((1 + J1) + (1 + J2 - τ)), hLadd (1 + J1) (1 + J2 - τ), hLone]
    rw [e1, hE2, hE3, hE4, hE5, ← hK, hT]
    set a := permAction (a := Al) ((1 + J2) * (1 + J1)) * Z
    set b := permAction (a := Al) (1 + J1) * Z
    set c := permAction (a := Al) (1 + J2 - τ) * Z
    set c₂ : ℂ := (((Fintype.card Al : ℂ) + n) * ((Fintype.card Al : ℂ) + n + 1))⁻¹
    set e : ℂ := (((Fintype.card Al : ℂ) + n))⁻¹
    have hfin : α ^ 2 • (c₂ • a) - (α * β) • (e • b + e • c) + β ^ 2 • Z +
        (((Fintype.card Al : ℂ) + n) / (n : ℂ) ^ 2) • (c₂ • a) =
        (α ^ 2 * c₂ + ((Fintype.card Al : ℂ) + n) / (n : ℂ) ^ 2 * c₂) • a - (α * β * e) • (b + c) + β ^ 2 • Z := by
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

lemma caseB {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (hn : 1 ≤ n) (ψ : Op (Word (Al) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Al) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (j : Fin n) (w w' : Word (Al) 2) :
    traceFirst n 2 (permMatrix (a := Al) (n + 2)
        (Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        tensorAppend ψ (1 : Op (Word (Al) 2))) w w' =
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

lemma caseC {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (hn : 1 ≤ n) (ψ : Op (Word (Al) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Al) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (j : Fin n) (w w' : Word (Al) 2) :
    traceFirst n 2 (permMatrix (a := Al) (n + 2)
        (Equiv.swap (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) *
          Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        tensorAppend ψ (1 : Op (Word (Al) 2))) w w' =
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

lemma caseD {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (ψ : Op (Word (Al) n)) (w w' : Word (Al) 2) :
    traceFirst n 2 (permMatrix (a := Al) (n + 2) (τs n) *
        tensorAppend ψ (1 : Op (Word (Al) 2))) w w' = ψ.trace * swapOp (Al) w w' := by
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

lemma caseA {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (ψ : Op (Word (Al) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Al) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (i j : Fin n) (hij : i ≠ j) (w w' : Word (Al) 2) :
    traceFirst n 2 (permMatrix (a := Al) (n + 2)
        (Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        tensorAppend ψ (1 : Op (Word (Al) 2))) w w' = marginal 2 ψ w w' := by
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

lemma trace_JJ {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (hn : 1 ≤ n) (ψ : Op (Word (Al) n))
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (x y : Word (Al) n), ψ (x ∘ σ) (y ∘ σ) = ψ x y)
    (w w' : Word (Al) 2) :
    traceFirst n 2 (permAction (a := Al) (jm (n + 2) (Fin.last (n + 1)) * jm (n + 2) ⟨n, by omega⟩ +
        transp ⟨n, by omega⟩ (Fin.last (n + 1))) * tensorAppend ψ (1 : Op (Word (Al) 2))) w w' =
      ((n : ℂ) * ((n : ℂ) - 1)) * marginal 2 ψ w w' +
        (n : ℂ) * ((if w 1 = w' 0 then 1 else 0) * marginal1 ψ (w 0) (w' 1)) +
        (n : ℂ) * ((if w 0 = w' 1 then 1 else 0) * marginal1 ψ (w 1) (w' 0)) +
        ψ.trace * swapOp (Al) w w' := by
  set M := tensorAppend ψ (1 : Op (Word (Al) 2)) with hM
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
  have hB : ∀ j : Fin n, traceFirst n 2 (permMatrix (a := Al) (n + 2)
      (Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        M) w w' = (if w 1 = w' 0 then 1 else 0) * marginal1 ψ (w 0) (w' 1) :=
    fun j => caseB hn ψ hinv j w w'
  have hA : ∀ i j : Fin n, i ≠ j → traceFirst n 2 (permMatrix (a := Al) (n + 2)
      (Equiv.swap (Fin.castAdd 2 i) (Fin.natAdd n 1) * Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) *
        M) w w' = marginal 2 ψ w w' := fun i j hij => caseA ψ hinv i j hij w w'
  have hC : ∀ j : Fin n, traceFirst n 2 (permMatrix (a := Al) (n + 2)
      (Equiv.swap (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) *
        Equiv.swap (Fin.castAdd 2 j) (Fin.natAdd n 0)) * M) w w' =
      (if w 0 = w' 1 then 1 else 0) * marginal1 ψ (w 1) (w' 0) := fun j => caseC hn ψ hinv j w w'
  have hD : traceFirst n 2 (permMatrix (a := Al) (n + 2) (τs n) * M) w w' =
      ψ.trace * swapOp (Al) w w' := caseD ψ w w'
  have hrow : ∀ i : Fin n, ∑ j : Fin n, traceFirst n 2 (permMatrix (a := Al) (n + 2)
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
  rw [show permMatrix (a := Al) (n + 2) (Equiv.swap (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)))
      = permMatrix (n + 2) (τs n) from rfl, hD]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- A swap-symmetric operator whose realignment is a positive semidefinite Gram matrix is a sum of
Hermitian squares. -/
lemma sos_of_gram {Al : Type} [Fintype Al] [DecidableEq Al] (L : Op (Word (Al) 2))
    (G : Matrix (Al × Al) (Al × Al) ℂ) (hG : G.PosSemidef)
    (hLG : ∀ w w' : Word (Al) 2, L w w' = G (w 0, w' 0) (w' 1, w 1))
    (hsym : ∀ w w' : Word (Al) 2, L w w' = L (w ∘ Equiv.swap 0 1) (w' ∘ Equiv.swap 0 1)) :
    L ∈ SoS (Al) := by
  classical
  have hH := hG.1
  set U := hH.eigenvectorUnitary with hU
  set lam := hH.eigenvalues with hlam
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => hG.eigenvalues_nonneg k
  have hspec : ∀ p q, G p q = ∑ k, (U : Matrix (Al × Al) (Al × Al) ℂ) p k *
      ((lam k : ℝ) : ℂ) * star ((U : Matrix (Al × Al) (Al × Al) ℂ) q k) := by
    intro p q
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, Matrix.star_apply]
    rfl
  set Y : Fin (Fintype.card (Al × Al)) → Op (Al) := fun t a b =>
    ((Real.sqrt (lam ((Fintype.equivFin (Al × Al)).symm t)) : ℝ) : ℂ) *
      (U : Matrix (Al × Al) (Al × Al) ℂ) (a, b) ((Fintype.equivFin (Al × Al)).symm t) with hY
  have hG' : ∀ p q, G p q = ∑ t : Fin (Fintype.card (Al × Al)), Y t p.1 p.2 * star (Y t q.1 q.2) := by
    intro p q
    rw [hspec, ← (Fintype.equivFin (Al × Al)).symm.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hY, Prod.mk.eta, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (lam ((Fintype.equivFin (Al × Al)).symm t)) : ℝ) : ℂ) *
        ((Real.sqrt (lam ((Fintype.equivFin (Al × Al)).symm t)) : ℝ) : ℂ) = ((lam ((Fintype.equivFin (Al × Al)).symm t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 _)]
    rw [← hsq]
    ring
  have hL1 : ∀ w w' : Word (Al) 2, L w w' = ∑ t, tensor2 (Y t) (Y t)ᴴ w w' := by
    intro w w'
    rw [hLG, hG']
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [tensor2, conjTranspose_apply]
  have hL2 : ∀ w w' : Word (Al) 2, L w w' = ∑ t, tensor2 (Y t)ᴴ (Y t) w w' := by
    intro w w'
    rw [hsym, hL1]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [tensor2, conjTranspose_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
  set A : Fin (Fintype.card (Al × Al)) → Op (Al) := fun t => ((1 : ℂ) / 2) • (Y t + (Y t)ᴴ) with hA
  set B : Fin (Fintype.card (Al × Al)) → Op (Al) := fun t => (-(Complex.I / 2)) • (Y t - (Y t)ᴴ) with hB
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
  have hL : ∀ w w' : Word (Al) 2, L w w' =
      ∑ t, (tensor2 (A t) (A t) w w' + tensor2 (B t) (B t) w w') := by
    intro w w'
    have h2 : (2 : ℂ) * L w w' = ∑ t, 2 * (tensor2 (A t) (A t) w w' + tensor2 (B t) (B t) w w') := by
      rw [two_mul]
      nth_rewrite 1 [hL1]
      rw [hL2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => hAB t w w'
    rw [← Finset.mul_sum] at h2
    exact mul_left_cancel₀ two_ne_zero h2
  refine ⟨Fintype.card (Al × Al) + Fintype.card (Al × Al), fun _ => 1, Fin.append A B, fun t => ⟨zero_le_one, ?_⟩, ?_⟩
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

lemma trace_tP_nonneg {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (ψ : Op (Word (Al) n)) (hψ : ψ.PosSemidef) (u : Al → ℂ) :
    0 ≤ (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace := by
  set v : Word (Al) n → ℂ := fun i => ∏ t, u (i t) with hv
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

lemma pure_herm {Al : Type} [Fintype Al] [DecidableEq Al] (u : Al → ℂ) (a b : Al) :
    star (MixedCloning.Optimal.pure u b a) = MixedCloning.Optimal.pure u a b := by
  simp only [MixedCloning.Optimal.pure, star_mul', Complex.star_def, Complex.conj_conj]
  ring

lemma pointwise_lower {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (ψ : Op (Word (Al) n)) (P : Op (Al)) (w w' : Word (Al) 2) :
    ∑ z : Word (Al) n, ∑ v : Word (Al) (n + 2),
      tensorPower (n + 2) P (Fin.append z w) v * tensorAppend ψ (1 : Op (Word (Al) 2)) v (Fin.append z w') =
      (tensorPower n P * ψ).trace * (P (w 0) (w' 0) * P (w 1) (w' 1)) := by
  have hsplit : ∀ z : Word (Al) n, ∑ v : Word (Al) (n + 2),
      tensorPower (n + 2) P (Fin.append z w) v * tensorAppend ψ (1 : Op (Word (Al) 2)) v (Fin.append z w') =
      ∑ v₁ : Word (Al) n, tensorPower n P z v₁ * ψ v₁ z * (P (w 0) (w' 0) * P (w 1) (w' 1)) := by
    intro z
    rw [← (p53_split (Al) n 2).symm.sum_comp, Fintype.sum_prod_type]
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

lemma contF {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (ψ : Op (Word (Al) n)) :
    Continuous fun u : Al → ℂ => (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace := by
  simp only [Matrix.trace, Matrix.diag, mul_apply]
  unfold tensorPower MixedCloning.Optimal.pure
  fun_prop

lemma contPure {Al : Type} [Fintype Al] [DecidableEq Al] (a b : Al) :
    Continuous fun u : Al → ℂ => MixedCloning.Optimal.pure u a b := by
  unfold MixedCloning.Optimal.pure
  fun_prop

/-- `Lower_mom` traced against a symmetric state lies in `SoS(Al)`. -/
lemma lower_sos {Al : Type} [Fintype Al] [DecidableEq Al] {n : ℕ} (hd : 1 ≤ Fintype.card Al) (hn : 1 ≤ n) (ψ : Op (Word (Al) n)) (hψ : ψ.PosSemidef) :
    traceFirst n 2 (lowerMom (a := Al) n * tensorAppend ψ (1 : Op (Word (Al) 2))) ∈ SoS (Al) := by
  set μ := uniformPure (Al) with hμ
  set c : ℂ := (((Fintype.card (Al) : ℂ) + n) / (n : ℂ) ^ 2) * (symDim (Al) n : ℂ) with hc
  set f : (Al → ℂ) → ℂ := fun u => (tensorPower n (MixedCloning.Optimal.pure u) * ψ).trace with hf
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
    have : (0 : ℝ) ≤ (((Fintype.card (Al) : ℝ) + n) / (n : ℝ) ^ 2) * (symDim (Al) n : ℝ) := by
      positivity
    have e : c = (((((Fintype.card (Al) : ℝ) + n) / (n : ℝ) ^ 2) * (symDim (Al) n : ℝ) : ℝ) : ℂ) := by
      rw [hc]; push_cast; ring
    rw [← hc, e]
    exact Complex.zero_le_real.mpr this
  have hcs : star c = c := by
    rw [hc]; simp [Complex.ext_iff]
  have hint : ∀ (a b e g : Al), Integrable (fun u => f u *
      (MixedCloning.Optimal.pure u a b * star (MixedCloning.Optimal.pure u e g))) μ := by
    intro a b e g
    apply p53_integrable
    have h1 := contF ψ
    have h2 := contPure a b
    have h3 := (contPure (Al := Al) e g).star
    exact h1.mul (h2.mul h3)
  -- the entries of the traced lower term
  have happly : ∀ w w' : Word (Al) 2,
      traceFirst n 2 (lowerMom (a := Al) n * tensorAppend ψ (1 : Op (Word (Al) 2))) w w' =
        c * ∫ u, f u * (MixedCloning.Optimal.pure u (w 0) (w' 0) *
          MixedCloning.Optimal.pure u (w 1) (w' 1)) ∂μ := by
    intro w w'
    unfold lowerMom
    rw [Matrix.smul_mul]
    simp only [traceFirst, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← hc]
    congr 1
    simp only [mul_apply, opIntegral]
    have hexch : ∀ z : Word (Al) n, ∑ v : Word (Al) (n + 2),
        (∫ u, tensorPower (n + 2) (MixedCloning.Optimal.pure u) (Fin.append z w) v ∂uniformPure (Al)) *
          tensorAppend ψ (1 : Op (Word (Al) 2)) v (Fin.append z w') =
        ∫ u, ∑ v : Word (Al) (n + 2), tensorPower (n + 2) (MixedCloning.Optimal.pure u) (Fin.append z w) v *
          tensorAppend ψ (1 : Op (Word (Al) 2)) v (Fin.append z w') ∂uniformPure (Al) := by
      intro z
      rw [integral_finsetSum _ (fun v _ => (p53_integrable Al _ (contP Al (n + 2) _ _)).mul_const _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_mul_const]
    simp only [hexch]
    rw [← integral_finsetSum _ (fun z _ => integrable_finsetSum _
      (fun v _ => (p53_integrable Al _ (contP Al (n + 2) _ _)).mul_const _))]
    congr 1
    funext u
    rw [pointwise_lower]
  set G : Matrix (Al × Al) (Al × Al) ℂ := fun p q =>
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

lemma t2_swap_left {Al : Type} [Fintype Al] [DecidableEq Al] (A : Op (Al)) (w w' : Word (Al) 2) :
    (tensor2 A (1 : Op (Al)) * swapOp (Al)) w w' =
      (if w 1 = w' 0 then 1 else 0) * A (w 0) (w' 1) := by
  unfold swapOp
  rw [L57.mul_perm_apply']
  simp only [tensor2, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, one_apply]
  ring

lemma t2_swap_right {Al : Type} [Fintype Al] [DecidableEq Al] (A : Op (Al)) (w w' : Word (Al) 2) :
    (tensor2 (1 : Op (Al)) A * swapOp (Al)) w w' =
      (if w 0 = w' 1 then 1 else 0) * A (w 1) (w' 0) := by
  unfold swapOp
  rw [L57.mul_perm_apply']
  simp only [tensor2, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, one_apply]

end L58


namespace P53G

/-- Every continuous function is integrable for the uniform measure on unit vectors. -/
lemma p53_integrable (Al : Type) [Fintype Al] [DecidableEq Al] (g : (Al → ℂ) → ℂ) (hg : Continuous g) :
    Integrable g (uniformPure (Al)) := by
  unfold uniformPure
  split_ifs with h
  · rw [integrable_map_measure hg.aestronglyMeasurable (continuous_orbit _ _).aemeasurable]
    exact (hg.comp (continuous_orbit _ _)).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  · exact integrable_zero_measure

lemma p53_contP (Al : Type) [Fintype Al] [DecidableEq Al] (n : ℕ) (p q : Word (Al) n) :
    Continuous (fun u : Al → ℂ => tensorPower n (MixedCloning.Optimal.pure u) p q) := by
  unfold tensorPower MixedCloning.Optimal.pure
  fun_prop

lemma p53_contG (Al : Type) [Fintype Al] [DecidableEq Al] (n k : ℕ) (p q : Word (Al) k) :
    Continuous (fun u : Al → ℂ => tensorPower k (gpsEst n u) p q) := by
  unfold tensorPower gpsEst MixedCloning.Optimal.pure
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- `tr(A B)` is real for Hermitian `A`, `B`. -/
lemma p53_trace_real {a : Type} [Fintype a] (A B : Matrix a a ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (((A * B).trace).re : ℂ) = (A * B).trace := by
  have h : star ((A * B).trace) = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have him := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at him
    linarith

lemma p53_tensorPower_herm {a : Type} [Fintype a] (n : ℕ) (u : a → ℂ) :
    (tensorPower n (MixedCloning.Optimal.pure u)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tensorPower, MixedCloning.Optimal.pure]
  rw [star_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp [mul_comm]

/-- `Word a (n + k) ≃ Word a n × Word a k`. -/
def p53_split (a : Type) (n k : ℕ) : Word a (n + k) ≃ Word a n × Word a k where
  toFun c := (fun t => c (Fin.castAdd k t), fun t => c (Fin.natAdd n t))
  invFun p := Fin.append p.1 p.2
  left_inv c := Fin.append_castAdd_natAdd
  right_inv p := by
    ext t
    · simp [Fin.append_left]
    · simp [Fin.append_right]


/-- Proposition 5.3 (p. 31): `E σ̂_v^{⊗k} = tr_{1…n}(M^{(k)}_mom · ψ_sym ⊗ I_d^{⊗k})`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem prop53 (Al : Type) [Fintype Al] [DecidableEq Al] (n k : ℕ) (hd : 1 ≤ Fintype.card Al) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ψ : Op (Word (Al) n)) (hψ : IsSymState n ψ) :
    hayashiMean n ψ (fun v => tensorPower k (gpsEst n v)) =
      traceFirst n k (momentOp n k * tensorAppend ψ (1 : Op (Word (Al) k))) := by
  have hherm : ψ.IsHermitian := hψ.1.1.isHermitian
  ext i j
  -- the common integrand
  set F : (Al → ℂ) → ℂ := fun u => (symDim (Al) n : ℂ) *
    ((∑ z : Word (Al) n, ∑ c : Word (Al) n,
      tensorPower n (MixedCloning.Optimal.pure u) z c * ψ c z) *
        tensorPower k (gpsEst n u) i j) with hF
  have hL : hayashiMean n ψ (fun v => tensorPower k (gpsEst n v)) i j =
      ∫ u, F u ∂(uniformPure (Al)) := by
    unfold hayashiMean opIntegral
    congr 1
    funext u
    simp only [Matrix.smul_apply, smul_eq_mul, hayashiWeight, hF]
    push_cast
    rw [p53_trace_real _ _ (p53_tensorPower_herm n u) hherm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    ring
  have hR : traceFirst n k (momentOp n k * tensorAppend ψ (1 : Op (Word (Al) k))) i j =
      ∫ u, F u ∂(uniformPure (Al)) := by
    -- expand the right-hand side
    have hstep1 : traceFirst n k (momentOp n k * tensorAppend ψ (1 : Op (Word (Al) k))) i j =
        ∑ z : Word (Al) n, ∑ c : Word (Al) n,
          ((symDim (Al) n : ℂ) * ∫ u, tensorPower n (MixedCloning.Optimal.pure u) z c *
            tensorPower k (gpsEst n u) i j ∂(uniformPure (Al))) * ψ c z := by
      unfold traceFirst
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_apply]
      have hA : ∀ (c : Word (Al) n) (c2 : Word (Al) k),
          (fun t => Fin.append c c2 (Fin.castAdd k t)) = c :=
        fun c c2 => funext fun t => Fin.append_left c c2 t
      have hB : ∀ (c : Word (Al) n) (c2 : Word (Al) k),
          (fun t => Fin.append c c2 (Fin.natAdd n t)) = c2 :=
        fun c c2 => funext fun t => Fin.append_right c c2 t
      rw [← (p53_split (Al) n k).symm.sum_comp]
      simp only [p53_split, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_prod_type]
      dsimp only
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [momentOp, opIntegral, Matrix.smul_apply, smul_eq_mul, tensorAppend, hA, hB]
        rw [Matrix.one_apply]
        simp only [hB]
        rw [if_pos trivial, mul_one]
      · intro c2 _ hc2
        simp only [tensorAppend, hA, hB]
        rw [Matrix.one_apply]
        simp only [hB]
        rw [if_neg hc2, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep1]
    -- move the finite sums inside the integral
    have hint : ∀ z c : Word (Al) n, Integrable (fun u => (symDim (Al) n : ℂ) *
        (tensorPower n (MixedCloning.Optimal.pure u) z c * tensorPower k (gpsEst n u) i j) *
          ψ c z) (uniformPure (Al)) := by
      intro z c
      apply p53_integrable
      exact ((continuous_const.mul ((p53_contP Al n z c).mul (p53_contG Al n k i j))).mul
        continuous_const)
    have hF' : F = fun u => ∑ z : Word (Al) n, ∑ c : Word (Al) n,
        (symDim (Al) n : ℂ) *
          (tensorPower n (MixedCloning.Optimal.pure u) z c * tensorPower k (gpsEst n u) i j) *
            ψ c z := by
      funext u
      simp only [hF, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hF', integral_finsetSum]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [integral_mul_const, integral_const_mul]
      · intro c _
        exact hint z c
    · intro z _
      exact integrable_finsetSum _ (fun c _ => hint z c)
  rw [hL, hR]

end P53G

open L54 L55 L57b MomentFormula in
/-- Lemma 5.7 (p. 33): `E[σ̂_v] = (ψ_sym)₁`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem G57 (Al : Type) [Fintype Al] [DecidableEq Al] (n : ℕ) (hd : 1 ≤ Fintype.card Al) (hn : 1 ≤ n) (ψ : Op (Word (Al) n))
    (hψ : IsSymState n ψ) :
    hayashiMean n ψ (gpsEst n) = marginal1 ψ := by
  obtain ⟨hdens, hsym⟩ := hψ
  have hH : ψᴴ = ψ := hdens.1.isHermitian.eq
  have hP : ∀ σ : Equiv.Perm (Fin n), permMatrix n σ * ψ = ψ := by
    intro σ
    rw [← hsym, ← Matrix.mul_assoc, WTB.wtb_perm_mul_symProjector]
  have hinv := L57.sym_invariant ψ hP hH
  have h53 := P53G.prop53 Al n 1 hd hn le_rfl ψ ⟨hdens, hsym⟩
  rw [lemma55 Al n hn hd, Matrix.smul_mul, Matrix.mul_assoc, tensorAppend_mul, hsym,
    Matrix.one_mul] at h53
  ext x y
  have hxy := congrFun (congrFun h53 (fun _ => x)) (fun _ => y)
  have hL : hayashiMean n ψ (fun v => tensorPower 1 (gpsEst n v)) (fun _ => x) (fun _ => y) =
      hayashiMean n ψ (gpsEst n) x y := by
    unfold hayashiMean opIntegral
    congr 1
    funext u
    simp only [Matrix.smul_apply, L55.tP_one_reg]
  rw [hL] at hxy
  rw [hxy]
  have hR : traceFirst n 1 (((n : ℂ)⁻¹) • (permAction (jm (n + 1) (Fin.last n)) *
      tensorAppend ψ (1 : Op (Word (Al) 1)))) (fun _ => x) (fun _ => y) =
      ((n : ℂ)⁻¹) * traceFirst n 1 (permAction (jm (n + 1) (Fin.last n)) *
      tensorAppend ψ (1 : Op (Word (Al) 1))) (fun _ => x) (fun _ => y) := by
    unfold traceFirst
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hR, traceFirst_jm hn ψ hinv]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

open L54 L55 L57b L56 L58 MomentFormula in
/-- Lemma 5.8 (p. 34): the second moment of `σ̂_v` on a symmetric state, remainder in `SoS(Al)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem G58 (Al : Type) [Fintype Al] [DecidableEq Al] (n : ℕ) (hd : 1 ≤ Fintype.card Al) (hn : 1 ≤ n) (ψ : Op (Word (Al) n))
    (hψ : IsSymState n ψ) :
    ∃ Lower ∈ SoS (Al),
      hayashiMean n ψ (fun v => tensor2 (gpsEst n v) (gpsEst n v)) =
        (((n : ℂ) - 1) / n) • marginal 2 ψ +
          ((n : ℂ)⁻¹) • ((tensor2 (marginal1 ψ) 1 + tensor2 1 (marginal1 ψ)) * swapOp (Al)) +
          (((n : ℂ) ^ 2)⁻¹) • swapOp (Al) - Lower := by
  obtain ⟨hdens, hsym⟩ := hψ
  have hH : ψᴴ = ψ := hdens.1.isHermitian.eq
  have hP : ∀ σ : Equiv.Perm (Fin n), permMatrix n σ * ψ = ψ := by
    intro σ
    rw [← hsym, ← Matrix.mul_assoc, WTB.wtb_perm_mul_symProjector]
  have hinv := L57.sym_invariant ψ hP hH
  refine ⟨traceFirst n 2 (lowerMom (a := Al) n * tensorAppend ψ (1 : Op (Word (Al) 2))),
    lower_sos hd hn ψ hdens.1, ?_⟩
  have h53 := P53G.prop53 Al n 2 hd hn (by norm_num) ψ ⟨hdens, hsym⟩
  rw [lemma56 Al n hn hd] at h53
  have hT2 : (fun v : Al → ℂ => tensor2 (gpsEst n v) (gpsEst n v)) =
      fun v : Al → ℂ => tensorPower 2 (gpsEst n v) := by
    funext v
    ext i j
    simp [tensor2, tensorPower, Fin.prod_univ_two]
  rw [hT2, h53]
  set M := tensorAppend ψ (1 : Op (Word (Al) 2)) with hM
  set Z := tensorAppend (n := n) (k := 2) (symProjector (Al) n) (1 : Op (Word (Al) 2)) with hZ
  have hZM : Z * M = M := by
    rw [hZ, hM, tensorAppend_mul, hsym, Matrix.one_mul]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hZM]
  have htf_sub : ∀ X Y : Op (Word (Al) (n + 2)),
      traceFirst n 2 (X - Y) = traceFirst n 2 X - traceFirst n 2 Y := by
    intro X Y; ext i j; simp only [traceFirst, Matrix.sub_apply, Finset.sum_sub_distrib]
  have htf_smul : ∀ (c : ℂ) (X : Op (Word (Al) (n + 2))),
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



section L62part
open Classical

namespace MixedTomoReduction

/-- Cells of a diagram in `partitions n d` lie in the box `[0, d) × [0, n)`. -/
lemma l62_cells_box {n d : ℕ} (L : YoungDiagram) (hL : L ∈ partitions n d) :
    ∀ c ∈ L.cells, c.1 < d ∧ c.2 < n := by
  unfold partitions at hL
  rw [Finset.mem_filter] at hL
  have h1 := hL.1
  unfold diagramsInBox at h1
  obtain ⟨S, hS, hLS⟩ := Finset.mem_biUnion.mp h1
  by_cases hs : IsLowerSet (S : Set (ℕ × ℕ))
  · rw [dif_pos hs, Finset.mem_singleton] at hLS
    intro c hc
    have hc' : c ∈ S := by rw [hLS] at hc; exact hc
    have := Finset.mem_powerset.mp hS hc'
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at this
    exact this
  · rw [dif_neg hs] at hLS
    exact absurd hLS (Finset.notMem_empty _)

lemma l62_height_le {n d : ℕ} (L : YoungDiagram) (hL : L ∈ partitions n d) : height L ≤ d := by
  unfold height
  by_contra h
  push Not at h
  have hmem : (d, 0) ∈ L := YoungDiagram.mem_iff_lt_colLen.mpr h
  exact absurd (l62_cells_box L hL (d, 0) hmem).1 (lt_irrefl d)

lemma l62_height_pos {n d : ℕ} (hn : 1 ≤ n) (L : YoungDiagram) (hL : L ∈ partitions n d) :
    1 ≤ height L := by
  unfold partitions at hL
  rw [Finset.mem_filter] at hL
  have hcard : L.cells.card = n := hL.2
  have hne : L.cells.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨c, hc⟩ := hne
  have h00 : (0, 0) ∈ L := L.isLowerSet (show (0, 0) ≤ c from ⟨Nat.zero_le _, Nat.zero_le _⟩) hc
  have := YoungDiagram.mem_iff_lt_colLen.mp h00
  unfold height
  omega

/-- Tracing out the `B` registers after `(U₁ ⊗ U₂)† · X · (U₁ ⊗ U₂)` is `U₁† tr_B(X) U₁`. -/
lemma l62_partialTrace_conj {d ℓ n : ℕ} (T₁ : SchurTransform d n) (T₂ : SchurTransform ℓ n)
    (X : Op (SchurIdx d n × SchurIdx ℓ n)) :
    partialTrace n ((doubleU T₁ T₂).conjTranspose * X * doubleU T₁ T₂) =
      T₁.U.conjTranspose * traceB1 X * T₁.U := by
  have hco : ∀ b b' : SchurIdx ℓ n,
      ∑ z : Word (Fin ℓ) n, star (T₂.U b z) * T₂.U b' z = if b' = b then 1 else 0 := by
    intro b b'
    have h := congrFun (congrFun T₂.coisometry b') b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm]
  ext i j
  rw [partialTrace]
  have hentry : ∀ z : Word (Fin ℓ) n,
      ((doubleU T₁ T₂).conjTranspose * X * doubleU T₁ T₂) (fun t => (i t, z t))
        (fun t => (j t, z t)) =
      ∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (star (T₂.U q.2 z) * T₂.U p.2 z) := by
    intro z
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.conjTranspose_apply]
    show star (T₁.U q.1 i * T₂.U q.2 z) * X q p * (T₁.U p.1 j * T₂.U p.2 z) = _
    rw [star_mul']
    ring
  rw [Finset.sum_congr rfl fun z _ => hentry z]
  rw [Finset.sum_comm]
  have h3 : (∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ z : Word (Fin ℓ) n,
      ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (star (T₂.U q.2 z) * T₂.U p.2 z)) =
      ∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (if p.2 = q.2 then 1 else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, hco]
  rw [h3]
  -- RHS
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, traceB1]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl, mul_one]
  · intro c _ hc
    rw [if_neg (Ne.symm hc), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma l62_conj_sum {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] (A : Matrix β α ℂ)
    (B : Matrix α β ℂ) (c : ι → ℝ) (X : ι → Matrix α α ℂ) :
    A * (∑ L, c L • X L) * B = ∑ L, c L • (A * X L * B) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma l62_marginal_sum {ι a : Type} [Fintype ι] [Fintype a] {n : ℕ} (k : ℕ) (c : ι → ℝ)
    (X : ι → Op (Word a n)) :
    marginal k (∑ L, c L • X L) = ∑ L, c L • marginal k (X L) := by
  ext i j
  simp only [marginal, Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

/-- `tr_{k+1 … n} ρ^{⊗n} = ρ^{⊗k}` for a trace-one `ρ`. -/
lemma l62_marginal_tensorPower {d n k : ℕ} (hkn : k ≤ n) (ρ : Op (Fin d)) (htr : ρ.trace = 1) :
    marginal k (tensorPower n ρ) = tensorPower k ρ := by
  ext i j
  simp only [marginal, tensorPower]
  have hsplit : ∀ z : Word (Fin d) (n - k),
      (∏ t : Fin n, ρ (joinAt k i z t) (joinAt k j z t)) =
        (∏ t : Fin k, ρ (i t) (j t)) * ∏ s : Fin (n - k), ρ (z s) (z s) := by
    intro z
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn))
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      have ha : (e (Sum.inl a)).val = a.val := rfl
      have hlt : (e (Sum.inl a)).val < k := by rw [ha]; exact a.isLt
      simp only [joinAt, dif_pos hlt]
      rfl
    · refine Finset.prod_congr rfl fun b _ => ?_
      have hb : (e (Sum.inr b)).val = k + b.val := rfl
      have hnlt : ¬ (e (Sum.inr b)).val < k := by rw [hb]; omega
      simp only [joinAt, dif_neg hnlt]
      have : (⟨(e (Sum.inr b)).val - k, by have := (e (Sum.inr b)).isLt; omega⟩ : Fin (n - k)) = b := by
        apply Fin.ext
        simp only [hb]
        omega
      rw [this]
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  have hsum : (∑ z : Word (Fin d) (n - k), ∏ s : Fin (n - k), ρ (z s) (z s)) = 1 := by
    have := Fintype.sum_pow (fun a : Fin d => ρ a a) (n - k)
    rw [← this]
    have htr' : (∑ a : Fin d, ρ a a) = 1 := by rw [← htr]; rfl
    rw [htr', one_pow]
  rw [hsum, mul_one]

end MixedTomoReduction

end L62part

section T17part
open scoped Matrix.Norms.Elementwise

namespace T17

/-- Existence of a purification for a state of rank at most `r`. -/
theorem purification {d r : ℕ} (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hrank : ρ.rank ≤ r) :
    ∃ u : EuclideanSpace ℂ (Fin d × Fin r), ‖u‖ = 1 ∧
      (fun i j => ∑ z : Fin r, MixedCloning.Optimal.pure u (i, z) (j, z)) = ρ := by
  classical
  have hH := hρ.1.isHermitian
  set U := hH.eigenvectorUnitary with hU
  set lam := hH.eigenvalues with hlam
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => hρ.1.eigenvalues_nonneg k
  have hspec : ∀ i j, ρ i j = ∑ k, (U : Matrix (Fin d) (Fin d) ℂ) i k *
      ((lam k : ℝ) : ℂ) * star ((U : Matrix (Fin d) (Fin d) ℂ) j k) := by
    intro i j
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, Matrix.star_apply]
    rfl
  have hcard : Fintype.card {k // lam k ≠ 0} ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_fin, ← hH.rank_eq_card_non_zero_eigs]; exact hrank
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  set f : Fin d × Fin r → ℂ := fun p => ∑ k : {k // lam k ≠ 0},
    (if emb k = p.2 then ((Real.sqrt (lam k) : ℝ) : ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) p.1 k else 0)
    with hf
  have hz : ∀ (k k' : {k // lam k ≠ 0}) (x y : ℂ),
      ∑ z : Fin r, (if emb k = z then x else 0) * star (if emb k' = z then y else 0) =
        if k = k' then x * star y else 0 := by
    intro k k' x y
    rw [Finset.sum_eq_single (emb k)]
    · rw [if_pos rfl]
      by_cases hkk : k = k'
      · subst hkk; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun h => hkk (emb.injective h).symm), if_neg hkk, star_zero, mul_zero]
    · intro z _ hzk
      rw [if_neg (Ne.symm hzk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpur : ∀ i j, ∑ z : Fin r, f (i, z) * star (f (j, z)) = ρ i j := by
    intro i j
    have e1 : ∑ z : Fin r, f (i, z) * star (f (j, z)) =
        ∑ k : {k // lam k ≠ 0}, ∑ k' : {k // lam k ≠ 0}, ∑ z : Fin r,
          (if emb k = z then ((Real.sqrt (lam k) : ℝ) : ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) i k else 0) *
          star (if emb k' = z then ((Real.sqrt (lam k') : ℝ) : ℂ) *
            (U : Matrix (Fin d) (Fin d) ℂ) j k' else 0) := by
      simp only [hf, star_sum, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    rw [e1]
    simp only [hz]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hspec]
    have e2 : ∀ k : {k // lam k ≠ 0}, ((Real.sqrt (lam k) : ℝ) : ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) i k *
        star (((Real.sqrt (lam k) : ℝ) : ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) j k) =
        (U : Matrix (Fin d) (Fin d) ℂ) i k * ((lam k : ℝ) : ℂ) * star ((U : Matrix (Fin d) (Fin d) ℂ) j k) := by
      intro k
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ) = ((lam k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 _)]
      rw [← hsq]; ring
    simp only [e2]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun k => lam k ≠ 0)) (by simp)
      (fun k => (U : Matrix (Fin d) (Fin d) ℂ) i k * ((lam k : ℝ) : ℂ) *
        star ((U : Matrix (Fin d) (Fin d) ℂ) j k))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · push Not at hk; rw [hk]; simp
  refine ⟨WithLp.toLp 2 f, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    have hsum : ∑ p : Fin d × Fin r, ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Fin d × Fin r)) p‖ ^ 2 = 1 := by
      have h1 : ∀ p : Fin d × Fin r, ((‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Fin d × Fin r)) p‖ ^ 2 : ℝ) : ℂ) =
          f p * star (f p) := by
        intro p
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : ∑ p : Fin d × Fin r, f p * star (f p) = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [hpur]
        exact hρ.2
      have h3 : ((∑ p : Fin d × Fin r, ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Fin d × Fin r)) p‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]; simp only [h1]; exact h2
      exact_mod_cast h3
    rw [hsum, Real.sqrt_one]
  · ext i j
    rw [← hpur i j]
    simp only [MixedCloning.Optimal.pure, RCLike.star_def]


lemma tP_mul {a : Type} [Fintype a] (m : ℕ) (A B : Op a) :
    tensorPower m A * tensorPower m B = tensorPower m (A * B) := by
  ext i j
  simp only [mul_apply, tensorPower]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tP_conjTranspose {a : Type} (m : ℕ) (A : Op a) :
    (tensorPower m A)ᴴ = tensorPower m Aᴴ := by
  ext i j
  simp only [conjTranspose_apply, tensorPower, star_prod]

lemma pure_conj {a : Type} [Fintype a] (V : Op a) (u : a → ℂ) :
    V * MixedCloning.Optimal.pure u * Vᴴ = MixedCloning.Optimal.pure (V *ᵥ u) := by
  ext i j
  simp only [mul_apply, MixedCloning.Optimal.pure, conjTranspose_apply, mulVec, dotProduct, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [RCLike.star_def]
  ring

lemma aux_mulVec {d r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (v : Fin d × Fin r → ℂ)
    (i : Fin d) (z : Fin r) :
    ((auxAction (d := d) U : Op (Fin d × Fin r)) *ᵥ v) (i, z) =
      ∑ z' : Fin r, (U : Matrix (Fin r) (Fin r) ℂ) z z' * v (i, z') := by
  simp only [mulVec, dotProduct, auxAction]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro z' _
    rw [if_neg (Ne.symm hi'), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma aux_gram {d r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (v : Fin d × Fin r → ℂ) (i j : Fin d) :
    ∑ z : Fin r, ((auxAction (d := d) U : Op (Fin d × Fin r)) *ᵥ v) (i, z) *
        star (((auxAction (d := d) U : Op (Fin d × Fin r)) *ᵥ v) (j, z)) =
      ∑ z : Fin r, v (i, z) * star (v (j, z)) := by
  simp only [aux_mulVec, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hU := Matrix.UnitaryGroup.star_mul_self U
  have key : ∀ z' z'' : Fin r, ∑ z : Fin r, (U : Matrix (Fin r) (Fin r) ℂ) z z' *
      star ((U : Matrix (Fin r) (Fin r) ℂ) z z'') = if z'' = z' then 1 else 0 := by
    intro z' z''
    have := congrFun (congrFun hU z'') z'
    rw [mul_apply, one_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.star_apply]; ring
  calc ∑ z' : Fin r, ∑ z : Fin r, ∑ z'' : Fin r, (U : Matrix (Fin r) (Fin r) ℂ) z z' * v (i, z') *
        (star ((U : Matrix (Fin r) (Fin r) ℂ) z z'') * star (v (j, z'')))
      = ∑ z' : Fin r, ∑ z'' : Fin r, ∑ z : Fin r, (U : Matrix (Fin r) (Fin r) ℂ) z z' * v (i, z') *
        (star ((U : Matrix (Fin r) (Fin r) ℂ) z z'') * star (v (j, z''))) := by
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ z' : Fin r, ∑ z'' : Fin r, v (i, z') * star (v (j, z'')) *
          ∑ z : Fin r, (U : Matrix (Fin r) (Fin r) ℂ) z z' * star ((U : Matrix (Fin r) (Fin r) ℂ) z z'') := by
        refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z'' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = ∑ z : Fin r, v (i, z) * star (v (j, z)) := by
        simp only [key, mul_ite, mul_one, mul_zero]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.sum_ite_eq']
        simp

lemma unit_sum {α : Type} [Fintype α] [DecidableEq α] (φ : α → ℂ) (hφ : IsUnitVec φ) :
    ∑ k, φ k * star (φ k) = 1 := by
  have h : ∑ k, ((‖φ k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]; unfold IsUnitVec at hφ; rw [hφ]; simp
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma tP_pure_eq {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (φ : α → ℂ) (p q : Word α n) :
    tensorPower n (MixedCloning.Optimal.pure φ) p q = ∏ t, (φ (p t) * star (φ (q t))) := by
  simp only [tensorPower, MixedCloning.Optimal.pure, RCLike.star_def]

lemma perm_mul_apply {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (π : Equiv.Perm (Fin n)) (M : Op (Word α n))
    (x y : Word α n) : (permMatrix (a := α) n π * M) x y = M (x ∘ π) y := by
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

lemma isSymState_pure {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (φ : α → ℂ) (hφ : IsUnitVec φ) :
    IsSymState n (tensorPower n (MixedCloning.Optimal.pure φ)) := by
  set v : Word α n → ℂ := fun i => ∏ t, φ (i t) with hv
  have hvec : tensorPower n (MixedCloning.Optimal.pure φ) = vecMulVec v (star v) := by
    ext p q
    rw [tP_pure_eq, vecMulVec_apply, Finset.prod_mul_distrib]
    simp only [hv, Pi.star_apply, star_prod]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hvec]; exact posSemidef_vecMulVec_self_star v
  · unfold Matrix.trace
    simp only [Matrix.diag, tP_pure_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (k : α) => φ k * star (φ k)), unit_sum φ hφ,
      Finset.prod_const_one]
  · have hP : ∀ σ : Equiv.Perm (Fin n), permMatrix (a := α) n σ *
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

lemma marginal1_pure {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n) (φ : α → ℂ) (hφ : IsUnitVec φ) :
    marginal1 (tensorPower n (MixedCloning.Optimal.pure φ)) = MixedCloning.Optimal.pure φ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  ext a b
  unfold marginal1 ofOne marginal
  have hm : m + 1 - 1 = m := by omega
  simp only [tP_pure_eq]
  have key : ∀ z : Word α (m + 1 - 1), ∏ t : Fin (m + 1),
      (φ (joinAt 1 (fun _ => a) z t) * star (φ (joinAt 1 (fun _ => b) z t))) =
      (φ a * star (φ b)) * ∏ s : Fin m, (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩))) := by
    intro z
    rw [Fin.prod_univ_succ]
    congr 1
  simp only [key, ← Finset.mul_sum]
  rw [MixedCloning.Optimal.pure, ← RCLike.star_def]
  have hs : ∑ z : Word α (m + 1 - 1), ∏ s : Fin m,
      (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩))) = 1 := by
    have e : Word α (m + 1 - 1) = Word α m := by rw [hm]
    rw [show (∑ z : Word α (m + 1 - 1), ∏ s : Fin m,
        (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩)))) =
        ∑ z : Word α m, ∏ s : Fin m, (φ (z s) * star (φ (z s))) from by
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hm) (Equiv.refl _)) _ _ (fun z => ?_)
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [Equiv.arrowCongr_apply, finCongr]]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (k : α) => φ k * star (φ k)), unit_sum φ hφ,
      Finset.prod_const_one]
  rw [hs, mul_one]

lemma marginal2_pure {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 2 ≤ n) (φ : α → ℂ) (hφ : IsUnitVec φ) :
    marginal 2 (tensorPower n (MixedCloning.Optimal.pure φ)) =
      tensor2 (MixedCloning.Optimal.pure φ) (MixedCloning.Optimal.pure φ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  ext w w'
  unfold marginal
  have hm : m + 2 - 2 = m := by omega
  simp only [tP_pure_eq]
  have key : ∀ z : Word α (m + 2 - 2), ∏ t : Fin (m + 2),
      (φ (joinAt 2 w z t) * star (φ (joinAt 2 w' z t))) =
      ((φ (w 0) * star (φ (w' 0))) * (φ (w 1) * star (φ (w' 1)))) *
        ∏ s : Fin m, (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩))) := by
    intro z
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    congr 1
  simp only [key, ← Finset.mul_sum]
  have hs : ∑ z : Word α (m + 2 - 2), ∏ s : Fin m,
      (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩))) = 1 := by
    rw [show (∑ z : Word α (m + 2 - 2), ∏ s : Fin m,
        (φ (z ⟨s.val, by omega⟩) * star (φ (z ⟨s.val, by omega⟩)))) =
        ∑ z : Word α m, ∏ s : Fin m, (φ (z s) * star (φ (z s))) from by
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hm) (Equiv.refl _)) _ _ (fun z => ?_)
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [Equiv.arrowCongr_apply, finCongr]]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (k : α) => φ k * star (φ k)), unit_sum φ hφ,
      Finset.prod_const_one]
  rw [hs, mul_one]
  simp only [tensor2, MixedCloning.Optimal.pure, RCLike.star_def]


lemma l37_tensorPower_psd {a : Type} [Fintype a] [DecidableEq a] (ρ : Op a)
    (hρ : ρ.PosSemidef) : ∀ n : ℕ, (tensorPower n ρ).PosSemidef := by
  intro n
  induction n with
  | zero =>
    have h : tensorPower 0 ρ = 1 := by
      ext i j
      have : i = j := Subsingleton.elim _ _
      subst this
      simp [tensorPower]
    rw [h]; exact Matrix.PosSemidef.one
  | succ n ih =>
    have h : tensorPower (n + 1) ρ =
        (Matrix.kroneckerMap (· * ·) (tensorPower n ρ) ρ).submatrix
          (fun i : Word a (n + 1) => ((fun t => i (Fin.castSucc t)), i (Fin.last n)))
          (fun i : Word a (n + 1) => ((fun t => i (Fin.castSucc t)), i (Fin.last n))) := by
      ext i j
      simp [tensorPower, Matrix.kroneckerMap_apply, Fin.prod_univ_castSucc]
    rw [h]
    exact (ih.kronecker hρ).submatrix _

lemma integrable_up {α : Type} [Fintype α] [DecidableEq α] (g : (α → ℂ) → ℂ) (hg : Continuous g) :
    Integrable g (uniformPure α) := by
  unfold uniformPure
  split_ifs with h
  · rw [integrable_map_measure hg.aestronglyMeasurable (continuous_orbit _ _).aemeasurable]
    exact (hg.comp (continuous_orbit _ _)).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  · exact integrable_zero_measure

lemma cont_weight {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (ψ : Op (Word α n)) :
    Continuous fun u : α → ℂ => ((hayashiWeight n ψ u : ℝ) : ℂ) := by
  unfold hayashiWeight
  apply Complex.continuous_ofReal.comp
  apply continuous_const.mul
  apply Complex.continuous_re.comp
  simp only [Matrix.trace, Matrix.diag, mul_apply]
  unfold tensorPower MixedCloning.Optimal.pure
  fun_prop

lemma cont_gps {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (p q : α) :
    Continuous fun u : α → ℂ => gpsEst n u p q := by
  unfold gpsEst
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure]
  fun_prop

lemma hm_traceB1 {d r n : ℕ} (ψ : Op (Word (Fin d × Fin r) n)) :
    hayashiMean n ψ (fun v => traceB1 (gpsEst n v)) = traceB1 (hayashiMean n ψ (gpsEst n)) := by
  ext i j
  show ∫ u, ((hayashiWeight n ψ u : ℂ) • traceB1 (gpsEst n u)) i j ∂uniformPure (Fin d × Fin r) =
    ∑ z : Fin r, ∫ u, ((hayashiWeight n ψ u : ℂ) • gpsEst n u) (i, z) (j, z) ∂uniformPure (Fin d × Fin r)
  simp only [Matrix.smul_apply, smul_eq_mul, traceB1, Finset.mul_sum]
  rw [integral_finsetSum _ (fun z _ => integrable_up
    (fun u => (hayashiWeight n ψ u : ℂ) * gpsEst n u (i, z) (j, z)) ((cont_weight n ψ).mul (cont_gps n _ _)))]

lemma pt_sum {d r : ℕ} (G : Op (Fin d × Fin r)) (i j : Word (Fin d) 2) :
    traceB1 G (i 0) (j 0) * traceB1 G (i 1) (j 1) =
      ∑ z : Word (Fin r) 2, G (i 0, z 0) (j 0, z 0) * G (i 1, z 1) (j 1, z 1) := by
  unfold traceB1
  rw [Finset.sum_mul_sum, ← (piFinTwoEquiv (fun _ => Fin r)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma hm_pT {d r n : ℕ} (ψ : Op (Word (Fin d × Fin r) n)) :
    hayashiMean n ψ (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
      partialTrace 2 (hayashiMean n ψ (fun v => tensor2 (gpsEst n v) (gpsEst n v))) := by
  ext i j
  have hL : hayashiMean n ψ (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) i j =
      ∫ u, ∑ z : Word (Fin r) 2, (hayashiWeight n ψ u : ℂ) *
        (gpsEst n u (i 0, z 0) (j 0, z 0) * gpsEst n u (i 1, z 1) (j 1, z 1)) ∂uniformPure (Fin d × Fin r) := by
    unfold hayashiMean opIntegral
    congr 1
    funext u
    beta_reduce
    rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    exact pt_sum (gpsEst n u) i j
  have hR : partialTrace 2 (hayashiMean n ψ (fun v => tensor2 (gpsEst n v) (gpsEst n v))) i j =
      ∑ z : Word (Fin r) 2, ∫ u, (hayashiWeight n ψ u : ℂ) *
        (gpsEst n u (i 0, z 0) (j 0, z 0) * gpsEst n u (i 1, z 1) (j 1, z 1)) ∂uniformPure (Fin d × Fin r) := by
    unfold partialTrace hayashiMean opIntegral
    simp only [Matrix.smul_apply, smul_eq_mul, tensor2]
  rw [hL, hR]
  refine integral_finsetSum _ (fun z _ => ?_)
  exact integrable_up _ ((cont_weight n ψ).mul ((cont_gps n _ _).mul (cont_gps n _ _)))

lemma pT_add {d r : ℕ} (X Y : Op (Word (Fin d × Fin r) 2)) :
    partialTrace 2 (X + Y) = partialTrace 2 X + partialTrace 2 Y := by
  ext i j; simp only [partialTrace, Matrix.add_apply, Finset.sum_add_distrib]

lemma pT_sub {d r : ℕ} (X Y : Op (Word (Fin d × Fin r) 2)) :
    partialTrace 2 (X - Y) = partialTrace 2 X - partialTrace 2 Y := by
  ext i j; simp only [partialTrace, Matrix.sub_apply, Finset.sum_sub_distrib]

lemma pT_smul {d r : ℕ} (c : ℂ) (X : Op (Word (Fin d × Fin r) 2)) :
    partialTrace 2 (c • X) = c • partialTrace 2 X := by
  ext i j; simp only [partialTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma swap_apply' {α : Type} [Fintype α] [DecidableEq α] (w w' : Word α 2) :
    swapOp α w w' = (if w 1 = w' 0 then 1 else 0) * (if w 0 = w' 1 then 1 else 0) := by
  unfold swapOp permMatrix
  have : (w = w' ∘ ⇑(Equiv.swap (0 : Fin 2) 1).symm) ↔ (w 1 = w' 0 ∧ w 0 = w' 1) := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h1, h0⟩; funext t; fin_cases t <;> simp [h0, h1]
  by_cases h : w = w' ∘ ⇑(Equiv.swap (0 : Fin 2) 1).symm
  · obtain ⟨h1, h0⟩ := this.mp h
    rw [if_pos h, if_pos h1, if_pos h0, mul_one]
  · rw [if_neg h]
    by_cases h1 : w 1 = w' 0
    · rw [if_pos h1, one_mul, if_neg (fun h0 => h (this.mpr ⟨h1, h0⟩))]
    · rw [if_neg h1, zero_mul]

lemma pT_swap {d r : ℕ} : partialTrace 2 (swapOp (Fin d × Fin r)) = (r : ℂ) • swapOp (Fin d) := by
  ext i j
  simp only [partialTrace, Matrix.smul_apply, smul_eq_mul, swap_apply']
  rw [← (piFinTwoEquiv (fun _ => Fin r)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_one, Prod.mk.injEq]
  by_cases h1 : i 1 = j 0
  · by_cases h0 : i 0 = j 1
    · simp [h1, h0, ite_and]
    · simp [h0]
  · simp [h1]

lemma t2_swap_right' {α : Type} [Fintype α] [DecidableEq α] (A : Op α) (w w' : Word α 2) :
    (tensor2 (1 : Op α) A * swapOp α) w w' = (if w 0 = w' 1 then 1 else 0) * A (w 1) (w' 0) := by
  unfold swapOp
  rw [mul_apply]
  rw [Finset.sum_eq_single (w' ∘ Equiv.swap 0 1)]
  · unfold permMatrix
    rw [if_pos (by funext t; simp)]
    simp only [tensor2, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      one_apply, mul_one]
  · intro b _ hb
    unfold permMatrix
    rw [if_neg, mul_zero]
    intro h; apply hb; rw [h]; funext t; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pT_t2_right {d r : ℕ} (M : Op (Fin d × Fin r)) :
    partialTrace 2 (tensor2 (1 : Op (Fin d × Fin r)) M * swapOp (Fin d × Fin r)) =
      tensor2 (1 : Op (Fin d)) (traceB1 M) * swapOp (Fin d) := by
  ext i j
  simp only [partialTrace, t2_swap_right', traceB1]
  rw [Finset.mul_sum]
  rw [← (piFinTwoEquiv (fun _ => Fin r)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_one, Prod.mk.injEq]
  by_cases h0 : i 0 = j 1
  · simp only [h0, true_and, if_true, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx; rw [if_neg hx, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [h0]

end T17

end T17part

namespace T63

open MixedTomoReduction

lemma syt_code_inj {n : ℕ} {L : YoungDiagram} (S S' : SYT n L) (h : S.code = S'.code) : S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun h c.val
  simp only [SYT.code, dif_pos c.property] at this
  exact Option.some_injective _ this

lemma ssyt_code_inj {L : YoungDiagram} {t : ℕ} (S S' : SSYT L t) (h : S.code = S'.code) : S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun h c.val
  simp only [SSYT.code, dif_pos c.property] at this
  exact Option.some_injective _ this

lemma castSYT_code {n : ℕ} {L L' : YoungDiagram} (h : L = L') (S : SYT n L) :
    (castSYT h S).code = S.code := by
  subst h; rfl

lemma castSSYT_code {t : ℕ} {L L' : YoungDiagram} (h : L = L') (S : SSYT L t) :
    (castSSYT h S).code = S.code := by
  subst h; rfl

lemma schurIdx_ext {d n : ℕ} (x x' : SchurIdx d n) (h1 : x.1.val = x'.1.val)
    (h2 : x.2.1.code = x'.2.1.code) (h3 : x.2.2.code = x'.2.2.code) : x = x' := by
  obtain ⟨L, S, Q⟩ := x
  obtain ⟨L', S', Q'⟩ := x'
  have hL : L = L' := Subtype.ext h1
  subst hL
  have hS : S = S' := syt_code_inj S S' h2
  have hQ : Q = Q' := ssyt_code_inj Q Q' h3
  subst hS; subst hQ; rfl

lemma trace_partialTrace {α β : Type} [Fintype α] [Fintype β] {n : ℕ} (X : Op (Word (α × β) n)) :
    (partialTrace n X).trace = X.trace := by
  unfold Matrix.trace partialTrace
  simp only [Matrix.diag]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma traceB1_marginal1 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {n : ℕ}
    (hn : 1 ≤ n) (X : Op (Word (α × β) n)) :
    traceB1 (marginal1 X) = ofOne (marginal 1 (partialTrace n X)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set Φ : β × Word (α × β) (m + 1 - 1) → Word α (m + 1 - 1) × Word β (m + 1) :=
    fun p => (fun s => (p.2 s).1, joinAt 1 (fun _ => p.1) (fun s => (p.2 s).2)) with hΦ
  have hinj : Function.Injective Φ := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ h
    simp only [hΦ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hz : z = z' := by
      have := congrFun h2 ⟨0, by omega⟩
      simpa [joinAt] using this
    have hw : w = w' := by
      funext s
      have e1 := congrFun h1 s
      have e2 := congrFun h2 ⟨s.val + 1, by have := s.isLt; omega⟩
      simp only [joinAt] at e2
      rw [dif_neg (by omega), dif_neg (by omega)] at e2
      have : (⟨s.val + 1 - 1, by have := s.isLt; omega⟩ : Fin (m + 1 - 1)) = s := by
        ext; simp
      rw [this] at e2
      exact Prod.ext e1 e2
    rw [hz, hw]
  have hcard : Fintype.card (β × Word (α × β) (m + 1 - 1)) =
      Fintype.card (Word α (m + 1 - 1) × Word β (m + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [show m + 1 - 1 = m by omega, mul_pow, pow_succ]
    ring
  have hbij : Function.Bijective Φ := (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩
  ext i j
  unfold traceB1 marginal1 ofOne marginal partialTrace
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective Φ hbij _ _ (fun p => ?_)
  congr 1
  · funext t
    simp only [hΦ, joinAt]
    split_ifs <;> rfl
  · funext t
    simp only [hΦ, joinAt]
    split_ifs <;> rfl

lemma doubleU_iso {d r n : ℕ} (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) :
    (doubleU T₁ T₂).conjTranspose * doubleU T₁ T₂ = 1 := by
  ext w w'
  have h1 := congrFun (congrFun T₁.isometry (fun t => (w t).1)) (fun t => (w' t).1)
  have h2 := congrFun (congrFun T₂.isometry (fun t => (w t).2)) (fun t => (w' t).2)
  rw [mul_apply, one_apply] at h1 h2
  rw [mul_apply, one_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, doubleU, star_mul']
  have e : ∀ x1 : SchurIdx d n, ∑ x2 : SchurIdx r n,
      star (T₁.U x1 fun t => (w t).1) * star (T₂.U x2 fun t => (w t).2) *
        ((T₁.U x1 fun t => (w' t).1) * T₂.U x2 fun t => (w' t).2) =
      (star (T₁.U x1 fun t => (w t).1) * (T₁.U x1 fun t => (w' t).1)) *
        ∑ x2 : SchurIdx r n, star (T₂.U x2 fun t => (w t).2) * T₂.U x2 fun t => (w' t).2 := by
    intro x1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    ring
  simp only [e, ← Finset.sum_mul]
  simp only [conjTranspose_apply] at h1 h2
  rw [h1, h2]
  by_cases hw : w = w'
  · subst hw; simp
  · rw [if_neg hw]
    by_cases ha : (fun t => (w t).1) = (fun t => (w' t).1)
    · have hb : (fun t => (w t).2) ≠ (fun t => (w' t).2) := by
        intro hb; apply hw; funext t
        exact Prod.ext (congrFun ha t) (congrFun hb t)
      rw [if_pos ha, if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]

lemma epr_sq {d r n : ℕ} (x : SchurIdx d n) (x' : SchurIdx r n)
    (h : x.1.val = x'.1.val ∧ x.2.1.code = x'.2.1.code) :
    eprCoef x x' * conj (eprCoef x x') = ((specht n x.1.val : ℂ))⁻¹ := by
  unfold eprCoef
  rw [if_pos h, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

lemma symProj_kraus {d r n : ℕ} (k : KrausIdx d r n) :
    symProjSchur d r n * krausOp k = krausOp k := by
  classical
  ext X y
  rw [mul_apply]
  set g : SchurIdx d n × SchurIdx r n → ℂ := fun Y =>
    if Y.1.1 = k.1 ∧ Y.1.2.2.code = y.2.2.code ∧ Y.2.2.2.code = k.2.2.code then
      eprCoef Y.1 Y.2 * conj (eprCoef Y.1 Y.2) else 0 with hg
  have hterm : ∀ Y : SchurIdx d n × SchurIdx r n,
      symProjSchur d r n X Y * krausOp k Y y = krausOp k X y * g Y := by
    intro Y
    unfold symProjSchur krausOp
    rw [hg]
    simp only []
    rw [ite_zero_mul_ite_zero, ite_zero_mul_ite_zero]
    have hiff : ((X.1.1.val = Y.1.1.val ∧ X.1.2.2.code = Y.1.2.2.code ∧ X.2.2.2.code = Y.2.2.2.code) ∧
        (y.1 = k.1 ∧ Y.1.1 = k.1 ∧ y.2.1.code = k.2.1.code ∧ Y.2.2.2.code = k.2.2.code ∧
          Y.1.2.2.code = y.2.2.code)) ↔
        ((y.1 = k.1 ∧ X.1.1 = k.1 ∧ y.2.1.code = k.2.1.code ∧ X.2.2.2.code = k.2.2.code ∧
          X.1.2.2.code = y.2.2.code) ∧
        (Y.1.1 = k.1 ∧ Y.1.2.2.code = y.2.2.code ∧ Y.2.2.2.code = k.2.2.code)) := by
      constructor
      · rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3, b4, b5⟩
        refine ⟨⟨b1, ?_, b3, a3.trans b4, a2.trans b5⟩, b2, b5, b4⟩
        apply Subtype.ext; rw [a1, b2]
      · rintro ⟨⟨b1, b2, b3, b4, b5⟩, c1, c2, c3⟩
        refine ⟨⟨by rw [b2, c1], b5.trans c2.symm, b4.trans c3.symm⟩, b1, c1, b3, c3, c2⟩
    by_cases hc : (X.1.1.val = Y.1.1.val ∧ X.1.2.2.code = Y.1.2.2.code ∧ X.2.2.2.code = Y.2.2.2.code) ∧
        (y.1 = k.1 ∧ Y.1.1 = k.1 ∧ y.2.1.code = k.2.1.code ∧ Y.2.2.2.code = k.2.2.code ∧
          Y.1.2.2.code = y.2.2.code)
    · rw [if_pos hc, if_pos (hiff.mp hc)]; ring
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  simp only [hterm]
  rw [← Finset.mul_sum]
  by_cases hK : krausOp k X y = 0
  · rw [hK, zero_mul]
  · have hK' := hK
    unfold krausOp at hK'
    split_ifs at hK' with hcond
    · obtain ⟨hy1, hX1, hyS, hXQ, hXQ'⟩ := hcond
      have he : eprCoef X.1 X.2 ≠ 0 := by
        intro h0; apply hK'; rw [h0, zero_mul]
      have hX2 : X.1.1.val = X.2.1.val ∧ X.1.2.1.code = X.2.2.1.code := by
        unfold eprCoef at he
        split_ifs at he with hh
        · exact hh
        · exact absurd rfl he
      -- the inner sum over the second register
      have hinner : ∀ Y1 : SchurIdx d n, ∑ Y2 : SchurIdx r n, g (Y1, Y2) =
          if Y1.1 = k.1 ∧ Y1.2.2.code = y.2.2.code then ((specht n k.1.val : ℂ))⁻¹ else 0 := by
        intro Y1
        by_cases hY1 : Y1.1 = k.1 ∧ Y1.2.2.code = y.2.2.code
        · rw [if_pos hY1]
          have hv1 : Y1.1.val = X.2.1.val := by rw [hY1.1, ← hX1]; exact hX2.1
          have hv2 : k.1.val = X.2.1.val := by rw [← hX1]; exact hX2.1
          set Y2₀ : SchurIdx r n := ⟨X.2.1, (castSYT hv1 Y1.2.1, castSSYT hv2 k.2.2)⟩ with hY2₀
          rw [Finset.sum_eq_single Y2₀]
          · rw [hg]
            simp only []
            rw [if_pos ⟨hY1.1, hY1.2, by rw [hY2₀]; exact castSSYT_code hv2 k.2.2⟩]
            rw [epr_sq Y1 Y2₀ ⟨by rw [hY2₀]; exact hv1, by rw [hY2₀]; exact (castSYT_code hv1 Y1.2.1).symm⟩, hY1.1]
          · intro Y2 _ hne
            rw [hg]
            simp only []
            split_ifs with hgc
            · have hep : eprCoef Y1 Y2 ≠ 0 ∨ eprCoef Y1 Y2 = 0 := ne_or_eq _ _
              rcases hep with hep | hep
              · exfalso
                have hh : Y1.1.val = Y2.1.val ∧ Y1.2.1.code = Y2.2.1.code := by
                  unfold eprCoef at hep
                  split_ifs at hep with hh
                  · exact hh
                  · exact absurd rfl hep
                apply hne
                apply schurIdx_ext
                · rw [← hh.1, hv1]
                · rw [← hh.2, hY2₀]; exact (castSYT_code hv1 Y1.2.1).symm
                · rw [hgc.2.2, hY2₀]; exact (castSSYT_code hv2 k.2.2).symm
              · rw [hep, zero_mul]
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hY1]
          apply Finset.sum_eq_zero
          intro Y2 _
          rw [hg]
          simp only []
          rw [if_neg (fun h => hY1 ⟨h.1, h.2.1⟩)]
      rw [Fintype.sum_prod_type]
      simp only [hinner]
      -- the outer sum over the first register
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single k.1]
      · simp only [true_and]
        rw [Fintype.sum_prod_type]
        have hQ0 : k.1.val = y.1.val := by rw [hy1]
        have hS : ∀ S : SYT n k.1.val, ∑ Q : SSYT k.1.val d,
            (if Q.code = y.2.2.code then ((specht n k.1.val : ℂ))⁻¹ else 0) =
            ((specht n k.1.val : ℂ))⁻¹ := by
          intro S
          rw [Finset.sum_eq_single (castSSYT hQ0.symm y.2.2)]
          · rw [if_pos (castSSYT_code _ _)]
          · intro Q _ hQ
            rw [if_neg]
            intro hc; apply hQ
            apply ssyt_code_inj
            rw [hc, castSSYT_code]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl (fun S _ => by convert hS S)]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card (SYT n k.1.val) : ℂ) ≠ 0 := by
          have : 0 < Fintype.card (SYT n k.1.val) :=
            Fintype.card_pos_iff.mpr ⟨castSYT hQ0.symm y.2.1⟩
          exact_mod_cast this.ne'
        unfold specht
        rw [mul_inv_cancel₀ hne, mul_one]
      · intro L _ hL
        apply Finset.sum_eq_zero
        intro p _
        rw [if_neg (fun h => hL h.1)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact absurd rfl hK'

lemma tau_sym {d n : ℕ} (hn : 1 ≤ n) (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (L : PartIdx n d)
    (hp : wssProb T (tensorPower n ρ) L ≠ 0) : IsSymState n (tauState T Tℓ ρ L) := by
  classical
  set ℓ := height L.val with hℓdef
  have hℓ1 : 1 ≤ ℓ := l62_height_pos hn L.val L.property
  have hℓd : ℓ ≤ d := l62_height_le L.val L.property
  set V := doubleU T (Tℓ ℓ) with hV
  set post := postWSS T ρ L with hpost
  set Φ : Op (SchurIdx d n × SchurIdx ℓ n) := purifySchur (r := ℓ) post with hΦ
  have hτ : tauState T Tℓ ρ L = V.conjTranspose * Φ * V := rfl
  -- the post-measurement state as a normalized compression of `U ρ^{⊗n} U†`
  set W := T.U * tensorPower n ρ * T.U.conjTranspose with hW
  set Pj : Op (SchurIdx d n) := wssProj L with hPj
  set P := Pj * W * Pj with hP
  have hWpsd : W.PosSemidef := (T17.l37_tensorPower_psd ρ hρ.1 n).mul_mul_conjTranspose_same T.U
  have hPjH : Pj.conjTranspose = Pj := by
    rw [hPj]; unfold wssProj
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext x; by_cases h : x.1 = L <;> simp [h]
  have hPpsd : P.PosSemidef := by
    have := hWpsd.mul_mul_conjTranspose_same Pj
    rw [hPjH] at this; exact this
  have hWent : ∀ x y : SchurIdx d n, W x y =
      if h : y.1 = x.1 then
        (if x.2.1 = castSYT (congrArg Subtype.val h) y.2.1 then 1 else 0) *
          T.ν x.1 ρ x.2.2 (castSSYT (congrArg Subtype.val h) y.2.2)
      else 0 := by
    intro x y
    have hd := T.duality 1 ρ
    rw [P26G.p26_permMatrix_one, Matrix.one_mul] at hd
    rw [hW, hd]
    unfold schurBlock
    simp only [map_one, Matrix.one_apply]
  have hPent : ∀ x y : SchurIdx d n, P x y =
      (if x.1 = L then 1 else 0) * W x y * (if y.1 = L then 1 else 0) := by
    intro x y
    rw [hP, hPj]; unfold wssProj
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hpostP : post = ((specht n L.val : ℂ) * schurS T L ρ)⁻¹ • P := by
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul, hPent, hpost]
    unfold postWSS blockQ
    by_cases hx : x.1 = L
    · by_cases hy : y.1 = L
      · have hyx : y.1 = x.1 := hy.trans hx.symm
        rw [if_pos ⟨hx, hy⟩, if_pos hx, if_pos hy, hWent, dif_pos hyx, dif_pos hyx]
        have hiff : (x.2.1 = castSYT (congrArg Subtype.val hyx) y.2.1) ↔ (x.2.1.code = y.2.1.code) := by
          constructor
          · intro h; rw [h, castSYT_code]
          · intro h; apply syt_code_inj; rw [h, castSYT_code]
        by_cases hc : x.2.1.code = y.2.1.code
        · rw [if_pos hc, if_pos (hiff.mpr hc), mul_inv]; ring
        · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]; ring
      · rw [if_neg (fun h => hy h.2), if_neg hy]; ring
    · rw [if_neg (fun h => hx h.1), if_neg hx]; ring
  have htrP : P.trace = (specht n L.val : ℂ) * schurS T L ρ := by
    unfold Matrix.trace
    simp only [Matrix.diag, hPent, hWent]
    rw [Fintype.sum_sigma, Finset.sum_eq_single L]
    · simp only [if_true, dif_pos, mul_one, one_mul]
      rw [Fintype.sum_prod_type]
      have : ∀ S : SYT n L.val, ∑ Q : SSYT L.val d,
          ((if S = castSYT (congrArg Subtype.val (rfl : L = L)) S then 1 else 0) *
            T.ν L ρ Q (castSSYT (congrArg Subtype.val (rfl : L = L)) Q)) = schurS T L ρ := by
        intro S
        unfold schurS Matrix.trace
        refine Finset.sum_congr rfl fun Q _ => ?_
        simp [castSYT, castSSYT, Matrix.diag]
      rw [Finset.sum_congr rfl (fun S _ => by convert this S)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    · intro L' _ hL'
      apply Finset.sum_eq_zero
      intro p _
      rw [if_neg hL', zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPP : Pj * Pj = Pj := by
    rw [hPj]; unfold wssProj
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext x; by_cases h : x.1 = L <;> simp [h]
  have hPtr : P.trace = (Pj * W).trace := by
    rw [hP, Matrix.trace_mul_cycle, hPP]
  have hprob : wssProb T (tensorPower n ρ) L = P.trace.re := by
    rw [hPtr]; rfl
  have htrne : P.trace ≠ 0 := by
    intro h; apply hp; rw [hprob, h, Complex.zero_re]
  have hpostP' : post = (P.trace)⁻¹ • P := by rw [hpostP, htrP]
  have htr0 : 0 ≤ P.trace := hPpsd.trace_nonneg
  have hpostpsd : post.PosSemidef := by
    rw [hpostP']
    apply hPpsd.smul
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp htr0
    have : P.trace = ((P.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← him])
    rw [this, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hre)
  have hposttr : post.trace = 1 := by
    rw [hpostP', Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htrne]
  -- the purified state
  have hΦpsd : Φ.PosSemidef := by
    rw [hΦ]; unfold purifySchur
    exact Matrix.posSemidef_sum _ (fun k _ => hpostpsd.mul_mul_conjTranspose_same (krausOp k))
  have hΦsym : symProjSchur d ℓ n * Φ = Φ := by
    rw [hΦ]; unfold purifySchur
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, symProj_kraus]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hτ]
    have := hΦpsd.mul_mul_conjTranspose_same V.conjTranspose
    rw [Matrix.conjTranspose_conjTranspose] at this
    exact this
  · rw [← trace_partialTrace, hτ, hV, l62_partialTrace_conj, hΦ,
      lemma_3_6 d ℓ n hℓ1 hℓd T ρ hρ L le_rfl, ← hpost, Matrix.trace_mul_cycle,
      T.coisometry, Matrix.one_mul, hposttr]
  · have h32 := lemma_3_2 d ℓ n hℓ1 hℓd T (Tℓ ℓ)
    rw [hτ]
    calc symProjector (Fin d × Fin ℓ) n * (V.conjTranspose * Φ * V)
        = (V.conjTranspose * V) * symProjector (Fin d × Fin ℓ) n * (V.conjTranspose * Φ * V) := by
          rw [hV, doubleU_iso, Matrix.one_mul]
      _ = V.conjTranspose * (V * symProjector (Fin d × Fin ℓ) n * V.conjTranspose) * Φ * V := by
          simp only [Matrix.mul_assoc]
      _ = V.conjTranspose * (symProjSchur d ℓ n * Φ) * V := by
          rw [hV, h32]; simp only [Matrix.mul_assoc]
      _ = V.conjTranspose * Φ * V := by rw [hΦsym]

end T63


namespace T64

open MixedTomoReduction

lemma wssProb_nonneg {d n : ℕ} (T : SchurTransform d n) (ρ : Op (Fin d))
    (hρ : QAlgorithms.IsDensityMatrix ρ) (L : PartIdx n d) : 0 ≤ wssProb T (tensorPower n ρ) L := by
  classical
  set W := T.U * tensorPower n ρ * T.U.conjTranspose with hW
  set Pj : Op (SchurIdx d n) := wssProj L with hPj
  have hWpsd : W.PosSemidef := (T17.l37_tensorPower_psd ρ hρ.1 n).mul_mul_conjTranspose_same T.U
  have hPjH : Pj.conjTranspose = Pj := by
    rw [hPj]; unfold wssProj
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext x; by_cases h : x.1 = L <;> simp [h]
  have hPpsd : (Pj * W * Pj).PosSemidef := by
    have := hWpsd.mul_mul_conjTranspose_same Pj
    rw [hPjH] at this; exact this
  have hPP : Pj * Pj = Pj := by
    rw [hPj]; unfold wssProj
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext x; by_cases h : x.1 = L <;> simp [h]
  have hPtr : (Pj * W * Pj).trace = (Pj * W).trace := by
    rw [Matrix.trace_mul_cycle, hPP]
  have h0 := hPpsd.trace_nonneg
  rw [hPtr] at h0
  have : wssProb T (tensorPower n ρ) L = (Pj * W).trace.re := rfl
  rw [this]
  exact (Complex.nonneg_iff.mp h0).1

lemma sos_sum {α ι : Type} [Fintype α] [Fintype ι] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (M : ι → Op (Word α 2)) (hM : ∀ i, M i ∈ SoS α) :
    ∑ i, (c i : ℂ) • M i ∈ SoS α := by
  classical
  choose N w X hwX hMeq using hM
  set e := Fintype.equivFin (Σ i, Fin (N i)) with he
  refine ⟨Fintype.card (Σ i, Fin (N i)), fun j => c (e.symm j).1 * w _ (e.symm j).2,
    fun j => X _ (e.symm j).2, fun j => ⟨mul_nonneg (hc _) (hwX _ _).1, (hwX _ _).2⟩, ?_⟩
  rw [e.symm.sum_comp (fun p => (((c p.1 * w p.1 p.2 : ℝ)) : ℂ) • tensor2 (X p.1 p.2) (X p.1 p.2))]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hMeq i, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]; push_cast; rfl

lemma pT_marginal2 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {n : ℕ}
    (hn : 2 ≤ n) (X : Op (Word (α × β) n)) :
    partialTrace 2 (marginal 2 X) = marginal 2 (partialTrace n X) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set Φ : Word β 2 × Word (α × β) (m + 2 - 2) → Word α (m + 2 - 2) × Word β (m + 2) :=
    fun p => (fun s => (p.2 s).1, joinAt 2 p.1 (fun s => (p.2 s).2)) with hΦ
  have hinj : Function.Injective Φ := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ h
    simp only [hΦ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hz : z = z' := by
      funext t
      have := congrFun h2 ⟨t.val, by omega⟩
      simp only [joinAt] at this
      rw [dif_pos t.isLt, dif_pos t.isLt] at this
      exact this
    have hw : w = w' := by
      funext s
      have e1 := congrFun h1 s
      have e2 := congrFun h2 ⟨s.val + 2, by have := s.isLt; omega⟩
      simp only [joinAt] at e2
      rw [dif_neg (by omega), dif_neg (by omega)] at e2
      have : (⟨s.val + 2 - 2, by have := s.isLt; omega⟩ : Fin (m + 2 - 2)) = s := by
        ext; simp
      rw [this] at e2
      exact Prod.ext e1 e2
    rw [hz, hw]
  have hcard : Fintype.card (Word β 2 × Word (α × β) (m + 2 - 2)) =
      Fintype.card (Word α (m + 2 - 2) × Word β (m + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [show m + 2 - 2 = m by omega, mul_pow, pow_add]
    ring
  have hbij : Function.Bijective Φ := (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩
  ext i j
  unfold marginal partialTrace
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective Φ hbij _ _ (fun p => ?_)
  congr 1
  · funext t
    simp only [hΦ, joinAt]
    split_ifs <;> rfl
  · funext t
    simp only [hΦ, joinAt]
    split_ifs <;> rfl

lemma tensor2_sum_left {α ι : Type} [Fintype α] (c : ι → ℂ) (s : Finset ι) (A : ι → Op α) (B : Op α) :
    tensor2 (∑ i ∈ s, c i • A i) B = ∑ i ∈ s, c i • tensor2 (A i) B := by
  ext w w'
  simp only [tensor2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma tensor2_sum_right {α ι : Type} [Fintype α] (c : ι → ℂ) (s : Finset ι) (A : ι → Op α) (B : Op α) :
    tensor2 B (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i • tensor2 B (A i) := by
  ext w w'
  simp only [tensor2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma per_L {d n : ℕ} (hn : 1 ≤ n) (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (L : PartIdx n d) :
    ∃ Low ∈ SoS (Fin d),
      ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) •
        hayashiMean n (tauState T Tℓ ρ L)
          (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
      ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) •
        ((((n : ℂ) - 1) / n) • partialTrace 2 (marginal 2 (tauState T Tℓ ρ L)) +
          ((n : ℂ)⁻¹) • ((tensor2 (ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L)))) 1 +
            tensor2 1 (ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L))))) * swapOp (Fin d)) +
          (((height L.val : ℕ) : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Low) := by
  by_cases hp : wssProb T (tensorPower n ρ) L = 0
  · refine ⟨0, ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩, ?_⟩
    rw [hp]; simp
  · have hsym := T63.tau_sym hn T Tℓ ρ hρ L hp
    have hℓ : 1 ≤ height L.val := l62_height_pos hn L.val L.property
    have hcp : 1 ≤ Fintype.card (Fin d × Fin (height L.val)) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have : 1 ≤ d := le_trans hℓ (l62_height_le L.val L.property)
      nlinarith
    obtain ⟨Lower, hLS, heq⟩ := G58 _ n hcp hn _ hsym
    refine ⟨partialTrace 2 Lower, MixedTomoReduction.proposition_2_1 d (height L.val) Lower hLS, ?_⟩
    congr 1
    rw [T17.hm_pT, heq, T17.pT_sub, T17.pT_add, T17.pT_add, T17.pT_smul, T17.pT_smul, T17.pT_smul,
      Matrix.add_mul, T17.pT_add, MixedTomoReduction.proposition_2_5, T17.pT_t2_right, T17.pT_swap,
      smul_smul, Matrix.add_mul, ← T63.traceB1_marginal1 hn]
    rw [show ((n : ℂ) ^ 2)⁻¹ * ((height L.val : ℕ) : ℂ) = ((height L.val : ℕ) : ℂ) / (n : ℂ) ^ 2 by ring]

end T64

open MixedTomoReduction

/-- Theorem 6.4 (p. 39): the second moment of `Mix⁺(A_GPS)`, with `E[ℓ(λ)]/n² · SWAP`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d n : ℕ) (hn : 1 ≤ n) (T : SchurTransform d n)
    (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ Lower ∈ SoS (Fin d),
      mixPlusMean T Tℓ ρ (fun _ v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        (((n : ℂ) - 1) / n) • tensor2 ρ ρ +
          ((n : ℂ)⁻¹) • ((tensor2 ρ 1 + tensor2 1 ρ) * swapOp (Fin d)) +
          ((expectedHeight T ρ : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Lower := by
  choose Low hLowS hLeq using fun L => T64.per_L hn T Tℓ ρ hρ L
  refine ⟨∑ L, ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) • Low L,
    T64.sos_sum _ (fun L => T64.wssProb_nonneg T ρ hρ L) _ hLowS, ?_⟩
  unfold mixPlusMean wssMean
  have hconv : ∀ L : PartIdx n d, wssProb T (tensorPower n ρ) L •
      hayashiMean n (tauState T Tℓ ρ L) (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
      ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) •
      hayashiMean n (tauState T Tℓ ρ L) (fun v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) :=
    fun L => (Complex.coe_smul _ _).symm
  rw [Finset.sum_congr rfl (fun L _ => (hconv L).trans (hLeq L))]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- the one-site averages
  set m1 : PartIdx n d → Op (Fin d) := fun L => ofOne (marginal 1 (partialTrace n (tauState T Tℓ ρ L)))
    with hm1
  have hM1 : ∑ L, ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) • m1 L = ρ := by
    have h62 := lemma_6_2 d n T Tℓ ρ hρ 1 le_rfl hn
    unfold wssMean at h62
    ext i j
    have := congrFun (congrFun h62 (fun _ => i)) (fun _ => j)
    simp only [Matrix.sum_apply, Matrix.smul_apply] at this
    simp only [hm1, Matrix.sum_apply, Matrix.smul_apply, ofOne, smul_eq_mul]
    rw [show ρ i j = tensorPower 1 ρ (fun _ => i) (fun _ => j) by simp [tensorPower]]
    rw [← this]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Complex.real_smul]
  have P2 : ∑ L, ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) • ((n : ℂ)⁻¹ •
      ((tensor2 (m1 L) 1 + tensor2 1 (m1 L)) * swapOp (Fin d))) =
      (n : ℂ)⁻¹ • ((tensor2 ρ 1 + tensor2 1 ρ) * swapOp (Fin d)) := by
    conv_rhs => rw [← hM1, T64.tensor2_sum_left, T64.tensor2_sum_right, Matrix.add_mul,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, ← smul_add, ← Matrix.add_mul, smul_comm]
  have P3 : ∑ L, ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) •
      ((((height L.val : ℕ) : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d)) =
      ((expectedHeight T ρ : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) := by
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    unfold expectedHeight wssMean
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [smul_eq_mul]; push_cast; ring
  have P1 : ∑ L, ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) •
      ((((n : ℂ) - 1) / n) • partialTrace 2 (marginal 2 (tauState T Tℓ ρ L))) =
      (((n : ℂ) - 1) / n) • tensor2 ρ ρ := by
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have : n = 1 := by omega
      subst this
      simp
    · simp only [T64.pT_marginal2 h2]
      have h62 := lemma_6_2 d n T Tℓ ρ hρ 2 (by norm_num) h2
      unfold wssMean at h62
      have hsum : ∑ L, ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) •
          marginal 2 (partialTrace n (tauState T Tℓ ρ L)) = tensor2 ρ ρ := by
        have e1 : ∑ L, ((wssProb T (tensorPower n ρ) L : ℝ) : ℂ) •
            marginal 2 (partialTrace n (tauState T Tℓ ρ L)) =
            ∑ L, wssProb T (tensorPower n ρ) L • marginal 2 (partialTrace n (tauState T Tℓ ρ L)) :=
          Finset.sum_congr rfl (fun L _ => Complex.coe_smul _ _)
        rw [e1, h62]
        ext w w'
        simp [tensorPower, tensor2, Fin.prod_univ_two]
      rw [← hsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [smul_comm]
  rw [P1, P2, P3]
