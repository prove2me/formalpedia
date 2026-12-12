-- Prove2me | solution 1 for syracuse_primitive_word_sparse_rotation_subgroup
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T05:52:55.973311+00:00
-- url     : https://prove2.me/submissions/d3ee6e0f-9502-4200-8681-923543c90ec9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation
import Theorems.hex_fc.hex_e8.Thm_SubspaceTheorem_p_adic_subspace_theorem

/-!
# The input to the three-place argument

The first proposition states the general p-adic subspace theorem in
the same form as Prove2Me. The second is its required arithmetic
consequence for positive integer triples.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Integer-vector formulation with real and p-adic algebraic forms. -/
def subspace : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det ≠ 0)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det ≠ 0)
    (δ : ℝ) (_hδ : 0 < δ),
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
          (∏ p : {p : ℕ // p ∈ S},
            haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
            ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) <
          ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ^ (-δ) →
        ∃ V ∈ T, (fun j => (x j : ℚ)) ∈ V

/-- The product constraint on separated triples at the primes two and three. -/
def triple_estimate : Prop :=
  ∀ m : ℕ, 0 < m → ∃ Q : ℕ, 1 ≤ Q ∧ ∀ X Y U a b k : ℕ,
    0 < X → Q*X < Y → Q*Y < U → U = 2^k * X →
    2^a ∣ Y-X → 3^b ∣ U-Y → (2^a * 3^b)^m ≤ (X^2 * Y)^m * U

end SyracuseSparse

/-!
# Finite consequences of the rational subspace theorem

Both propositions are targets. The first records the common
two-prime calculation for arbitrary finite sets of coordinates.
The second concerns two outputs at one marked row.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- A strict integral product deficit puts the vector on one of finitely many hyperplanes. -/
def integer_cover : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
    ∀ L M : Matrix ι ι ℤ, L.det ≠ 0 → M.det ≠ 0 →
    ∀ r : ℕ, 0 < r →
    ∃ T : Finset (ι → ℤ), (∀ c ∈ T, c ≠ 0) ∧
      ∀ (x a b : ι → ℕ) (U : ℕ),
        (∀ i, 0 < x i) → (∀ i, x i ≤ U) →
        (∀ i, (2 : ℤ)^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i) →
        (∀ i, (3 : ℤ)^(b i) ∣ M.mulVec (fun j => (x j : ℤ)) i) →
        (∏ i, x i)^r * U < (∏ i, 2^(a i) * 3^(b i))^r →
          ∃ c ∈ T, (∑ i, c i * (x i : ℤ)) = 0

/-- The mixed divisibility estimate with a uniform threshold for each loss exponent. -/
def pair_estimate : Prop :=
  ∀ r : ℕ, 0 < r → ∃ H₀ : ℕ, ∀ X Y a b k H : ℕ,
    H₀ ≤ H → 0 < X → 0 < Y → X ≠ Y → 2^k * X ≠ Y →
    2^k * X ≤ H → Y ≤ H →
    (2 : ℤ)^a ∣ (X : ℤ) - Y →
    (3 : ℤ)^b ∣ (2 : ℤ)^k * X - Y →
    (2^a * 3^b)^r ≤ (X * Y)^r * H

end SyracuseAmp

/-!
# Algebraic integer matrices at two finite places

Integral divisibility of each row is enough to estimate the
three-place product. The estimate permits vanishing row values.
The real forms are the coordinate projections throughout.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- The finite places in the height estimate. -/
private def primes : Finset ℕ := {2, 3}

/-- Primality of the two places. -/
private theorem primes_prime (p : ℕ) (hp : p ∈ primes) : p.Prime := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

/-- Split the dependent product into the two finite places. -/
private theorem split_primes (f : {p : ℕ // p ∈ primes} → ℝ) :
    (∏ p, f p) = f ⟨2, by simp [primes]⟩ * f ⟨3, by simp [primes]⟩ := by
  have h : (Finset.univ : Finset {p : ℕ // p ∈ primes}) =
      {⟨2, by simp [primes]⟩, ⟨3, by simp [primes]⟩} := by
    ext p
    obtain ⟨p, hp⟩ := p
    simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  rw [h, Finset.prod_pair]
  decide

variable {n : ℕ}

/-- The two integral matrices viewed over the respective completions. -/
private noncomputable def atPrime (L M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] : Matrix (Fin n) (Fin n) ℚ_[p] :=
  (if p = 2 then L else M).map fun x => (x : ℚ_[p])

/-- Algebraicity of the real coordinate forms. -/
private theorem coord_alg (i j : Fin n) :
    IsAlgebraic ℚ ((1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
  rw [Matrix.one_apply]
  split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

/-- Rational integers in each completion are algebraic. -/
private theorem atPrime_alg (L M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] (_ : p ∈ primes) (i j : Fin n) :
    IsAlgebraic ℚ (atPrime L M p i j) := by
  let z : ℤ := (if p = 2 then L else M) i j
  change IsAlgebraic ℚ (z : ℚ_[p])
  simpa only [map_intCast] using (isAlgebraic_algebraMap (A := ℚ_[p]) (z : ℚ))

/-- The determinant test survives the change of scalars. -/
private theorem atPrime_det (L M : Matrix (Fin n) (Fin n) ℤ)
    (hL : L.det ≠ 0) (hM : M.det ≠ 0) (p : ℕ) [Fact p.Prime] (_ : p ∈ primes) :
    (atPrime L M p).det ≠ 0 := by
  rw [atPrime, ← Int.cast_det, Int.cast_ne_zero]
  split <;> assumption

/-- A signed multiple of a prime power has the corresponding norm bound. -/
private theorem norm_signed (p : ℕ) [Fact p.Prime] (a : ℕ) (z : ℤ)
    (h : (p : ℤ)^a ∣ z) : ‖(z : ℚ_[p])‖ ≤ ((p : ℝ)^a)⁻¹ := by
  obtain ⟨w, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Padic.padicNormE.mul,
    Padic.norm_p_pow, zpow_neg, zpow_natCast]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Padic.norm_int_le_one (p := p) w)
    (by positivity : 0 ≤ ((p : ℝ)^a)⁻¹)

/-- Product bound at one prime for the specified divisors of all rows. -/
private theorem prime_bound (p : ℕ) [Fact p.Prime] (L : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) (a : Fin n → ℕ)
    (ha : ∀ i, (p : ℤ)^(a i) ∣ L.mulVec x i) :
    (∏ i, ‖(L.map fun z => (z : ℚ_[p])).mulVec (fun j => (x j : ℚ_[p])) i‖) ≤
      (∏ i, (p : ℝ)^(a i))⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul] using
    norm_signed p (a i) _ (ha i)

/-- Transfer a strict inequality between integer powers to the height exponent. -/
private theorem small_ratio (r P D U : ℕ) (hr : 0 < r) (hd : 0 < D) (hu : 0 < U)
    (h : P^r * U < D^r) : (P : ℝ) / D < (U : ℝ)^(-(1/(r : ℝ))) := by
  have hU : (0 : ℝ) < U := by exact_mod_cast hu
  have hR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h' : (P : ℝ)^r * U < (D : ℝ)^r := by exact_mod_cast h
  by_contra! hge
  have hmono := pow_le_pow_left₀ (Real.rpow_nonneg hU.le _) hge r
  rw [← Real.rpow_mul_natCast hU.le, neg_mul, div_mul_cancel₀ _ hR,
    Real.rpow_neg_one, div_pow] at hmono
  have hpow : 0 < (D : ℝ)^r := by positivity
  have hh := (le_div_iff₀ hpow).mp hmono
  rw [← div_eq_inv_mul, div_le_iff₀ hU] at hh
  exact h'.not_ge hh

/-- The analytic input bounds all positive integral vectors of a fixed dimension. -/
theorem integral_spaces (hs : SyracuseSparse.subspace) (hn : 2 ≤ n)
    (L M : Matrix (Fin n) (Fin n) ℤ) (hL : L.det ≠ 0) (hM : M.det ≠ 0)
    (r : ℕ) (hr : 0 < r) :
    ∃ T : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (x a b : Fin n → ℕ) (U : ℕ),
        (∀ i, 0 < x i) → (∀ i, x i ≤ U) →
        (∀ i, (2 : ℤ)^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i) →
        (∀ i, (3 : ℤ)^(b i) ∣ M.mulVec (fun j => (x j : ℤ)) i) →
        (∏ i, x i)^r * U < (∏ i, 2^(a i) * 3^(b i))^r →
          ∃ V ∈ T, (fun i => (x i : ℚ)) ∈ V := by
  obtain ⟨T, hT, hc⟩ :=
    hs n hn primes primes_prime 1 coord_alg (by simp)
      (atPrime L M) (atPrime_alg L M) (atPrime_det L M hL hM)
      (1 / (r : ℝ)) (by positivity)
  refine ⟨T, hT, ?_⟩
  intro x a b U hx hU ha hb h
  let i₀ : Fin n := ⟨0, by omega⟩
  let z : Fin n → ℤ := fun j => (x j : ℤ)
  have hz : z ≠ 0 := by
    intro he
    have h0 := congrFun he i₀
    simp [z, (hx i₀).ne'] at h0
  let N := Finset.univ.sup x
  have hn₀ : 0 < N := (hx i₀).trans_le (Finset.le_sup (f := x) (Finset.mem_univ i₀))
  have hnU : N ≤ U := Finset.sup_le fun i _ => hU i
  have hsml := small_ratio r (∏ i, x i) (∏ i, 2^(a i)*3^(b i)) N hr
    (Finset.prod_pos fun _ _ => by positivity) hn₀
    ((Nat.mul_le_mul_left _ hnU).trans_lt h)
  let fp (p : {p : ℕ // p ∈ primes}) : ℝ :=
    haveI : Fact p.1.Prime := ⟨primes_prime p.1 p.2⟩
    ∏ i : Fin n, ‖(atPrime L M p.1).mulVec (fun j => (z j : ℚ_[p.1])) i‖
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : fp ⟨2, by simp [primes]⟩ ≤ (∏ i, (2 : ℝ)^(a i))⁻¹ := by
    simpa only [fp, atPrime, if_true, Nat.cast_ofNat] using prime_bound 2 L z a ha
  have h3 : fp ⟨3, by simp [primes]⟩ ≤ (∏ i, (3 : ℝ)^(b i))⁻¹ := by
    simpa only [fp, atPrime, show (3 : ℕ) ≠ 2 by decide, if_false, Nat.cast_ofNat] using
      prime_bound 3 M z b hb
  have hfp : (∏ p, fp p) ≤ ((∏ i, 2^(a i) * 3^(b i) : ℕ) : ℝ)⁻¹ := by
    rw [split_primes, Nat.cast_prod]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_mul_distrib,
      mul_inv]
    have hnn : 0 ≤ fp ⟨3, by simp [primes]⟩ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    exact mul_le_mul h2 h3 hnn (by positivity)
  have hreal : (∏ i : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ).mulVec
      (fun j => (z j : ℝ)) i|) = ((∏ i, x i : ℕ) : ℝ) := by
    simp [z, abs_of_nonneg]
  have hheight : Finset.univ.sup (fun i => (z i).natAbs) = N := by simp [z, N]
  obtain ⟨V, hv, hmem⟩ := hc z hz (by
    rw [hheight, hreal]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfp (Nat.cast_nonneg _))
    rwa [← div_eq_mul_inv])
  exact ⟨V, hv, by simpa only [z, Int.cast_natCast] using hmem⟩

end SyracuseAmp

/-!
# Integral equations for proper rational subspaces

The annihilator of a proper subspace can be written with one
denominator for all coordinates. This gives a finite family of
nonzero integer relations from a finite cover.
-/

set_option autoImplicit false

namespace SyracuseAmp

variable {ι : Type} [Fintype ι]

/-- A finite list of rational numbers admits a common positive denominator. -/
theorem clear_vector (v : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ c : ι → ℤ, ∀ i, (c i : ℚ) = d * v i := by
  let A : Matrix Unit ι ℚ := Matrix.of fun _ i => v i
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, fun i => A.num () i, ?_⟩
  intro i
  rw [mul_comm]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp (A.num_div_den () i)

/-- Duality on the quotient gives an annihilator nonzero on the full space. -/
private theorem annihilator (V : Submodule ℚ (ι → ℚ)) (hv : V ≠ ⊤) :
    ∃ f : (ι → ℚ) →ₗ[ℚ] ℚ, f ≠ 0 ∧ ∀ x ∈ V, f x = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : ι → ℚ, x ∉ V := by
    by_contra! hall
    apply hv
    ext x
    simp [hall]
  have hq : V.mkQ x ≠ 0 := by
    intro h
    exact hx ((Submodule.Quotient.mk_eq_zero V).mp h)
  obtain ⟨g, hg⟩ : ∃ g : ((ι → ℚ) ⧸ V) →ₗ[ℚ] ℚ, g (V.mkQ x) = 1 :=
    Module.Projective.exists_dual_eq_one ℚ hq
  refine ⟨g.comp V.mkQ, ?_, ?_⟩
  · intro hf
    have h := congrArg (fun l : (ι → ℚ) →ₗ[ℚ] ℚ => l x) hf
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hg] at h
    norm_num at h
  · intro y hy
    have hyq : V.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hy
    simp only [LinearMap.comp_apply, hyq, map_zero]

/-- Evaluate a linear functional using its values at the coordinate vectors. -/
private theorem expand_linear [DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] ℚ) (x : ι → ℚ) :
    (∑ i, f (Pi.single i 1) * x i) = f x := by
  have he : (∑ i, x i • (Pi.single i 1 : ι → ℚ)) = x := by
    ext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp
    · intro i hi
      simp [Pi.single_eq_of_ne hi.symm]
  conv => rhs; rw [← he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- One nonzero integral relation vanishes throughout the subspace. -/
private theorem one_equation (V : Submodule ℚ (ι → ℚ)) (hv : V ≠ ⊤) :
    ∃ c : ι → ℤ, c ≠ 0 ∧
      ∀ x : ι → ℕ, (fun i => (x i : ℚ)) ∈ V → (∑ i, c i * (x i : ℤ)) = 0 := by
  classical
  obtain ⟨f, hf, hann⟩ := annihilator V hv
  obtain ⟨d, hd, c, hc⟩ := clear_vector (fun i => f (Pi.single i 1))
  have he (z : ι → ℚ) : (∑ i, (c i : ℚ) * z i) = d * f z := by
    rw [← expand_linear f z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc, mul_assoc]
  refine ⟨c, ?_, ?_⟩
  · intro hzero
    apply hf
    apply LinearMap.ext
    intro z
    have h := he z
    rw [hzero] at h
    simpa [hd.ne', eq_comm] using h
  · intro x hx
    have h := he (fun i => (x i : ℚ))
    rw [hann _ hx, mul_zero] at h
    exact_mod_cast h

/-- Replace an entire finite cover by a finite set of integer equations. -/
theorem finite_equations (T : Finset (Submodule ℚ (ι → ℚ))) (hT : ∀ V ∈ T, V ≠ ⊤) :
    ∃ S : Finset (ι → ℤ), (∀ c ∈ S, c ≠ 0) ∧
      ∀ x : ι → ℕ, (∃ V ∈ T, (fun i => (x i : ℚ)) ∈ V) →
        ∃ c ∈ S, (∑ i, c i * (x i : ℤ)) = 0 := by
  classical
  choose c hc hf using fun V : ↥T => one_equation V.val (hT _ V.property)
  refine ⟨T.attach.image c, ?_, ?_⟩
  · intro v hv
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hv
    exact hc V
  · rintro x ⟨V, hv, hx⟩
    exact ⟨c ⟨V, hv⟩, Finset.mem_image_of_mem c (T.mem_attach _), hf ⟨V, hv⟩ x hx⟩

end SyracuseAmp

/-!
# The finite integral cover

Use a simultaneous reindexing of the matrix rows and columns so
the arithmetic estimate can be applied on any finite index type.
-/

set_option autoImplicit false

namespace SyracuseAmp

variable {ι : Type} [Fintype ι]

/-- Simultaneous reindexing preserves the divisibility at the corresponding row. -/
private theorem reindex_dvd {n : ℕ} (e : ι ≃ Fin n) (L : Matrix ι ι ℤ)
    (x a : ι → ℕ) (p : ℤ) (h : ∀ i, p^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i)
    (i : Fin n) : p^(a (e.symm i)) ∣
      (Matrix.reindex e e L).mulVec (fun j => (x (e.symm j) : ℤ)) i := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simpa only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply] using h (e.symm i)

/-- Two nonsingular integer forms and a strict deficit give finitely many integer equations. -/
theorem integer_of_subspace (hs : SyracuseSparse.subspace) : integer_cover := by
  intro ι hfin heq hn L M hL hM r hr
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  obtain ⟨T, hT, hc⟩ := integral_spaces hs hn (Matrix.reindex e e L) (Matrix.reindex e e M)
    (by rwa [Matrix.det_reindex_self]) (by rwa [Matrix.det_reindex_self]) r hr
  obtain ⟨S, hS, hrel⟩ := finite_equations T hT
  let pull (c : Fin n → ℤ) (i : ι) := c (e i)
  refine ⟨S.image pull, ?_, ?_⟩
  · intro u hu
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hu
    intro h
    apply hS _ hc'
    ext i
    simpa [pull] using congrFun h (e.symm i)
  intro x a b U hx hU ha hb h
  have hdef : (∏ i : Fin n, x (e.symm i))^r * U <
      (∏ i : Fin n, 2^(a (e.symm i)) * 3^(b (e.symm i)))^r := by
    rw [e.symm.prod_comp x, e.symm.prod_comp (fun j => 2^(a j)*3^(b j))]
    exact h
  obtain ⟨c, hmem, he⟩ := hrel (fun i => x (e.symm i))
    (hc _ (fun i => a (e.symm i)) (fun i => b (e.symm i)) U
      (fun i => hx _) (fun i => hU _) (reindex_dvd e L x a 2 ha)
      (reindex_dvd e M x b 3 hb) hdef)
  refine ⟨pull c, Finset.mem_image_of_mem pull hmem, ?_⟩
  rw [← e.symm.sum_comp (fun i => pull c i * (x i : ℤ))]
  simpa only [pull, Equiv.apply_symm_apply] using he

end SyracuseAmp

/-!
# Integer rows for the two-prime argument

A lower unitriangular block keeps the first copy of the coordinates
and modifies the second copy by an arbitrary integer matrix.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- Keep the two diagonal identity blocks and add a lower block. -/
def comparisonMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  Matrix.fromBlocks 1 0 C 1

/-- The comparison matrix has determinant one. -/
theorem comparison_det {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) :
    (comparisonMatrix C).det = 1 := by
  simp [comparisonMatrix]

/-- The first rows keep the first coordinates. -/
theorem comparison_left {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n ⊕ Fin n → ℤ) (i : Fin n) :
    (comparisonMatrix C).mulVec x (Sum.inl i) = x (Sum.inl i) := by
  simp [comparisonMatrix, Matrix.fromBlocks_mulVec]

/-- The second rows add the lower block applied to the first coordinates. -/
theorem comparison_right {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n ⊕ Fin n → ℤ) (i : Fin n) :
    (comparisonMatrix C).mulVec x (Sum.inr i) =
      C.mulVec (fun j => x (Sum.inl j)) i + x (Sum.inr i) := by
  simp [comparisonMatrix, Matrix.fromBlocks_mulVec, Function.comp_def]

/-- The lower block subtracts a fixed multiple of each corresponding coordinate. -/
def diagonalBlock (n : ℕ) (z : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun _ => -z)

/-- The diagonal subtraction block acts by scalar multiplication. -/
theorem diagonal_apply {n : ℕ} (z : ℤ) (x : Fin n → ℤ) (i : Fin n) :
    (diagonalBlock n z).mulVec x i = -z * x i := by
  simp [diagonalBlock, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- The lower block subtracts the next coordinate, except at the last row. -/
def successorBlock (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (j : ℕ) = (i : ℕ)+1 then -1 else 0

/-- A row that has a next coordinate subtracts that coordinate. -/
theorem successor_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (hi : (i : ℕ)+1 < n) :
    (successorBlock n).mulVec x i = -x ⟨(i : ℕ)+1, hi⟩ := by
  unfold successorBlock Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (⟨(i : ℕ)+1, hi⟩ : Fin n)]
  · simp
  · intro j _ hj
    have hne : (j : ℕ) ≠ (i : ℕ)+1 := fun he => hj (Fin.ext he)
    simp [hne]
  · simp

/-- The last row of the lower block is zero. -/
theorem successor_last {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (hi : n ≤ (i : ℕ)+1) :
    (successorBlock n).mulVec x i = 0 := by
  unfold successorBlock Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro j _
  have hne : (j : ℕ) ≠ (i : ℕ)+1 := (j.isLt.trans_le hi).ne
  simp [hne]

end SyracuseAmp

/-!
# Coefficient vectors and root cutoffs

A fixed nonzero relation among powers is a nonzero polynomial, so
finitely many such relations have a common root cutoff.
-/

set_option autoImplicit false

namespace SyracuseAmp

open Polynomial

/-- The polynomial determined by a finite vector of integer coefficients. -/
noncomputable abbrev coefficientPoly {n : ℕ} (c : Fin n → ℤ) : Polynomial ℤ := Polynomial.ofFn n c

/-- Evaluation of a coefficient vector is its scalar product with the powers. -/
theorem coefficient_eval {n : ℕ} (c : Fin n → ℤ) (z : ℤ) :
    (coefficientPoly c).eval z = ∑ i, c i * z^(i : ℕ) := by
  rw [coefficientPoly, Polynomial.ofFn_eq_sum_monomial]
  change (Polynomial.evalRingHom z) (∑ i : Fin n, Polynomial.monomial (i : ℕ) (c i)) = _
  rw [map_sum]
  change (∑ i : Fin n, (Polynomial.monomial (i : ℕ) (c i)).eval z) = _
  simp only [Polynomial.eval_monomial]

/-- A nonzero coefficient vector determines a nonzero polynomial. -/
theorem coefficient_ne_zero {n : ℕ} {c : Fin n → ℤ} (hc : c ≠ 0) :
    coefficientPoly c ≠ 0 := by
  intro h
  apply hc
  apply Polynomial.injective_ofFn n
  simpa only [coefficientPoly, map_zero] using h

/-- A finite family of eventual bounds has a common cutoff. -/
theorem finite_cutoff {ι : Type} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ N : ℕ, ∀ z ≥ N, P i z) :
    ∃ N : ℕ, ∀ z ≥ N, ∀ i ∈ S, P i z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨N, hN⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨M, hM⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨max N M, ?_⟩
    intro z hz j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hN z ((le_max_left _ _).trans hz)
    · exact hM z ((le_max_right _ _).trans hz) j hj

/-- A nonzero polynomial has a positive cutoff beyond all its natural roots. -/
theorem root_cutoff (P : Polynomial ℤ) (hn : P ≠ 0) :
    ∃ N : ℕ, ∀ z ≥ N, P.eval (z : ℤ) ≠ 0 := by
  let R := P.roots.toFinset
  refine ⟨R.sup Int.natAbs + 1, ?_⟩
  intro z hz he
  have hm : (z : ℤ) ∈ R :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr he)
  have h := Finset.le_sup (f := Int.natAbs) hm
  rw [Int.natAbs_natCast] at h
  omega

end SyracuseAmp

/-!
# The amplified integer relation cover

Copies of the two coordinates absorb the dyadic scaling exactly.
All but the last ternary row compare successive copies.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- Mark every index that has a successor in the same copy. -/
private theorem ternary_product (n b : ℕ) (hn : 0 < n) :
    (∏ i : Fin n, (3 : ℕ)^(if (i : ℕ)+1 < n then b else 0)) = (3^b)^(n-1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.prod_univ_castSucc]
  have hi (i : Fin n) : ((i.castSucc : Fin (n+1)) : ℕ)+1 < n+1 := Nat.succ_lt_succ i.isLt
  simp only [hi, if_pos, Fin.val_last, Nat.lt_irrefl, if_false, pow_zero, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.succ_sub_one]

/-- A large mixed product gives an exceptional relation among two copies of powers. -/
theorem copy_cover (hc : integer_cover) (n : ℕ) (hn : 0 < n) :
    ∃ T : Finset (Fin n ⊕ Fin n → ℤ), (∀ c ∈ T, c ≠ 0) ∧
      ∀ X Y a b k H : ℕ, 0 < X → 0 < Y → 2^k*X ≤ H → Y ≤ H → 3^b ≤ H →
        (2 : ℤ)^a ∣ (X : ℤ)-Y → (3 : ℤ)^b ∣ (2 : ℤ)^k*X-Y →
        (X*Y)^n*H^2 < (2^a*3^b)^n →
        ∃ c ∈ T,
          (coefficientPoly (fun i => c (Sum.inl i))).eval ((2^k : ℕ) : ℤ) * X +
          (coefficientPoly (fun i => c (Sum.inr i))).eval ((2^k : ℕ) : ℤ) * Y = 0 := by
  let L := comparisonMatrix (diagonalBlock n 1)
  let M := comparisonMatrix (successorBlock n)
  obtain ⟨T, hT, hcover⟩ := hc (Fin n ⊕ Fin n) (by simp; omega) L M
    (by simpa only [L, comparison_det] using (one_ne_zero : (1 : ℤ) ≠ 0))
    (by simpa only [M, comparison_det] using (one_ne_zero : (1 : ℤ) ≠ 0)) n hn
  refine ⟨T, hT, ?_⟩
  intro X Y a b k H hX hY hXH hYH hTH hA hT' hv
  let z : ℕ := 2^k
  let x : Fin n ⊕ Fin n → ℕ :=
    Sum.elim (fun i => z^(i : ℕ)*X) (fun i => z^(i : ℕ)*Y)
  let ea : Fin n ⊕ Fin n → ℕ :=
    Sum.elim (fun i => k*(i : ℕ)) (fun i => k*(i : ℕ)+a)
  let eb : Fin n ⊕ Fin n → ℕ :=
    Sum.elim (fun _ => 0) (fun i => if (i : ℕ)+1 < n then b else 0)
  have hz : 0 < z := by dsimp only [z]; positivity
  have hzcast : (z : ℤ) = (2 : ℤ)^k := by simp [z]
  have hH : 0 < H := hY.trans_le hYH
  have hzX : z ≤ z*X := by
    simpa only [mul_one] using Nat.mul_le_mul_left z (show 1 ≤ X from hX)
  have hXz : X ≤ z*X := by
    simpa only [one_mul] using Nat.mul_le_mul_right X (show 1 ≤ z from hz)
  have hzH : z ≤ H := hzX.trans hXH
  have hXH' : X ≤ H := hXz.trans hXH
  have hbound (V : ℕ) (hV : V ≤ H) (i : Fin n) : z^(i : ℕ)*V ≤ H^n := by
    calc
      _ ≤ H^(i : ℕ)*H := Nat.mul_le_mul (Nat.pow_le_pow_left hzH _) hV
      _ = H^((i : ℕ)+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hH i.isLt
  have hpos (i : Fin n ⊕ Fin n) : 0 < x i := by
    cases i with
    | inl i => exact Nat.mul_pos (pow_pos hz _) hX
    | inr i => exact Nat.mul_pos (pow_pos hz _) hY
  have hupper (i : Fin n ⊕ Fin n) : x i ≤ H^n := by
    cases i with
    | inl i => exact hbound X hXH' i
    | inr i => exact hbound Y hYH i
  have ha (i : Fin n ⊕ Fin n) : (2 : ℤ)^(ea i) ∣ L.mulVec (fun j => (x j : ℤ)) i := by
    cases i with
    | inl i =>
      dsimp only [L]
      rw [comparison_left]
      simp only [ea, x, Sum.elim_inl, Nat.cast_mul, Nat.cast_pow, pow_mul, ← hzcast]
      exact dvd_mul_right _ _
    | inr i =>
      dsimp only [L]
      rw [comparison_right, diagonal_apply]
      simp only [ea, x, Sum.elim_inr, Sum.elim_inl, Nat.cast_mul, Nat.cast_pow,
        pow_add, pow_mul, ← hzcast]
      rw [show -(1 : ℤ)*((z : ℤ)^(i : ℕ)*X)+(z : ℤ)^(i : ℕ)*Y =
        (z : ℤ)^(i : ℕ)*((Y : ℤ)-X) by ring]
      exact mul_dvd_mul (dvd_refl _) (by simpa only [neg_sub] using (dvd_neg.mpr hA))
  have hb (i : Fin n ⊕ Fin n) : (3 : ℤ)^(eb i) ∣ M.mulVec (fun j => (x j : ℤ)) i := by
    cases i with
    | inl i => simp only [eb, Sum.elim_inl, pow_zero, one_dvd]
    | inr i =>
      simp only [eb, Sum.elim_inr]
      by_cases hi : (i : ℕ)+1 < n
      · rw [if_pos hi]
        dsimp only [M]
        rw [comparison_right, successor_apply _ _ hi]
        simp only [x, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul, Nat.cast_pow,
          pow_succ, hzcast]
        rw [show -(((2 : ℤ)^k)^(i : ℕ)*(2 : ℤ)^k*X)+((2 : ℤ)^k)^(i : ℕ)*Y =
          ((2 : ℤ)^k)^(i : ℕ)*((Y : ℤ)-(2 : ℤ)^k*X) by ring]
        exact dvd_mul_of_dvd_right (by simpa only [neg_sub] using (dvd_neg.mpr hT')) _
      · simp only [if_neg hi, pow_zero, one_dvd]
  let D := ∏ i : Fin n, z^(i : ℕ)
  have hD : (∏ i : Fin n, z^(i : ℕ)) = D := rfl
  have hzk : 2^k = z := rfl
  have hcoord : (∏ i, x i) = D^2*(X*Y)^n := by
    rw [Fintype.prod_sum_type]
    simp only [x, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hD]
    rw [mul_pow]
    ring
  have hdivisors : (∏ i, 2^(ea i)*3^(eb i)) = D^2*((2^a)^n*(3^b)^(n-1)) := by
    rw [Finset.prod_mul_distrib, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [ea, eb, Sum.elim_inl, Sum.elim_inr, pow_zero, Finset.prod_const_one,
      one_mul, pow_add, pow_mul, hzk, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hD, ternary_product n b hn]
    ring
  have hlt : (X*Y)^n*H < (2^a)^n*(3^b)^(n-1) := by
    apply Nat.lt_of_mul_lt_mul_right
    show ((X*Y)^n*H)*3^b < ((2^a)^n*(3^b)^(n-1))*3^b
    calc
      _ ≤ (X*Y)^n*H^2 := by
        simpa only [pow_two, mul_assoc] using Nat.mul_le_mul_left ((X*Y)^n*H) hTH
      _ < (2^a*3^b)^n := hv
      _ = _ := by rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have hprod : (∏ i, x i)*H < (∏ i, 2^(ea i)*3^(eb i)) := by
    rw [hcoord, hdivisors, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hlt (by dsimp only [D]; positivity)
  obtain ⟨c, hcT, hzero⟩ := hcover x ea eb (H^n) hpos hupper ha hb (by
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left hprod hn.ne')
  refine ⟨c, hcT, ?_⟩
  rw [Fintype.sum_sum_type] at hzero
  simpa only [coefficient_eval, Finset.sum_mul, x, z, Sum.elim_inl, Sum.elim_inr,
    Nat.cast_mul, Nat.cast_pow, mul_assoc] using hzero

end SyracuseAmp

/-!
# Ternary divisors of polynomials on dyadic arguments

An integer relation cover on powers of the argument gives a finite
set of polynomial roots outside which the ternary divisor is bounded.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- A power of three dividing a polynomial value is bounded by the dyadic argument. -/
theorem polynomial_bound (hc : integer_cover) (C : Polynomial ℤ) (hC : C ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    ∃ Z₀ : ℕ, ∀ k s : ℕ, Z₀ ≤ 2^k →
      (3 : ℤ)^s ∣ C.eval ((2^k : ℕ) : ℤ) → ((3 : ℕ)^s)^m ≤ 2^k := by
  let n := max 2 (C.natDegree+1)
  have hn : 2 ≤ n := le_max_left _ _
  let c := Polynomial.toFn n C
  have hp : coefficientPoly c = C :=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
      ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
  have hc' : c ≠ 0 := by
    intro h
    apply hC
    rw [h, coefficientPoly, map_zero] at hp
    exact hp.symm
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hc' (funext h)
  let M := (1 : Matrix (Fin n) (Fin n) ℤ).updateRow j c
  have hrows : (∑ i : Fin n, c i • (1 : Matrix (Fin n) (Fin n) ℤ) i) = c := by
    funext i
    simp [Finset.sum_apply, Matrix.one_apply]
  have hdet := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℤ) j c
  rw [hrows, Matrix.det_one, smul_eq_mul, mul_one] at hdet
  obtain ⟨T, hT, hcover⟩ := hc (Fin n) (by simpa using hn) 1 M (by simp)
    (by rw [show M.det = c j from hdet]; exact hj) (m*n) (Nat.mul_pos hm (by omega : 0 < n))
  obtain ⟨Z₀, hZ⟩ := finite_cutoff T (fun f z => (coefficientPoly f).eval (z : ℤ) ≠ 0)
    (fun f hf => root_cutoff _ (coefficient_ne_zero (hT f hf)))
  refine ⟨Z₀, ?_⟩
  intro k s hk hs
  let z : ℕ := 2^k
  let x (i : Fin n) := z^(i : ℕ)
  let a (i : Fin n) := k*(i : ℕ)
  let b (i : Fin n) := if i = j then s else 0
  have hz : 0 < z := by dsimp only [z]; positivity
  have ha (i : Fin n) : (2 : ℤ)^(a i) ∣
      (1 : Matrix (Fin n) (Fin n) ℤ).mulVec (fun i => (x i : ℤ)) i := by
    rw [Matrix.one_mulVec]
    simp only [x, a, z, Nat.cast_pow, Nat.cast_ofNat, pow_mul, dvd_refl]
  have hb (i : Fin n) : (3 : ℤ)^(b i) ∣ M.mulVec (fun i => (x i : ℤ)) i := by
    by_cases hi : i = j
    · subst i
      dsimp only [M, b]
      rw [if_pos rfl, Matrix.updateRow_mulVec, Function.update_self]
      change (3 : ℤ)^s ∣ ∑ i, c i * (x i : ℤ)
      simpa only [x, z, Nat.cast_pow, ← coefficient_eval, hp] using hs
    · simp only [b, if_neg hi, pow_zero, one_dvd]
  have hprod : (∏ i : Fin n, 2^(a i)*3^(b i)) = (∏ i : Fin n, x i)*3^s := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp only [x, a, z, pow_mul]
    · rw [Finset.prod_eq_single j]
      · simp only [b, if_pos rfl]
      · intro i _ hi
        simp only [b, if_neg hi, pow_zero]
      · simp
  by_contra! hviol
  have hdeficit : (∏ i : Fin n, x i)^(m*n)*z^n <
      (∏ i : Fin n, 2^(a i)*3^(b i))^(m*n) := by
    rw [hprod, mul_pow, pow_mul (3^s : ℕ) m n]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hviol (by omega)) (by positivity)
  obtain ⟨f, hf, hzero⟩ := hcover x a b (z^n)
    (fun i => pow_pos hz _) (fun i => Nat.pow_le_pow_right hz i.isLt.le) ha hb hdeficit
  apply hZ z hk f hf
  simpa only [coefficient_eval, x, Nat.cast_pow] using hzero

end SyracuseAmp

/-!
# The bracket of an exceptional relation

The same bracket multiplies both inputs to a multiple of the ternary
divisor. Taking the smaller input and cancelling the gcd isolates a
power of three that divides the bracket itself.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- A signed divisor of a nonzero difference is bounded by the larger input. -/
theorem signed_difference_bound {A X Y : ℕ} (hne : X ≠ Y)
    (hd : (A : ℤ) ∣ (X : ℤ)-Y) : A ≤ max X Y := by
  have hn : (X : ℤ)-Y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne : (X : ℤ) ≠ Y)
  have hpos : 0 < ((X : ℤ)-Y).natAbs := Int.natAbs_pos.mpr hn
  have hnat : A ∣ ((X : ℤ)-Y).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  apply (Nat.le_of_dvd hpos hnat).trans
  rcases le_total X Y with hxy | hyx
  · rw [← Int.natAbs_neg, neg_sub, ← Nat.cast_sub hxy, Int.natAbs_natCast, max_eq_right hxy]
    exact Nat.sub_le _ _
  · rw [← Nat.cast_sub hyx, Int.natAbs_natCast, max_eq_left hyx]
    exact Nat.sub_le _ _

/-- A relation puts the bracket times either input in the scaled difference ideal. -/
theorem bracket_multiple {T X Y z : ℕ} {p q : ℤ}
    (hr : p*(X : ℤ)+q*(Y : ℤ) = 0) (hd : (T : ℤ) ∣ (z : ℤ)*X-Y) :
    (T : ℤ) ∣ (p+(z : ℤ)*q)*(min X Y : ℕ) := by
  rcases le_total X Y with hxy | hyx
  · rw [min_eq_left hxy]
    have he : (p+(z : ℤ)*q)*X = q*((z : ℤ)*X-Y) := by
      calc
        _ = (p*(X : ℤ)+q*(Y : ℤ))+q*((z : ℤ)*X-Y) := by ring
        _ = _ := by rw [hr, zero_add]
    rw [he]
    exact dvd_mul_of_dvd_right hd _
  · rw [min_eq_right hyx]
    have he : (p+(z : ℤ)*q)*Y = (-p)*((z : ℤ)*X-Y) := by
      calc
        _ = (z : ℤ)*(p*(X : ℤ)+q*(Y : ℤ))+(-p)*((z : ℤ)*X-Y) := by ring
        _ = _ := by rw [hr, mul_zero, zero_add]
    rw [he]
    exact dvd_mul_of_dvd_right hd _

/-- The bracket of a nontrivial relation cannot vanish at a nonzero scaled difference. -/
theorem bracket_nonzero {X Y z : ℕ} {p q : ℤ} (hcoeff : p ≠ 0 ∨ q ≠ 0)
    (hscaled : z*X ≠ Y) (hr : p*(X : ℤ)+q*(Y : ℤ) = 0) :
    p+(z : ℤ)*q ≠ 0 := by
  intro hb
  have he : q*((z : ℤ)*X-Y) = 0 := by
    calc
      _ = (p+(z : ℤ)*q)*X-(p*(X : ℤ)+q*(Y : ℤ)) := by ring
      _ = _ := by rw [hb, hr, zero_mul, sub_zero]
  have hzn : (z : ℤ)*X-Y ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hscaled
  have hq : q = 0 := (mul_eq_zero.mp he).resolve_right hzn
  exact (hcoeff.resolve_right (not_not_intro hq)) (by simpa only [hq, mul_zero, add_zero] using hb)

/-- Cancelling the gcd with the smaller input leaves a divisor of the bracket. -/
theorem quotient_divides {T V : ℕ} {R : ℤ} (hT : 0 < T) (hd : (T : ℤ) ∣ R*V) :
    (↑(T/Nat.gcd T V) : ℤ) ∣ R := by
  let d := Nat.gcd T V
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hT
  have ht : (T/d)*d = T := Nat.div_mul_cancel (Nat.gcd_dvd_left T V)
  have hv : (V/d)*d = V := Nat.div_mul_cancel (Nat.gcd_dvd_right T V)
  have hc : Nat.Coprime (T/d) (V/d) := Nat.coprime_div_gcd_div_gcd hdpos
  have hnat : T ∣ R.natAbs*V := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have he : d*(R.natAbs*(V/d)) = R.natAbs*V := by
    calc
      _ = R.natAbs*((V/d)*d) := by ac_rfl
      _ = _ := by rw [hv]
  have hcancel : T/d ∣ R.natAbs*(V/d) := by
    apply Nat.dvd_of_mul_dvd_mul_left hdpos
    rw [mul_comm d (T/d), ht, he]
    exact hnat
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact hc.dvd_of_dvd_mul_right hcancel

/-- The bracket times the smaller input bounds any divisor once the bracket is nonzero. -/
theorem bracket_absolute_bound {T V : ℕ} {R : ℤ} (hV : 0 < V) (hR : R ≠ 0)
    (hd : (T : ℤ) ∣ R*V) : T ≤ R.natAbs*V := by
  apply Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hR) hV)
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

end SyracuseAmp

/-!
# Bounded dyadic factors

For each specified dyadic factor, the two-coordinate relation cover
gives a finite upper bound for the absolute relation brackets.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- Bounds by the larger and smaller inputs combine into the mixed product bound. -/
theorem pair_from_bounds {m X Y A T H : ℕ} (ha : A ≤ max X Y)
    (ht : T^m ≤ (min X Y)^m*H) : (A*T)^m ≤ (X*Y)^m*H := by
  have hprod : max X Y * min X Y = X*Y := by
    rcases le_total X Y with h | h
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · rw [max_eq_left h, min_eq_right h]
  calc
    _ = A^m*T^m := mul_pow _ _ _
    _ ≤ (max X Y)^m*((min X Y)^m*H) := Nat.mul_le_mul (Nat.pow_le_pow_left ha _) ht
    _ = _ := by rw [← mul_assoc, ← mul_pow, hprod]

/-- For one specified multiplier, a sufficiently large box satisfies the pair estimate. -/
theorem small_pair (hc : integer_cover) (m : ℕ) (hm : 0 < m) (z : ℕ) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ X Y a b : ℕ, 0 < X → 0 < Y → X ≠ Y → z*X ≠ Y →
      X ≤ H → Y ≤ H → (2 : ℤ)^a ∣ (X : ℤ)-Y → (3 : ℤ)^b ∣ (z : ℤ)*X-Y →
        (2^a*3^b)^m ≤ (X*Y)^m*H := by
  let L : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -(z : ℤ), 1]
  have hL : L.det ≠ 0 := by simp [L, Matrix.det_fin_two]
  have hM : M.det ≠ 0 := by simp [M, Matrix.det_fin_two]
  obtain ⟨T, hT, hcover⟩ := hc (Fin 2) (by decide) L M hL hM m hm
  let cost (c : Fin 2 → ℤ) := (c 0+(z : ℤ)*c 1).natAbs^m
  refine ⟨T.sup cost, ?_⟩
  intro H hH X Y a b hX hY hne hscaled hXH hYH ha hb
  by_contra! hv
  let x : Fin 2 → ℕ := ![X,Y]
  let ea : Fin 2 → ℕ := ![0,a]
  let eb : Fin 2 → ℕ := ![0,b]
  have hpos (i : Fin 2) : 0 < x i := by fin_cases i <;> first | exact hX | exact hY
  have hupper (i : Fin 2) : x i ≤ H := by fin_cases i <;> first | exact hXH | exact hYH
  have ha' (i : Fin 2) : (2 : ℤ)^(ea i) ∣ L.mulVec (fun j => (x j : ℤ)) i := by
    fin_cases i
    · simp [ea]
    · have h := dvd_neg.mpr ha
      simpa [ea, L, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, neg_sub, sub_eq_add_neg,
        add_comm] using h
  have hb' (i : Fin 2) : (3 : ℤ)^(eb i) ∣ M.mulVec (fun j => (x j : ℤ)) i := by
    fin_cases i
    · simp [eb]
    · have h := dvd_neg.mpr hb
      simpa [eb, M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, neg_sub, sub_eq_add_neg,
        add_comm] using h
  obtain ⟨c, hcT, hrel⟩ := hcover x ea eb H hpos hupper ha' hb' (by
    simpa [x, ea, eb, Fin.prod_univ_two] using hv)
  have hcoeff : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra! h
    apply hT c hcT
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hrel' : c 0*(X : ℤ)+c 1*(Y : ℤ) = 0 := by
    simpa [x, Fin.sum_univ_two] using hrel
  have hbR := bracket_nonzero hcoeff hscaled hrel'
  have hdR := bracket_multiple hrel' (by exact_mod_cast hb : ((3^b : ℕ) : ℤ) ∣ (z : ℤ)*X-Y)
  have hTabs := bracket_absolute_bound (lt_min hX hY) hbR hdR
  have hcost : cost c ≤ H := (Finset.le_sup (f := cost) hcT).trans hH
  have hTb : (3^b)^m ≤ (min X Y)^m*H := by
    calc
      _ ≤ ((c 0+(z : ℤ)*c 1).natAbs*min X Y)^m := Nat.pow_le_pow_left hTabs _
      _ = (min X Y)^m*cost c := by simp only [cost, mul_pow, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hcost
  exact hv.not_ge (pair_from_bounds
    (signed_difference_bound hne (by exact_mod_cast ha)) hTb)

end SyracuseAmp

/-!
# The two-prime pair estimate

A polynomial cutoff handles all sufficiently large dyadic
multipliers. The remaining finite set uses the two-coordinate cover.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- The first coefficient polynomial of a relation on two copies. -/
private noncomputable abbrev leftPoly {n : ℕ} (c : Fin n ⊕ Fin n → ℤ) : Polynomial ℤ :=
  coefficientPoly (fun i => c (Sum.inl i))

/-- The second coefficient polynomial of a relation on two copies. -/
private noncomputable abbrev rightPoly {n : ℕ} (c : Fin n ⊕ Fin n → ℤ) : Polynomial ℤ :=
  coefficientPoly (fun i => c (Sum.inr i))

/-- Substitution of the scaled difference leaves this bracket polynomial. -/
private noncomputable abbrev bracketPoly {n : ℕ} (c : Fin n ⊕ Fin n → ℤ) : Polynomial ℤ :=
  leftPoly c + Polynomial.X * rightPoly c

/-- A nonzero relation cannot have both coefficient polynomials zero. -/
private theorem polynomials_nonzero {n : ℕ} {c : Fin n ⊕ Fin n → ℤ} (hc : c ≠ 0) :
    leftPoly c ≠ 0 ∨ rightPoly c ≠ 0 := by
  by_contra! h
  have hl : (fun i => c (Sum.inl i)) = 0 := by
    by_contra hne
    exact coefficient_ne_zero hne h.1
  have hr : (fun i => c (Sum.inr i)) = 0 := by
    by_contra hne
    exact coefficient_ne_zero hne h.2
  apply hc
  funext i
  cases i with
  | inl i => exact congrFun hl i
  | inr i => exact congrFun hr i

/-- Each nontrivial relation has a common cutoff for its roots and ternary divisors. -/
private theorem relation_cutoff {n : ℕ} (hc : integer_cover) (m : ℕ) (hm : 0 < m)
    (c : Fin n ⊕ Fin n → ℤ) (hn : c ≠ 0) :
    ∃ Z : ℕ, ∀ z ≥ Z,
      ((leftPoly c).eval (z : ℤ) ≠ 0 ∨ (rightPoly c).eval (z : ℤ) ≠ 0) ∧
      (∀ k s : ℕ, z = 2^k → bracketPoly c ≠ 0 →
        (3 : ℤ)^s ∣ (bracketPoly c).eval (z : ℤ) → ((3 : ℕ)^s)^m ≤ z) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ z ≥ N,
      (leftPoly c).eval (z : ℤ) ≠ 0 ∨ (rightPoly c).eval (z : ℤ) ≠ 0 := by
    rcases polynomials_nonzero hn with h | h
    · obtain ⟨N, hN⟩ := root_cutoff _ h
      exact ⟨N, fun z hz => Or.inl (hN z hz)⟩
    · obtain ⟨N, hN⟩ := root_cutoff _ h
      exact ⟨N, fun z hz => Or.inr (hN z hz)⟩
  by_cases hb : bracketPoly c = 0
  · exact ⟨N, fun z hz => ⟨hN z hz, fun _ _ _ h => (h hb).elim⟩⟩
  · obtain ⟨M, hM⟩ := polynomial_bound hc _ hb m hm
    refine ⟨max N M, fun z hz => ⟨hN z ((le_max_left _ _).trans hz), ?_⟩⟩
    intro k s hz' _ hd
    subst z
    exact hM k s ((le_max_right _ _).trans hz) hd

/-- The finite integer relation cover implies the mixed divisibility estimate. -/
theorem pair_of_cover (hc : integer_cover) : pair_estimate := by
  intro m hm
  obtain ⟨T, hT, hcover⟩ := copy_cover hc (2*m) (by omega)
  obtain ⟨Z, hZ⟩ := finite_cutoff T (fun c z =>
    ((leftPoly c).eval (z : ℤ) ≠ 0 ∨ (rightPoly c).eval (z : ℤ) ≠ 0) ∧
    (∀ k s : ℕ, z = 2^k → bracketPoly c ≠ 0 →
      (3 : ℤ)^s ∣ (bracketPoly c).eval (z : ℤ) → ((3 : ℕ)^s)^m ≤ z))
    (fun c hcT => relation_cutoff hc m hm c (hT c hcT))
  obtain ⟨H₀, hsmall⟩ := finite_cutoff (Finset.range Z) (fun z H =>
    ∀ X Y a b : ℕ, 0 < X → 0 < Y → X ≠ Y → z*X ≠ Y →
      X ≤ H → Y ≤ H → (2 : ℤ)^a ∣ (X : ℤ)-Y → (3 : ℤ)^b ∣ (z : ℤ)*X-Y →
        (2^a*3^b)^m ≤ (X*Y)^m*H) (fun z _ => small_pair hc m hm z)
  refine ⟨H₀, ?_⟩
  intro X Y a b k H hH hX hY hne hscaled hXH hYH ha hb
  let z : ℕ := 2^k
  have hz : 0 < z := by dsimp only [z]; positivity
  have hzcast : (z : ℤ) = (2 : ℤ)^k := by simp [z]
  have hzX : z ≤ z*X := by
    simpa only [mul_one] using Nat.mul_le_mul_left z (show 1 ≤ X from hX)
  have hXz : X ≤ z*X := by
    simpa only [one_mul] using Nat.mul_le_mul_right X (show 1 ≤ z from hz)
  have hzH := hzX.trans hXH
  by_cases hsmallz : z < Z
  · exact hsmall H hH z (Finset.mem_range.mpr hsmallz) X Y a b hX hY hne hscaled
      (hXz.trans hXH) hYH ha (by simpa only [hzcast] using hb)
  · by_contra! hv
    have hb' : ((3^b : ℕ) : ℤ) ∣ ((z*X : ℕ) : ℤ)-Y := by
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hzcast] using hb
    have hTH := (signed_difference_bound hscaled hb').trans (max_le hXH hYH)
    have hdef : (X*Y)^(2*m)*H^2 < (2^a*3^b)^(2*m) := by
      rw [Nat.mul_comm 2 m, pow_mul, pow_mul]
      simpa only [mul_pow] using Nat.pow_lt_pow_left hv (by decide : (2 : ℕ) ≠ 0)
    obtain ⟨c, hcT, hrel⟩ := hcover X Y a b k H hX hY hXH hYH hTH ha hb hdef
    have hgood := hZ z (le_of_not_gt hsmallz) c hcT
    have hnonzero := bracket_nonzero hgood.1 hscaled hrel
    have heval : (bracketPoly c).eval (z : ℤ) =
        (leftPoly c).eval (z : ℤ)+(z : ℤ)*(rightPoly c).eval (z : ℤ) := by
      simp [bracketPoly]
    have hR : bracketPoly c ≠ 0 := by
      intro h
      apply hnonzero
      rw [← heval, h, Polynomial.eval_zero]
    have hdiv := bracket_multiple hrel
      (by simpa only [Nat.cast_mul] using hb' : ((3^b : ℕ) : ℤ) ∣ (z : ℤ)*X-Y)
    let d := Nat.gcd (3^b) (min X Y)
    have hd : d ∣ 3^b := Nat.gcd_dvd_left _ _
    have hqmul : (3^b/d)*d = (3 : ℕ)^b := Nat.div_mul_cancel hd
    have hq : (3^b/d) ∣ (3 : ℕ)^b := ⟨d, hqmul.symm⟩
    obtain ⟨s, _, hquot⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hq
    have hsdiv : (3 : ℤ)^s ∣ (bracketPoly c).eval (z : ℤ) := by
      rw [heval]
      have h := quotient_divides (by positivity : 0 < (3 : ℕ)^b) hdiv
      change (↑(3^b/d) : ℤ) ∣ _ at h
      simpa only [hquot, Nat.cast_pow, Nat.cast_ofNat, z, leftPoly, rightPoly] using h
    have hs := (hgood.2 k s rfl hR hsdiv).trans hzH
    have hdV : d ≤ min X Y := Nat.le_of_dvd (lt_min hX hY) (Nat.gcd_dvd_right _ _)
    have hTb : (3^b)^m ≤ (min X Y)^m*H := by
      calc
        _ = (3^s*d)^m := by rw [← hquot, hqmul]
        _ = d^m*(3^s)^m := by rw [mul_pow, mul_comm]
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hdV _) hs
    exact hv.not_ge (pair_from_bounds
      (signed_difference_bound hne (by exact_mod_cast ha)) hTb)

end SyracuseAmp

/-!
# A lap of the reduced numerator orbit

The reference cut is any cut with the common small height bound.
Only periodically indexed positive exponents and integer rows enter
the finite estimates.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Exact positive rows over a single lap, extended periodically. -/
structure Cycle where
  /-- The period of the word. -/
  p : ℕ
  /-- Positive additive term in the rows. -/
  K : ℕ
  /-- A height bound in bits for the reference cut. -/
  B : ℕ
  /-- Periodic letters. -/
  e : ℕ → ℕ
  /-- Periodic numerators. -/
  X : ℕ → ℕ
  /-- Nonempty lap. -/
  hp : 0 < p
  /-- Positive denominator. -/
  hK : 0 < K
  /-- All exponents are positive. -/
  he : ∀ i, 0 < e i
  /-- Positive numerators. -/
  hx : ∀ i, 0 < X i
  /-- All numerators have the same odd parity. -/
  hodd : ∀ i, X i % 2 ≠ 0
  /-- Periodicity of the exponents. -/
  ep : ∀ i, e (i+p) = e i
  /-- Periodicity of the numerators. -/
  xp : ∀ i, X (i+p) = X i
  /-- Low reference cut. -/
  hlow : X 0 + K ≤ 2^B
  /-- Exact one-row relation. -/
  row : ∀ i, 2^e i * X (i+1) = 3 * X i + K
  /-- Distinctness of numerators at a proper lag. -/
  hneq : ∀ i t, 0 < t → t < p → X i ≠ X (i+t)

namespace Cycle

/-- Changed sources over one lap. -/
def changes (C : Cycle) (t : ℕ) : Finset ℕ :=
  (Finset.range C.p).filter fun i => C.e i ≠ C.e (i+t)

/-- Number of changed letters under a translation. -/
def d (C : Cycle) (t : ℕ) : ℕ := (C.changes t).card

/-- Letter sum of the specified cyclic interval. -/
def clock (C : Cycle) (a L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, C.e (a+i)

/-- Order of a translation of the positions. -/
def order (C : Cycle) (t : ℕ) : ℕ := C.p / Nat.gcd t C.p

end Cycle
end SyracuseRotation

/-!
# Forward height and matched rows

The forward orbit grows by at most three halves at each row. A matched
segment gives a dyadic divisor of the difference at its initial cut.
Combining these two facts bounds the length of the segment.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A positive exponent bounds the one-row increase by three halves. -/
theorem row_growth_sharp (C : Cycle) (i : ℕ) :
    2 * (C.X (i+1) + C.K) ≤ 3 * (C.X i + C.K) := by
  have he : (2 : ℕ)^1 ≤ 2^C.e i := Nat.pow_le_pow_right (by decide) (C.he i)
  rw [pow_one] at he
  have h := Nat.mul_le_mul_right (C.X (i+1)) he
  rw [C.row] at h
  omega

/-- The exact dyadic comparison for the ternary factor at exponent two hundred. -/
private theorem ternary_upper_power : (3 : ℕ)^200 ≤ 2^317 := by
  rw [show (317 : ℕ) = 200+117 by decide, pow_add]
  decide

/-- Bound the lifted height at a forward cut using integer powers. -/
theorem forward_power (C : Cycle) (i : ℕ) :
    (C.X i+C.K)^200 ≤ 2^(200*C.B+117*i) := by
  induction i with
  | zero =>
    calc
      _ ≤ ((2 : ℕ)^C.B)^200 := Nat.pow_le_pow_left C.hlow 200
      _ = _ := by
        rw [← pow_mul]
        congr 1
        omega
  | succ i ih =>
    have hstep := Nat.pow_le_pow_left (C.row_growth_sharp i) 200
    rw [mul_pow, mul_pow] at hstep
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ)^200)
    calc
      (2 : ℕ)^200 * (C.X (i+1)+C.K)^200 ≤ 3^200 * (C.X i+C.K)^200 := hstep
      _ ≤ 2^317 * 2^(200*C.B+117*i) := Nat.mul_le_mul ternary_upper_power ih
      _ = 2^200 * 2^(200*C.B+117*(i+1)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega

/-- Subtraction transports the absolute difference across a matched row. -/
theorem matching_difference (C : Cycle) (a t : ℕ)
    (h : C.e a = C.e (a+t)) :
    2^C.e a * Nat.dist (C.X (a+1)) (C.X (a+1+t)) =
      3 * Nat.dist (C.X a) (C.X (a+t)) := by
  have hrow := C.row (a+t)
  rw [← h, show a+t+1 = a+1+t by omega] at hrow
  rw [← Nat.dist_mul_left, C.row, hrow, Nat.dist_add_add_right, Nat.dist_mul_left]

/-- Each matched row contributes a factor of two to the starting difference. -/
theorem matching_dvd (C : Cycle) (a t m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+t)) :
    (2 : ℕ)^m ∣ Nat.dist (C.X a) (C.X (a+t)) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have htail (i : ℕ) (hi : i < m) : C.e (a+1+i) = C.e (a+1+i+t) := by
      rw [show a+1+i = a+(i+1) by omega]
      exact h (i+1) (by omega)
    have he : 2 ∣ (2 : ℕ)^C.e a := by
      simpa only [pow_one] using pow_dvd_pow (2 : ℕ) (C.he a)
    have hd : (2 : ℕ)^(m+1) ∣ 2^C.e a * Nat.dist (C.X (a+1)) (C.X (a+1+t)) := by
      rw [pow_succ']
      exact mul_dvd_mul he (ih (a+1) htail)
    have hs : C.e a = C.e (a+t) := by simpa only [Nat.add_zero] using h 0 (by omega)
    rw [C.matching_difference a t hs] at hd
    exact (((by decide : Nat.Coprime 2 3).pow_left (m+1)).dvd_mul_left).mp hd

/-- The larger starting height bounds the length of a matched segment at a proper lag. -/
theorem match_cap (C : Cycle) (a t m : ℕ) (ht : 0 < t) (hlt : t < C.p)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+t)) :
    200*m ≤ 200*C.B+117*(a+t) := by
  have hd := Nat.le_of_dvd (Nat.dist_pos_of_ne (C.hneq a t ht hlt)) (C.matching_dvd a t m h)
  obtain ⟨i, hi, hx⟩ : ∃ i ≤ a+t, (2 : ℕ)^m ≤ C.X i := by
    rcases le_total (C.X a) (C.X (a+t)) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at hd
      exact ⟨a+t, le_rfl, hd.trans (Nat.sub_le _ _)⟩
    · rw [Nat.dist_eq_sub_of_le_right hle] at hd
      exact ⟨a, Nat.le_add_right _ _, hd.trans (Nat.sub_le _ _)⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    (2 : ℕ)^(200*m) = (2^m)^200 := by rw [← pow_mul, Nat.mul_comm 200 m]
    _ ≤ (C.X i+C.K)^200 := Nat.pow_le_pow_left (hx.trans (Nat.le_add_right _ _)) 200
    _ ≤ 2^(200*C.B+117*i) := C.forward_power i
    _ ≤ 2^(200*C.B+117*(a+t)) := Nat.pow_le_pow_right (by decide) (by omega)

end SyracuseRotation.Cycle

/-!
# Matched rows around a mismatch

A common future preserves the strict order seen at the minimum cut.
Matched past and future rows give ternary and dyadic divisors,
respectively, at the mismatch.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Strict order at the end of a matched segment holds at its start. -/
private theorem matching_order (C : Cycle) (a L m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+L))
    (hend : C.X (a+m) < C.X (a+m+L)) :
    C.X a < C.X (a+L) := by
  induction m generalizing a with
  | zero => simpa only [Nat.add_zero] using hend
  | succ m ih =>
    have he : C.e a = C.e (a+L) := by
      simpa only [Nat.add_zero] using h 0 (Nat.zero_lt_succ m)
    have htail (i : ℕ) (hi : i < m) : C.e (a+1+i) = C.e (a+1+i+L) := by
      rw [show a+1+i = a+(i+1) by omega]
      exact h (i+1) (by omega)
    have hnext := ih (a+1) htail (by
      rw [show a+1+m = a+(m+1) by omega]
      exact hend)
    by_contra! hle
    have hr := C.row (a+L)
    rw [← he, show a+L+1 = a+1+L by omega] at hr
    have hmul : 2^C.e a * C.X (a+1+L) ≤ 2^C.e a * C.X (a+1) := by
      rw [hr, C.row]
      omega
    exact (not_le_of_gt hnext) (Nat.le_of_mul_le_mul_left hmul (by positivity))

/-- The post-mismatch state precedes its partner in height when the paths match to the minimum. -/
theorem lower_after (C : Cycle) (z L : ℕ) (hz : z < C.p) (hL : 0 < L) (hl : L < C.p)
    (hmin : ∀ j, C.X 0 ≤ C.X j)
    (h : ∀ j, z < j → j < C.p → C.e j = C.e (j+L)) :
    C.X (z+1) < C.X (z+1+L) := by
  have hproper : C.X 0 ≠ C.X L := by
    simpa only [Nat.zero_add] using C.hneq 0 L hL hl
  have hmin' : C.X 0 < C.X L := lt_of_le_of_ne (hmin L) hproper
  have hp : C.X C.p < C.X (C.p+L) := by
    have hp0 : C.X C.p = C.X 0 := by simpa only [Nat.zero_add] using C.xp 0
    rw [hp0, Nat.add_comm C.p L, C.xp]
    exact hmin'
  have hend : z+1+(C.p-(z+1)) = C.p := by omega
  apply C.matching_order (z+1) L (C.p-(z+1))
  · intro i hi
    exact h _ (by omega) (by omega)
  · rwa [hend]

/-- The common future gives a dyadic divisor of the positive difference after the mismatch. -/
theorem future_dvd (C : Cycle) (z L M : ℕ)
    (hxy : C.X (z+1) < C.X (z+1+L))
    (h : ∀ j, z < j → j ≤ z+M → C.e j = C.e (j+L)) :
    2^M ∣ C.X (z+1+L)-C.X (z+1) := by
  rw [← Nat.dist_eq_sub_of_le hxy.le]
  exact C.matching_dvd (z+1) L M (fun i hi => h _ (by omega) (by omega))

/-- Each matched past row contributes a factor of three to the terminal difference. -/
theorem matching_past_dvd (C : Cycle) (a L m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+L)) :
    (3 : ℕ)^m ∣ Nat.dist (C.X (a+m)) (C.X (a+m+L)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih fun i hi => h i (by omega)
    have hrow := C.matching_difference (a+m) L (h m (by omega))
    rw [show a+(m+1) = a+m+1 by omega]
    have hmul : (3 : ℕ)^(m+1) ∣ 2^C.e (a+m) *
        Nat.dist (C.X (a+m+1)) (C.X (a+m+1+L)) := by
      rw [hrow, pow_succ']
      exact mul_dvd_mul (dvd_refl 3) hprev
    exact ((((by decide : Nat.Coprime 3 2).pow_left (m+1)).pow_right
      (C.e (a+m))).dvd_mul_left).mp hmul

/-- The common past and mismatch supply the ternary divisor after rescaling. -/
theorem past_dvd (C : Cycle) (z L A : ℕ) (hA : A ≤ z)
    (he : C.e (z+L) ≤ C.e z)
    (h : ∀ j, z-A ≤ j → j < z → C.e j = C.e (j+L)) :
    3^(A+1) ∣ 2^(C.e z-C.e (z+L))*C.X (z+1) - C.X (z+1+L) := by
  let x := 2^(C.e z-C.e (z+L))*C.X (z+1)
  let y := C.X (z+1+L)
  have hprev : (3 : ℕ)^A ∣ Nat.dist (C.X z) (C.X (z+L)) := by
    have hh := C.matching_past_dvd (z-A) L A (fun i hi => h _ (by omega) (by omega))
    simpa only [Nat.sub_add_cancel hA] using hh
  have hx : 2^C.e (z+L) * x = 3*C.X z+C.K := by
    dsimp only [x]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le he, C.row]
  have hy : 2^C.e (z+L) * y = 3*C.X (z+L)+C.K := by
    simpa only [y, show z+L+1 = z+1+L by omega] using C.row (z+L)
  have hrow : 2^C.e (z+L) * Nat.dist x y = 3 * Nat.dist (C.X z) (C.X (z+L)) := by
    rw [← Nat.dist_mul_left, hx, hy, Nat.dist_add_add_right, Nat.dist_mul_left]
  have hmul : (3 : ℕ)^(A+1) ∣ 2^C.e (z+L) * Nat.dist x y := by
    rw [hrow, pow_succ']
    exact mul_dvd_mul (dvd_refl 3) hprev
  have hdist : (3 : ℕ)^(A+1) ∣ Nat.dist x y :=
    ((((by decide : Nat.Coprime 3 2).pow_left (A+1)).pow_right
      (C.e (z+L))).dvd_mul_left).mp hmul
  change 3^(A+1) ∣ x-y
  rcases le_total y x with hyx | hxy
  · rwa [Nat.dist_eq_sub_of_le_right hyx] at hdist
  · rw [Nat.sub_eq_zero_of_le hxy]
    exact dvd_zero _

end SyracuseRotation.Cycle

/-!
# Growth along positive affine rows

Clock products control the states across a block. The same row bounds
control how many positions in a lap can carry a large exponent.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A single row increases the state plus the denominator by at most a factor of two. -/
private theorem row_growth (C : Cycle) (i : ℕ) :
    C.X (i+1) + C.K ≤ 2 * (C.X i + C.K) := by
  have he : (2 : ℕ)^1 ≤ 2^C.e i := Nat.pow_le_pow_right (by decide) (C.he i)
  rw [pow_one] at he
  have h := Nat.mul_le_mul_right (C.X (i+1)) he
  rw [C.row] at h
  omega

/-- Growth over an arbitrary block of rows. -/
theorem state_growth (C : Cycle) (a i : ℕ) :
    C.X (a+i)+C.K ≤ 2^i * (C.X a+C.K) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      C.X (a+(i+1))+C.K ≤ 2 * (C.X (a+i)+C.K) := by
        rw [← Nat.add_assoc]
        exact row_growth C (a+i)
      _ ≤ 2 * (2^i * (C.X a+C.K)) := Nat.mul_le_mul_left _ ih
      _ = 2^(i+1) * (C.X a+C.K) := by rw [pow_succ]; ring

/-- A bit bound on the current height bounds the next letter. -/
theorem letter_cap (C : Cycle) (i b : ℕ) (hh : C.X i+C.K ≤ 2^b) : C.e i ≤ b+2 := by
  have hx : 1 ≤ C.X (i+1) := C.hx (i+1)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    (2 : ℕ)^C.e i ≤ 2^C.e i * C.X (i+1) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^C.e i) hx
    _ = 3 * C.X i + C.K := C.row i
    _ ≤ 4 * (C.X i + C.K) := by omega
    _ ≤ 4 * 2^b := Nat.mul_le_mul_left _ hh
    _ = 2^(b+2) := by rw [pow_add]; ring

/-- Peel off the first letter of a nonempty block. -/
private theorem clock_head (C : Cycle) (a L : ℕ) :
    C.clock a (L+1) = C.e a + C.clock (a+1) L := by
  simp only [clock, Finset.sum_range_succ', Nat.add_zero]
  rw [add_comm (C.e a)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

/-- Omitting all the additive terms gives a lower clock product. -/
theorem clock_lower (C : Cycle) (a L : ℕ) :
    3^L * C.X a ≤ 2^(C.clock a L) * C.X (a+L) := by
  induction L generalizing a with
  | zero => simp [clock]
  | succ L ih =>
    rw [clock_head, pow_add (2 : ℕ), show a+(L+1) = (a+1)+L by omega]
    calc
      3^(L+1) * C.X a = 3^L * (3 * C.X a) := by rw [pow_succ]; ring
      _ ≤ 3^L * (3 * C.X a + C.K) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^C.e a * (3^L * C.X (a+1)) := by rw [← C.row a]; ring
      _ ≤ 2^C.e a * (2^(C.clock (a+1) L) * C.X ((a+1)+L)) :=
        Nat.mul_le_mul_left _ (ih (a+1))
      _ = (2^C.e a * 2^(C.clock (a+1) L)) * C.X ((a+1)+L) := by ring

/-- A block's clock product bounds the accumulated additive terms. -/
theorem clock_upper (C : Cycle) (a L : ℕ) :
    2^(C.clock a L) * (C.X (a+L)+C.K) ≤
      3^L * C.X a + 2^(C.clock a L) * 3^L * C.K := by
  induction L generalizing a with
  | zero => simp [clock]
  | succ L ih =>
    rw [clock_head, pow_add (2 : ℕ), show a+(L+1) = (a+1)+L by omega]
    let U : ℕ := 2^C.e a * 2^(C.clock (a+1) L)
    have hU : 0 < U := by
      dsimp [U]
      positivity
    have hscale : 1 + U ≤ 3 * U := by omega
    calc
      U * (C.X ((a+1)+L)+C.K) =
          2^C.e a * (2^(C.clock (a+1) L) * (C.X ((a+1)+L)+C.K)) := by
        dsimp [U]
        ring
      _ ≤ 2^C.e a * (3^L * C.X (a+1) + 2^(C.clock (a+1) L) * 3^L * C.K) :=
        Nat.mul_le_mul_left _ (ih (a+1))
      _ = 3^(L+1) * C.X a + 3^L * (1 + U) * C.K := by
        rw [mul_add, ← mul_left_comm, C.row a, pow_succ]
        dsimp [U]
        ring
      _ ≤ 3^(L+1) * C.X a + 3^L * (3 * U) * C.K := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hscale)) _
      _ = 3^(L+1) * C.X a + U * 3^(L+1) * C.K := by
        rw [pow_succ]
        ring

/-- At a selected row, a power of the threshold can be charged to its height. -/
private theorem selected_row (C : Cycle) (i u : ℕ) (he : u ≤ C.e i) :
    2^u * (C.X (i+1)+C.K) ≤ 2^(C.B+2) * (C.X i+C.K) := by
  have hK : 1 + C.K ≤ 2^C.B :=
    (Nat.add_le_add_right (C.hx 0) C.K).trans C.hlow
  have hx : C.K * 1 ≤ C.K * C.X (i+1) := Nat.mul_le_mul_left C.K (C.hx (i+1))
  have hy : C.X (i+1) + C.K ≤ (1+C.K) * C.X (i+1) := by
    rw [add_mul, one_mul]
    simpa only [mul_one] using Nat.add_le_add_left hx (C.X (i+1))
  calc
    (2 : ℕ)^u * (C.X (i+1)+C.K) ≤ 2^C.e i * ((1+C.K)*C.X (i+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) hy
    _ = (1+C.K) * (3*C.X i+C.K) := by rw [mul_left_comm, C.row]
    _ ≤ 2^C.B * (4*(C.X i+C.K)) := Nat.mul_le_mul hK (by omega)
    _ = 2^(C.B+2) * (C.X i+C.K) := by rw [pow_add]; ring

/-- Prefix induction bounds the number of selected large letters in a full lap. -/
theorem multiplicity (C : Cycle) (s : Finset ℕ) (u : ℕ)
    (hs : ∀ i ∈ s, i < C.p) (he : ∀ i ∈ s, u ≤ C.e i) :
    s.card * u ≤ 2*C.p + s.card * C.B := by
  let m (k : ℕ) := ((Finset.range k).filter (fun i => i ∈ s)).card
  have hprefix : ∀ k : ℕ, 2^(u*m k) * (C.X k+C.K) ≤
      2^(k+(C.B+1)*m k) * (C.X 0+C.K) := by
    intro k
    induction k with
    | zero => simp [m]
    | succ k ih =>
      by_cases hk : k ∈ s
      · have hm : m (k+1) = m k+1 := by
          simp [m, Finset.range_add_one, Finset.filter_insert, hk]
        rw [hm, show u*(m k+1) = u*m k+u by ring, pow_add (2 : ℕ) (u*m k) u, mul_assoc]
        calc
          2^(u*m k) * (2^u * (C.X (k+1)+C.K)) ≤
              2^(u*m k) * (2^(C.B+2) * (C.X k+C.K)) :=
            Nat.mul_le_mul_left _ (selected_row C k u (he k hk))
          _ = 2^(C.B+2) * (2^(u*m k) * (C.X k+C.K)) := by ring
          _ ≤ 2^(C.B+2) * (2^(k+(C.B+1)*m k) * (C.X 0+C.K)) :=
            Nat.mul_le_mul_left _ ih
          _ = 2^(k+1+(C.B+1)*(m k+1)) * (C.X 0+C.K) := by
            rw [show k+1+(C.B+1)*(m k+1) = (C.B+2)+(k+(C.B+1)*m k) by ring, pow_add]
            ring
      · have hm : m (k+1) = m k := by
          simp [m, Finset.range_add_one, Finset.filter_insert, hk]
        rw [hm]
        calc
          2^(u*m k) * (C.X (k+1)+C.K) ≤ 2^(u*m k) * (2*(C.X k+C.K)) :=
            Nat.mul_le_mul_left _ (row_growth C k)
          _ = 2 * (2^(u*m k) * (C.X k+C.K)) := by ring
          _ ≤ 2 * (2^(k+(C.B+1)*m k) * (C.X 0+C.K)) := Nat.mul_le_mul_left _ ih
          _ = 2^(k+1+(C.B+1)*m k) * (C.X 0+C.K) := by
            rw [show k+1+(C.B+1)*m k = (k+(C.B+1)*m k)+1 by omega, pow_succ]
            ring
  have hfilter : (Finset.range C.p).filter (fun i => i ∈ s) = s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨hs i hi, hi⟩⟩
  have hcard : s.card ≤ C.p := by
    rw [← Finset.card_range C.p, ← hfilter]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have h := hprefix C.p
  have hperiod : C.X C.p = C.X 0 := by simpa only [zero_add] using C.xp 0
  have hm : m C.p = s.card := by simp only [m, hfilter]
  rw [hperiod, hm] at h
  have hX : 0 < C.X 0 + C.K := by have := C.hx 0; omega
  have hpow := le_of_mul_le_mul_right h hX
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  rw [mul_comm u, add_mul, one_mul, mul_comm C.B s.card] at hexp
  omega

end SyracuseRotation.Cycle

/-!
# Full clock divisibility on a matched segment

The common future contributes the sum of its exponents to the
dyadic divisor. Odd terminal states add one more factor of two.
The matched past contributes independently at the prime three.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A clock counts at least one unit per row. -/
theorem clock_size (C : Cycle) (a j : ℕ) : j ≤ C.clock a j := by
  calc
    j = ∑ _i ∈ Finset.range j, (1 : ℕ) := by simp
    _ ≤ C.clock a j := Finset.sum_le_sum fun i _ => C.he (a+i)

/-- Subtracting matched rows gives the full product relation for the differences. -/
private theorem matching_clock_difference (C : Cycle) (a L m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+L)) :
    2^(C.clock a m) * Nat.dist (C.X (a+m)) (C.X (a+m+L)) =
      3^m * Nat.dist (C.X a) (C.X (a+L)) := by
  induction m with
  | zero => simp [clock]
  | succ m ih =>
    have hprev := ih fun i hi => h i (by omega)
    have hend := C.matching_difference (a+m) L (h m (by omega))
    have hclock : C.clock a (m+1) = C.clock a m + C.e (a+m) :=
      Finset.sum_range_succ _ _
    rw [hclock, pow_add, mul_assoc, show a+(m+1) = a+m+1 by omega, hend]
    calc
      _ = 3 * (2^(C.clock a m) * Nat.dist (C.X (a+m)) (C.X (a+m+L))) := by ac_rfl
      _ = _ := by rw [hprev, pow_succ']; ac_rfl

/-- The difference of two orbit states is even. -/
private theorem dist_even (C : Cycle) (a b : ℕ) : 2 ∣ Nat.dist (C.X a) (C.X b) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have ha := C.hodd a
  have hb := C.hodd b
  unfold Nat.dist
  omega

/-- The dyadic power from the full clock and terminal parity divides the starting difference. -/
theorem matching_exact (C : Cycle) (a L m : ℕ)
    (h : ∀ i < m, C.e (a+i) = C.e (a+i+L)) :
    2^(C.clock a m+1) ∣ Nat.dist (C.X a) (C.X (a+L)) := by
  have hd : (2 : ℕ)^(C.clock a m+1) ∣
      2^(C.clock a m) * Nat.dist (C.X (a+m)) (C.X (a+m+L)) := by
    rw [pow_add, pow_one]
    exact mul_dvd_mul (dvd_refl _) (C.dist_even (a+m) (a+m+L))
  rw [C.matching_clock_difference a L m h] at hd
  have hcop := ((by decide : Nat.Coprime 2 3).pow_left (C.clock a m+1)).pow_right m
  exact hcop.dvd_mul_left.mp hd

/-- The past and future divisors multiply to bound a nonzero difference from below. -/
theorem joint_lower (C : Cycle) (a L l j : ℕ) (ha : l ≤ a) (hL : 0 < L) (hl : L < C.p)
    (h : ∀ i, a-l ≤ i → i < a+j → C.e i = C.e (i+L)) :
    2^(j+1)*3^l ≤ Nat.dist (C.X a) (C.X (a+L)) := by
  have hclock := C.matching_exact a L j (fun i hi => h _ (by omega) (by omega))
  have hpow : (2 : ℕ)^(j+1) ∣ 2^(C.clock a j+1) :=
    pow_dvd_pow _ (Nat.add_le_add_right (C.clock_size a j) 1)
  have hpast := C.matching_past_dvd (a-l) L l (fun i hi => h _ (by omega) (by omega))
  rw [Nat.sub_add_cancel ha] at hpast
  have hcop := ((by decide : Nat.Coprime 2 3).pow_left (j+1)).pow_right l
  exact Nat.le_of_dvd (Nat.dist_pos_of_ne (C.hneq a L hL hl))
    (hcop.mul_dvd_of_dvd_of_dvd (hpow.trans hclock) hpast)

end SyracuseRotation.Cycle

/-!
# Capped clock transport

Counts over a full lap are invariant under a shift of the starting cut.
Capping the letters bounds the loss under each block translation.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A periodic summand has the same sum over a lap starting at any cut. -/
private theorem periodic_sum (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The number of changed letters over a lap is independent of the starting cut. -/
theorem shifted_count (C : Cycle) (t a : ℕ) :
    ((Finset.range C.p).filter (fun i => C.e (a+i) ≠ C.e (a+i+t))).card = C.d t := by
  unfold d changes
  simp only [Finset.card_filter]
  refine periodic_sum C.p a (fun i => if C.e i ≠ C.e (i + t) then 1 else 0) ?_
  intro i
  simp only [Nat.add_right_comm i C.p t, C.ep]

/-- The sum on a block after capping each letter by the same bound. -/
private def cappedClock (C : Cycle) (a L M : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, min (C.e (a + i)) M

/-- One block translation loses at most the cap times the lap disagreement count. -/
private theorem capped_step (C : Cycle) (a L M : ℕ) (hl : L ≤ C.p) :
    cappedClock C a L M ≤ cappedClock C (a + L) L M + C.d L * M := by
  let cost (i : ℕ) := if C.e (a + i) ≠ C.e (a + i + L) then M else 0
  have hcost : (∑ i ∈ Finset.range C.p, cost i) = C.d L * M := by
    change (∑ i ∈ Finset.range C.p,
      if C.e (a + i) ≠ C.e (a + i + L) then M else 0) = C.d L * M
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, shifted_count, Nat.cast_id]
  calc
    cappedClock C a L M ≤ ∑ i ∈ Finset.range L,
        (min (C.e (a + L + i)) M + cost i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Nat.add_right_comm a L i]
      by_cases h : C.e (a + i) = C.e (a + i + L)
      · simp [cost, h]
      · simp only [cost, if_pos h]
        exact (min_le_right _ _).trans (Nat.le_add_left _ _)
    _ = cappedClock C (a + L) L M + ∑ i ∈ Finset.range L, cost i := by
      rw [Finset.sum_add_distrib, cappedClock]
    _ ≤ cappedClock C (a + L) L M + C.d L * M := by
      rw [← hcost]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hl) (fun _ _ _ => Nat.zero_le _)) _

/-- Capping permits transport from the terminal block to any of the first blocks. -/
theorem capped_transport (C : Cycle) (L N M : ℕ) (hl : L ≤ C.p)
    (hm : ∀ i < L, C.e (C.p-L+i) ≤ M) (j : ℕ) (hj : j < N) :
    C.clock (C.p-L) L ≤ C.clock (j*L) L + N * C.d L * M := by
  have hperiod (a : ℕ) : cappedClock C (a + C.p) L M = cappedClock C a L M := by
    simp only [cappedClock, Nat.add_right_comm a C.p, C.ep]
  have href : C.clock (C.p - L) L = cappedClock C (C.p - L) L M := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (min_eq_left (hm i (Finset.mem_range.mp hi))).symm
  have hiter (k : ℕ) :
      cappedClock C (C.p - L) L M ≤
        cappedClock C (C.p - L + k * L) L M + k * (C.d L * M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := capped_step C (C.p - L + k * L) L M hl
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.succ_mul]
      omega
  have hcut : C.p - L + (j + 1) * L = j * L + C.p := by
    rw [Nat.succ_mul]
    omega
  have hc : cappedClock C (j * L) L M ≤ C.clock (j * L) L :=
    Finset.sum_le_sum (fun i _ => min_le_left (C.e (j * L + i)) M)
  have hcoef : (j + 1) * (C.d L * M) ≤ N * (C.d L * M) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
  have h := hiter (j + 1)
  rw [hcut, hperiod, ← href] at h
  exact h.trans (by simpa only [Nat.mul_assoc] using Nat.add_le_add hc hcoef)

end SyracuseRotation.Cycle

/-!
# Cyclic translations

Periodic indices descend to residues. Disagreement counts satisfy the
triangle inequality, and consecutive translates are distinct up to the
order of the lag.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Reduction modulo the period preserves any periodically extended value. -/
private theorem periodic_mod (f : ℕ → ℕ) (p : ℕ)
    (hp : ∀ i, f (i + p) = f i) (i : ℕ) : f (i % p) = f i := by
  have h (q : ℕ) : f (i % p + q * p) = f (i % p) := by
    induction q with
    | zero => simp
    | succ q ih => simp only [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  have hq := h (i / p)
  rw [Nat.mul_comm (i / p), Nat.mod_add_div] at hq
  exact hq.symm

/-- Reducing a cut modulo the period preserves its letter. -/
theorem letter_mod (C : Cycle) (i : ℕ) : C.e (i % C.p) = C.e i :=
  periodic_mod C.e C.p C.ep i

/-- Reducing a cut modulo the period preserves its state. -/
theorem state_mod (C : Cycle) (i : ℕ) : C.X (i % C.p) = C.X i :=
  periodic_mod C.X C.p C.xp i

/-- Disagreements across a composite shift are covered by the two shift counts. -/
theorem distance_sum (C : Cycle) (t u : ℕ) : C.d (t+u) ≤ C.d t + C.d u := by
  let B := (Finset.range C.p).filter (fun i => C.e (t + i) ≠ C.e (t + i + u))
  have hB : B.card = C.d u := shifted_count C u t
  have hs : C.changes (t + u) ⊆ C.changes t ∪ B := by
    intro i hi
    obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hi
    by_cases h : C.e i = C.e (i + t)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      rw [Nat.add_comm t i]
      intro he
      apply hn
      rw [← Nat.add_assoc, h, he]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h⟩)
  rw [← hB]
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

/-- A lag and its reduction modulo the period have the same disagreements. -/
private theorem distance_mod (C : Cycle) (t : ℕ) : C.d (t % C.p) = C.d t := by
  have h (i : ℕ) : C.e (i + t % C.p) = C.e (i + t) := by
    rw [← C.letter_mod (i + t % C.p), ← C.letter_mod (i + t)]
    rw [Nat.add_mod i (t % C.p), Nat.mod_mod, ← Nat.add_mod]
  simp only [d, changes, h]

/-- Repeated translation costs at most the number of steps times the lag count. -/
theorem distance_mul (C : Cycle) (t k : ℕ) : C.d ((k*t)%C.p) ≤ k*C.d t := by
  rw [distance_mod]
  induction k with
  | zero => simp [d, changes]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (distance_sum C (k*t) t).trans (Nat.add_le_add_right ih _)

/-- Reversing a cyclic translation preserves the number of disagreements. -/
theorem distance_reverse (C : Cycle) (t : ℕ) (ht : t ≤ C.p) : C.d (C.p-t) = C.d t := by
  rw [← shifted_count C (C.p - t) t]
  have h (i : ℕ) : t + i + (C.p - t) = i + C.p := by omega
  congr 1
  ext i
  simp only [changes, Finset.mem_filter, h, C.ep, Nat.add_comm t i, ne_comm]

/-- Any step count returning to the starting residue is divisible by the order. -/
private theorem order_dvd (C : Cycle) (t k : ℕ) (hk : C.p ∣ k * t) : C.order t ∣ k := by
  let g := Nat.gcd t C.p
  have hg : 0 < g := Nat.gcd_pos_of_pos_right t C.hp
  have ht : t / g * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_left t C.p)
  have hp : C.p / g * g = C.p := Nat.div_mul_cancel (Nat.gcd_dvd_right t C.p)
  have hcop : Nat.Coprime (C.p / g) (t / g) :=
    (Nat.coprime_div_gcd_div_gcd hg).symm
  obtain ⟨c, hc⟩ := hk
  have hh : C.p / g * c = t / g * k := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      _ = (C.p / g * g) * c := by ac_rfl
      _ = (t / g * g) * k := by rw [hp, ht, ← hc, Nat.mul_comm]
      _ = _ := by ac_rfl
  exact hcop.dvd_of_dvd_mul_left ⟨c, hh.symm⟩

/-- A positive number of steps below the order gives a nonzero residue. -/
theorem short_multiple (C : Cycle) (t k : ℕ) (hk : 0 < k) (hko : k < C.order t) :
    0 < (k*t)%C.p := by
  by_contra! h
  have hz : (k*t)%C.p = 0 := Nat.eq_zero_of_le_zero h
  exact (not_le_of_gt hko) (Nat.le_of_dvd hk (order_dvd C t k (Nat.dvd_of_mod_eq_zero hz)))

/-- Translates from the same cut at step counts below the order are distinct. -/
theorem translation_inj (C : Cycle) (t z i j : ℕ) (hi : i < C.order t) (hj : j < C.order t)
    (he : (z+i*t)%C.p = (z+j*t)%C.p) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi he.symm (by omega)).symm
  by_contra hn
  have hshift : j*t = i*t+(j-i)*t := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hij]
  have hmod : Nat.ModEq C.p (0+(z+i*t)) ((j-i)*t+(z+i*t)) := by
    rw [Nat.zero_add, show (j-i)*t+(z+i*t) = z+j*t by rw [hshift]; omega]
    exact he
  have hz := (Nat.ModEq.add_right_cancel' (z+i*t) hmod).symm
  change ((j-i)*t)%C.p = 0%C.p at hz
  rw [Nat.zero_mod] at hz
  exact (short_multiple C t (j-i) (by omega) (by omega)).ne' hz

end SyracuseRotation.Cycle

/-!
# Applying the mixed product estimate at a marked row

A common past and future supply divisors of two signed output
differences. Both orientations use one height bound for the lap.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- A divisor of the natural distance divides the signed difference. -/
private theorem signed_dvd (d x y : ℕ) (h : d ∣ Nat.dist x y) :
    (d : ℤ) ∣ (x : ℤ)-y := by
  rcases le_total y x with hy | hx
  · rw [Nat.dist_eq_sub_of_le_right hy] at h
    have hh : (d : ℤ) ∣ ((x-y : ℕ) : ℤ) := by exact_mod_cast h
    rwa [Int.ofNat_sub hy] at hh
  · rw [Nat.dist_eq_sub_of_le hx] at h
    have hh : (d : ℤ) ∣ ((y-x : ℕ) : ℤ) := by exact_mod_cast h
    rw [Int.ofNat_sub hx, show (y : ℤ)-x = -((x : ℤ)-y) by ring, dvd_neg] at hh
    exact hh

/-- An output normalized at a positive exponent lies in the common height box. -/
private theorem output_box (C : Cycle) (i f U : ℕ) (hf : 0 < f)
    (h : 2^f*U = 3*C.X i+C.K) : U ≤ 2^(C.B+C.p) := by
  have he : (2 : ℕ)^1 ≤ 2^f := Nat.pow_le_pow_right (by decide) hf
  rw [pow_one] at he
  have hu := Nat.mul_le_mul_right U he
  rw [h] at hu
  let j := i%C.p
  have hij : j < C.p := Nat.mod_lt _ C.hp
  have hj := C.state_growth 0 j
  rw [Nat.zero_add, show C.X j = C.X i from C.state_mod i] at hj
  calc
    U ≤ 2*(C.X i+C.K) := by omega
    _ ≤ 2*(2^j*(C.X 0+C.K)) := Nat.mul_le_mul_left _ hj
    _ ≤ 2*(2^j*2^C.B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ C.hlow)
    _ = 2^(C.B+(j+1)) := by rw [pow_add, pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Orienting the two rows at their smaller exponent gives the required ternary divisor. -/
private theorem scaled_outputs (C : Cycle) (i j m : ℕ)
    (he : C.e j ≤ C.e i) (hn : C.X i ≠ C.X j)
    (h : (3 : ℕ)^m ∣ Nat.dist (C.X i) (C.X j)) :
    let k := C.e i-C.e j
    let X := C.X (i+1)
    let Y := C.X (j+1)
    2^k*X ≠ Y ∧ 2^k*X ≤ 2^(C.B+C.p) ∧ Y ≤ 2^(C.B+C.p) ∧
      (3 : ℤ)^(m+1) ∣ (2 : ℤ)^k*X-Y := by
  let U := 2^(C.e i-C.e j)*C.X (i+1)
  let Y := C.X (j+1)
  have hU : 2^C.e j*U = 3*C.X i+C.K := by
    dsimp only [U]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le he, C.row]
  have hY : 2^C.e j*Y = 3*C.X j+C.K := C.row j
  have hne : U ≠ Y := by
    intro hh
    apply hn
    rw [hh, hY] at hU
    omega
  refine ⟨hne, C.output_box i (C.e j) U (C.he j) hU,
    C.output_box j (C.e j) Y (C.he j) hY, ?_⟩
  have hrow : 2^C.e j * Nat.dist U Y = 3*Nat.dist (C.X i) (C.X j) := by
    rw [← Nat.dist_mul_left, hU, hY, Nat.dist_add_add_right, Nat.dist_mul_left]
  have hmul : (3 : ℕ)^(m+1) ∣ 2^C.e j * Nat.dist U Y := by
    rw [hrow, pow_succ']
    exact mul_dvd_mul (dvd_refl 3) h
  have hcop := ((by decide : Nat.Coprime 3 2).pow_left (m+1)).pow_right (C.e j)
  have hdist : (3 : ℕ)^(m+1) ∣ Nat.dist U Y := hcop.dvd_mul_left.mp hmul
  simpa only [U, Y, Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat] using
    signed_dvd _ U Y hdist

/-- The mixed product bound for the two paths immediately after a cyclic comparison row. -/
theorem cyclic_pair (ht : SyracuseAmp.pair_estimate) (r : ℕ) (hr : 0 < r) :
    ∃ H₀ : ℕ, ∀ (C : Cycle) (a g m n E : ℕ),
      H₀ ≤ 2^(C.B+C.p) → m ≤ a → 0 < g → g < C.p → E ≤ C.clock (a+1) n →
      (∀ i < m, C.e (a-m+i) = C.e (a-m+i+g)) →
      (∀ i < n, C.e (a+1+i) = C.e (a+1+i+g)) →
      (2^(E+1)*3^(m+1))^r ≤ (C.X (a+1)*C.X (a+1+g))^r*2^(C.B+C.p) := by
  obtain ⟨H₀, hbound⟩ := ht r hr
  refine ⟨H₀, ?_⟩
  intro C a g m n E hH hm hg hgp hE hprev hnext
  have hpre := C.matching_past_dvd (a-m) g m hprev
  rw [Nat.sub_add_cancel hm] at hpre
  have hd := C.matching_exact (a+1) g n hnext
  have hfuture : (2 : ℕ)^(E+1) ∣ Nat.dist (C.X (a+1)) (C.X (a+1+g)) :=
    (pow_dvd_pow _ (Nat.add_le_add_right hE 1)).trans hd
  have hini := C.hneq a g hg hgp
  have hout := C.hneq (a+1) g hg hgp
  have hind : a+g+1 = a+1+g := by omega
  rcases le_total (C.e (a+g)) (C.e a) with he | he
  · have hp := C.scaled_outputs a (a+g) m he hini hpre
    dsimp only at hp
    rw [hind] at hp
    have hs : (2 : ℤ)^(E+1) ∣ (C.X (a+1) : ℤ)-C.X (a+1+g) := by
      simpa only [Int.natCast_pow, Nat.cast_ofNat] using signed_dvd _ _ _ hfuture
    exact hbound _ _ _ _ _ _ hH (C.hx _) (C.hx _) hout hp.1 hp.2.1 hp.2.2.1 hs hp.2.2.2
  · rw [Nat.dist_comm] at hpre hfuture
    have hp := C.scaled_outputs (a+g) a m he hini.symm hpre
    dsimp only at hp
    rw [hind] at hp
    have hs : (2 : ℤ)^(E+1) ∣ (C.X (a+1+g) : ℤ)-C.X (a+1) := by
      simpa only [Int.natCast_pow, Nat.cast_ofNat] using signed_dvd _ _ _ hfuture
    rw [mul_comm (C.X (a+1))]
    exact hbound _ _ _ _ _ _ hH (C.hx _) (C.hx _) hout.symm hp.1 hp.2.1 hp.2.2.1 hs hp.2.2.2

end SyracuseRotation.Cycle

/-!
# Cyclic differences of words

The number of disagreements and the sum of positive letter differences are
independent of the starting cut and symmetric under reversal of the lag.
The positive differences control the gain of every shifted prefix within a lap.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The letter at a periodically extended index, with default zero for the empty word. -/
def letter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- Whether the letters at an index and its translate by the lag differ. -/
def differs (w : List ℕ) (t i : ℕ) : Bool := decide (letter w i ≠ letter w (i+t))

/-- The number of disagreements between the word and its translate by the lag. -/
def distance (w : List ℕ) (t : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i => differs w t i)).card

/-- The sum over one lap of the positive differences from shifting by the lag. -/
def mass (w : List ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, (letter w (i+t) - letter w i)

private theorem letter_period (w : List ℕ) (i : ℕ) :
    letter w (i + w.length) = letter w i := by
  simp only [letter, Nat.add_mod_right]

private theorem sum_period (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The disagreement count over a lap is independent of its starting cut. -/
theorem distance_translate (w : List ℕ) (t a : ℕ) :
    ((Finset.range w.length).filter (fun i => differs w t (a+i))).card = distance w t := by
  unfold distance
  simp only [Finset.card_filter]
  refine sum_period w.length a (fun i => if differs w t i then 1 else 0) ?_
  intro i
  have h : differs w t (i + w.length) = differs w t i := by
    unfold differs
    rw [Nat.add_right_comm i w.length t, letter_period, letter_period]
  exact congrArg (fun b : Bool => if b then 1 else 0) h

/-- The positive difference sum over a lap is independent of its starting cut. -/
theorem mass_translate (w : List ℕ) (t a : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w (a+i+t) - letter w (a+i))) = mass w t := by
  unfold mass
  refine sum_period w.length a (fun i => letter w (i + t) - letter w i) ?_
  intro i
  simp only [Nat.add_right_comm i w.length t, letter_period]

/-- Complementary lags have the same disagreement count. -/
theorem distance_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    distance w (w.length-t) = distance w t := by
  have hdiff (i : ℕ) : differs w (w.length - t) (t + i) = differs w t i := by
    have hend : t + i + (w.length - t) = i + w.length := by omega
    unfold differs
    rw [hend, letter_period, Nat.add_comm t i]
    by_cases h : letter w i = letter w (i + t)
    · rw [h]
    · simp only [decide_eq_true h, decide_eq_true (Ne.symm h)]
  calc
    _ = ((Finset.range w.length).filter (fun i => differs w (w.length - t) (t + i))).card :=
      (distance_translate w (w.length - t) t).symm
    _ = _ := by simp only [hdiff, distance]

private theorem reverse_mass_eq (w : List ℕ) (t : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t))) = mass w t := by
  have hsum : (∑ i ∈ Finset.range w.length, letter w (i + t)) =
      ∑ i ∈ Finset.range w.length, letter w i := by
    simpa only [Nat.add_comm t] using sum_period w.length t (letter w) (letter_period w)
  have hbalance : (∑ i ∈ Finset.range w.length,
      (letter w (i + t) + (letter w i - letter w (i + t)))) =
      ∑ i ∈ Finset.range w.length, (letter w i + (letter w (i + t) - letter w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum] at hbalance
  exact Nat.add_left_cancel hbalance

/-- Complementary lags have the same positive difference sum. -/
theorem mass_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    mass w (w.length-t) = mass w t := by
  calc
    _ = ∑ i ∈ Finset.range w.length, (letter w (t + i + (w.length - t)) - letter w (t + i)) :=
      (mass_translate w (w.length - t) t).symm
    _ = ∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hend : t + i + (w.length - t) = i + w.length := by omega
      rw [hend, letter_period, Nat.add_comm t i]
    _ = _ := reverse_mass_eq w t

/-- Every disagreement contributes at least one to the sum of absolute differences. -/
theorem twice_mass (w : List ℕ) (t : ℕ) : distance w t ≤ 2 * mass w t := by
  calc
    distance w t ≤ ∑ i ∈ Finset.range w.length,
        ((letter w (i + t) - letter w i) + (letter w i - letter w (i + t))) := by
      unfold distance
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : letter w i = letter w (i + t)
      · simp [differs, h]
      · simp only [differs, decide_eq_true_eq, if_pos h]
        omega
    _ = 2 * mass w t := by
      rw [Finset.sum_add_distrib, reverse_mass_eq, ← mass, two_mul]

private theorem list_sum_eq_index_sum (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private theorem sum_rotate_take {w : List ℕ} (hp : 0 < w.length) (a : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : ((w.rotate a).take k).sum = ∑ i ∈ Finset.range k, letter w (a + i) := by
  have hlen : ((w.rotate a).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < ((w.rotate a).take k).length := by rw [hlen]; exact Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ 0 hi', List.getElem_take]
  simp only [letter, List.getElem_rotate, Nat.add_comm i a,
    List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]

/-- Shifting a prefix of length at most one lap increases its sum by at most the positive mass. -/
theorem shifted_prefix (w : List ℕ) (a t k : ℕ) (hk : k ≤ w.length) :
    ((w.rotate (a+t)).take k).sum ≤ ((w.rotate a).take k).sum + mass w t := by
  by_cases hp : 0 < w.length
  · rw [sum_rotate_take hp (a + t) hk, sum_rotate_take hp a hk]
    calc
      _ ≤ ∑ i ∈ Finset.range k,
          (letter w (a + i) + (letter w (a + i + t) - letter w (a + i))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.add_right_comm a t i]
        omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← mass_translate w t a]
        apply Nat.add_le_add_left
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun _ _ _ => Nat.zero_le _)
  · have hk0 : k = 0 := by omega
    subst k
    simp

end SyracuseLag

/-!
# Prime valuations of a paired state difference

At every cut the distance between distinct odd states is a positive even
integer. A matched row divides its distance by a power of two and multiplies
it by three, giving exact changes in the two prime valuations.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The dyadic and ternary valuations of the paired distances bound a common
divisor of the distance and follow exact transport when the row offsets agree. -/
theorem valuation_tracks_add (K : ℕ) (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + K ∧ 2^e * y (i+1) = 3*y i + K) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) := by
  let z (i : ℕ) := Nat.dist (x i) (y i)
  let u (i : ℕ) := (z i).factorization 2
  let v (i : ℕ) := (z i).factorization 3
  have hz (i : ℕ) : 0 < z i := Nat.dist_pos_of_ne (hneq i)
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (Nat.prime_two.dvd_iff_one_le_factorization (hz i).ne').mp
    apply Nat.dvd_of_mod_eq_zero
    change Nat.dist (x i) (y i) % 2 = 0
    obtain ⟨hxo, hyo⟩ := hodd i
    rcases le_total (x i) (y i) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  · intro i
    dsimp only [v, z]
    rw [hx, hy]
  · intro i
    have hc : Nat.Coprime (2 ^ u i) (3 ^ v i) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hd : 2 ^ u i * 3 ^ v i ∣ z i :=
      hc.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (z i) 2) (Nat.ordProj_dvd (z i) 3)
    refine (Nat.le_of_dvd (hz i) hd).trans ?_
    change Nat.dist (x i) (y i) ≤ max (x i) (y i)
    rw [Nat.dist_eq_max_sub_min]
    exact Nat.sub_le _ _
  · intro i hi
    obtain ⟨e, he, hxe, hye⟩ := hrow i hi
    have htransport : 2 ^ e * z (i+1) = 3 * z i := by
      dsimp only [z]
      rw [← Nat.dist_mul_left, hxe, hye, Nat.dist_add_add_right, Nat.dist_mul_left]
    have hfac := congrArg Nat.factorization htransport
    have hpow : (2 : ℕ) ^ e ≠ 0 := by positivity
    rw [Nat.factorization_mul hpow (hz (i+1)).ne',
      Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (hz i).ne',
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization] at hfac
    have hu : e + u (i+1) = u i := by
      simpa only [u, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 2) hfac
    have hv : v (i+1) = 1 + v i := by
      simpa only [v, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), zero_add] using
        congrArg (fun f : ℕ →₀ ℕ => f 3) hfac
    exact ⟨by omega, hv.trans (Nat.add_comm 1 _)⟩

/-- The paired valuation bounds for matched Syracuse rows with unit offset. -/
theorem valuation_tracks (p : ℕ) (x y : ℕ → ℕ) (bad : ℕ → Bool)
    (hx : ∀ i, x (i+p) = x i) (hy : ∀ i, y (i+p) = y i)
    (hodd : ∀ i, x i % 2 ≠ 0 ∧ y i % 2 ≠ 0)
    (hneq : ∀ i, x i ≠ y i)
    (hrow : ∀ i, bad i = false → ∃ e : ℕ, 0 < e ∧
      2^e * x (i+1) = 3*x i + 1 ∧ 2^e * y (i+1) = 3*y i + 1) :
    ∃ u v : ℕ → ℕ, (∀ i, 1 ≤ u i) ∧ (∀ i, v (i+p) = v i) ∧
      (∀ i, 2 ^ u i * 3 ^ v i ≤ max (x i) (y i)) ∧
      (∀ i, bad i = false → u (i+1) + 1 ≤ u i ∧ v (i+1) = v i + 1) :=
  valuation_tracks_add 1 p x y bad hx hy hodd hneq hrow

end SyracuseLag

/-!
# Common columns and spacing of states

Primitivity gives at least one exceptional column. A common stretch of
columns makes the ternary valuation of the difference grow along any
two representatives, including when the stretch crosses the cut.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag

/-- The columns with a representative whose letter differs from the first one. -/
def marks (w : List ℕ) (a g : ℕ) : Finset ℕ :=
  (Finset.range g).filter fun i =>
    ∃ k ∈ Finset.range w.length, i+k*g < w.length ∧
      letter w (a+(i+k*g)) ≠ letter w (a+i)

/-- Taking the residue of the offset from a cut leaves its letter unchanged. -/
private theorem spacing_letter_mod (w : List ℕ) (a x : ℕ) :
    letter w (a + x % w.length) = letter w (a + x) := by
  simp only [letter, Nat.add_mod_mod]

/-- A common column has the same letter at every representative. -/
private theorem common_column_letter (w : List ℕ) (a g x : ℕ) (hg : 0 < g)
    (hp : 0 < w.length) (hd : g ∣ w.length) (h : x % g ∉ marks w a g) :
    letter w (a + x) = letter w (a + x % g) := by
  let y := x % w.length
  let k := y / g
  have hy : y < w.length := Nat.mod_lt _ hp
  have hmod : y % g = x % g := Nat.mod_mod_of_dvd _ hd
  have hdecomp : x % g + k * g = y := by
    rw [← hmod, Nat.mul_comm k g]
    exact Nat.mod_add_div y g
  have hk : k < w.length := (Nat.div_le_self _ _).trans_lt hy
  by_contra hletter
  apply h
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hg),
    k, Finset.mem_range.mpr hk, ?_, ?_⟩
  · rw [hdecomp]
    exact hy
  · rw [hdecomp, spacing_letter_mod]
    exact hletter

/-- A proper positive divisor of a primitive word has an exceptional column. -/
theorem marks_nonempty (w : List ℕ) (a g : ℕ) (hg : 0 < g) (hlt : g < w.length)
    (hd : g ∣ w.length)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) :
    (marks w a g).Nonempty := by
  have hp := hg.trans hlt
  by_contra hempty
  have hclear (j : ℕ) : j % g ∉ marks w a g := fun hj => hempty ⟨_, hj⟩
  have hshift (j : ℕ) : letter w (a + (j + g)) = letter w (a + j) := by
    rw [common_column_letter w a g (j + g) hg hp hd (hclear _),
      common_column_letter w a g j hg hp hd (hclear _), Nat.add_mod_right]
  have hrot : w.rotate (a + g) = w.rotate a := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro j _ _
    have h := hshift j
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, show j + (a + g) = a + (j + g) by omega,
      Nat.add_comm j a] using h
  apply hprim g hg hlt
  apply List.rotate_injective a
  change (w.rotate g).rotate a = w.rotate a
  rw [List.rotate_rotate, Nat.add_comm g a]
  exact hrot

/-- The rows leading to the chosen cut have the same column in every copy. -/
private theorem preceding_column_residue {p g i n : ℕ} (hg : g ≤ p) (hd : g ∣ p)
    (hn : n ≤ g) (k j : ℕ) :
    (i + k * g + (p - n) + j) % g = (i + g - n + j) % g := by
  obtain ⟨q, hq⟩ := Nat.dvd_sub hd (dvd_refl g)
  have hindex : i + k * g + (p - n) + j = (i + g - n + j) + g * (k + q) := by
    rw [Nat.mul_add, Nat.mul_comm g k, ← hq]
    omega
  rw [hindex, Nat.add_mul_mod_self_left]

/-- Two different states after `n` common columns require one state at least `2 * 3^n`. -/
theorem spacing (w : List ℕ) (a g K : ℕ) (X : ℕ → ℕ)
    (hg : 0 < g) (hlt : g < w.length) (hd : g ∣ w.length)
    (hpos : ∀ e ∈ w, 0 < e)
    (hper : ∀ j, X (j+w.length) = X j)
    (hodd : ∀ j, X j % 2 ≠ 0)
    (hrow : ∀ j, 2^(letter w j) * X (j+1) = 3*X j + K)
    (hneq : ∀ j t, 0 < t → t < w.length → X j ≠ X (j+t))
    (i n k l : ℕ) (hi : i < g) (hn : n ≤ g)
    (hk : i+k*g < w.length) (hl : i+l*g < w.length) (hkl : k ≠ l)
    (hclear : ∀ j < n, (i+g-n+j)%g ∉ marks w a g) :
    2 * 3^n ≤ max (X (a+(i+k*g))) (X (a+(i+l*g))) := by
  have hp : 0 < w.length := (Nat.zero_le i).trans_lt (hi.trans hlt)
  let start (m : ℕ) := i + m * g + (w.length - n)
  let x (j : ℕ) := X (a + (start k + j))
  let y (j : ℕ) := X (a + (start l + j))
  let bad (j : ℕ) := decide (letter w (a + (start k + j)) ≠ letter w (a + (start l + j)))
  have hperiod (m j : ℕ) : X (a + (start m + (j + w.length))) = X (a + (start m + j)) := by
    rw [show a + (start m + (j + w.length)) = (a + (start m + j)) + w.length by omega, hper]
  have hxy (j : ℕ) : x j ≠ y j := by
    let base := a + i + (w.length - n) + j
    have hindex (m : ℕ) : a + (start m + j) = base + m * g := by
      dsimp only [start, base]
      omega
    have hordered {d e : ℕ} (hde : d < e) (he : e < w.length) : X (base + d) ≠ X (base + e) := by
      rw [show base + e = (base + d) + (e - d) by omega]
      exact hneq _ _ (by omega) (by omega)
    change X (a + (start k + j)) ≠ X (a + (start l + j))
    rw [hindex k, hindex l]
    rcases lt_or_gt_of_ne hkl with hlt' | hgt'
    · exact hordered (Nat.mul_lt_mul_of_pos_right hlt' hg) (by omega)
    · exact (hordered (Nat.mul_lt_mul_of_pos_right hgt' hg) (by omega)).symm
  have he (j : ℕ) : 0 < letter w j := by
    rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
    exact hpos _ (List.getElem_mem _)
  have hrows (j : ℕ) (hb : bad j = false) : ∃ e : ℕ, 0 < e ∧
      2^e * x (j+1) = 3*x j + K ∧ 2^e * y (j+1) = 3*y j + K := by
    have hsame : letter w (a + (start k + j)) = letter w (a + (start l + j)) := by
      simpa only [bad, decide_eq_false_iff_not, not_not] using hb
    refine ⟨_, he (a + (start k + j)), ?_, ?_⟩
    · simpa only [x, Nat.add_assoc] using hrow (a + (start k + j))
    · rw [hsame]
      simpa only [y, Nat.add_assoc] using hrow (a + (start l + j))
  obtain ⟨u, v, hu, _, hprod, hstep⟩ := valuation_tracks_add K w.length x y bad
    (hperiod k) (hperiod l) (fun j => ⟨hodd _, hodd _⟩) hxy hrows
  have hmatch (j : ℕ) (hj : j < n) : bad j = false := by
    have hboth (m : ℕ) : letter w (a + (start m + j)) = letter w (a + (i+g-n+j)%g) := by
      have hc : (start m + j) % g = (i+g-n+j)%g := preceding_column_residue hlt.le hd hn m j
      rw [← hc]
      exact common_column_letter w a g (start m + j) hg hp hd (by rw [hc]; exact hclear j hj)
    simpa only [bad, decide_eq_false_iff_not, not_not] using (hboth k).trans (hboth l).symm
  have hv (j : ℕ) (hj : j ≤ n) : j ≤ v j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := (hstep j (hmatch j (by omega))).2
      have hprev := ih (by omega)
      omega
  have hfinish (m : ℕ) : X (a + (start m + n)) = X (a + (i + m * g)) := by
    have heq : a + (start m + n) = (a + (i + m * g)) + w.length := by
      dsimp only [start]
      omega
    rw [heq, hper]
  calc
    2 * 3^n ≤ 2^(u n) * 3^(v n) := by
      have htwo : (2 : ℕ)^1 ≤ 2^(u n) := Nat.pow_le_pow_right (by decide) (hu n)
      rw [pow_one] at htwo
      exact Nat.mul_le_mul htwo (Nat.pow_le_pow_right (by decide) (hv n le_rfl))
    _ ≤ max (x n) (y n) := hprod n
    _ = _ := congrArg₂ max (hfinish k) (hfinish l)

end SyracuseColumns

/-!
# Disagreements along translation tracks

The lag visits every representative of a column modulo its gcd with the
period. A nonconstant column has a departure from each of two different
letter values, and distinct columns contribute disjoint sets of departures.
-/

set_option autoImplicit false

namespace SyracuseColumns

open SyracuseLag

/-- A multiple of the gcd is reached in fewer than `p` steps of lag `t` modulo `p`. -/
theorem reach_column {p t g : ℕ} (hp : 0 < p) (hd : Nat.gcd t p = g) (i k : ℕ) :
    ∃ m < p, Nat.ModEq p (i + m*t) (i + k*g) := by
  let u : ℤ := (k : ℤ) * Nat.gcdA t p
  let m : ℕ := (u % (p : ℤ)).toNat
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hm : (m : ℤ) = u % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hlt : (m : ℤ) < p := hm ▸ Int.emod_lt_of_pos u hp'
  have hbez : (g : ℤ) = (t : ℤ) * Nat.gcdA t p + (p : ℤ) * Nat.gcdB t p := by
    rw [← hd]
    exact Nat.gcd_eq_gcd_ab t p
  have hu : u % (p : ℤ) + (p : ℤ) * (u / (p : ℤ)) = u := by
    simpa only [mul_comm] using Int.emod_add_ediv_mul u (p : ℤ)
  have hclock : (k : ℤ)*g = (m : ℤ)*t + (p : ℤ)*(u / (p : ℤ)*t + (k : ℤ)*Nat.gcdB t p) := by
    calc
      _ = u*t + (p : ℤ)*((k : ℤ)*Nat.gcdB t p) := by rw [hbez]; dsimp only [u]; ring
      _ = _ := by
        rw [hm]
        conv_lhs => rw [← hu]
        ring
  refine ⟨m, by exact_mod_cast hlt, Nat.modEq_iff_dvd.mpr
    ⟨u / (p : ℤ)*t + (k : ℤ)*Nat.gcdB t p, ?_⟩⟩
  push_cast
  rw [hclock]
  ring

/-- A path whose endpoint differs from its start has an edge leaving the starting value. -/
private theorem first_letter_exit (f : ℕ → ℕ) (n : ℕ) (h : f 0 ≠ f n) :
    ∃ j < n, f j = f 0 ∧ f j ≠ f (j+1) := by
  induction n with
  | zero => exact (h rfl).elim
  | succ n ih =>
    by_cases hstart : f 0 = f n
    · exact ⟨n, Nat.lt_succ_self n, hstart.symm, fun he => h (hstart.trans he)⟩
    · obtain ⟨j, hj, hvalue, hchange⟩ := ih hstart
      exact ⟨j, hj.trans (Nat.lt_succ_self n), hvalue, hchange⟩

/-- Congruent offsets from a cut have the same letter in the periodic word. -/
private theorem changes_letter_congr (w : List ℕ) (a : ℕ) {x y : ℕ}
    (h : Nat.ModEq w.length x y) : letter w (a+x) = letter w (a+y) := by
  exact congrArg (fun r => w.getD r 0) (h.add_left a)

/-- Each exceptional column contributes at least two disagreements at lag `t`. -/
theorem twice_marks (w : List ℕ) (a g t : ℕ) (hg : 0 < g) (ht : t < w.length)
    (hd : Nat.gcd t w.length = g) :
    2 * (marks w a g).card ≤ distance w t := by
  have hdivp : g ∣ w.length := hd ▸ Nat.gcd_dvd_right t w.length
  have hdivt : g ∣ t := hd ▸ Nat.gcd_dvd_left t w.length
  have hp := hg.trans_le (Nat.le_of_dvd ((Nat.zero_le t).trans_lt ht) hdivp)
  let D := (Finset.range w.length).filter (fun u => differs w t (a+u))
  let F (i : ℕ) := D.filter (fun u => u % g = i)
  have hcards : ∀ i ∈ marks w a g, 2 ≤ (F i).card := by
    intro i hmark
    obtain ⟨hi, k, _, _, hmark'⟩ := Finset.mem_filter.mp hmark
    have hil : i < g := Finset.mem_range.mp hi
    obtain ⟨m, hm, hreach⟩ := reach_column hp hd i k
    let f (j : ℕ) := letter w (a + (i+j*t))
    let r (j : ℕ) := (i+j*t) % w.length
    have hadd (j : ℕ) : Nat.ModEq w.length (i+j*t) (r j) := by
      change (i+j*t) % w.length = (r j) % w.length
      simp only [r, Nat.mod_mod]
    have hvalue (j : ℕ) : f j = letter w (a+r j) := changes_letter_congr w a (hadd j)
    have hstarts : f 0 = letter w (a+i) := by simp only [f, Nat.zero_mul, Nat.add_zero]
    have hends : f 0 ≠ f m := by
      rw [hstarts, show f m = letter w (a+(i+k*g)) from changes_letter_congr w a hreach]
      exact hmark'.symm
    have hloop : f w.length = f 0 := by
      rw [hstarts]
      have hz : Nat.ModEq w.length (w.length*t) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      exact changes_letter_congr w a (by simpa only [Nat.add_zero] using hz.add_left i)
    have hback : f (m+0) ≠ f (m+(w.length-m)) := by
      rw [Nat.add_zero, Nat.add_sub_of_le hm.le, hloop]
      exact hends.symm
    obtain ⟨j, _, hj, hjchange⟩ := first_letter_exit f m hends
    obtain ⟨l, _, hl, hlchange⟩ := first_letter_exit (fun j => f (m+j)) (w.length-m) hback
    have hl' : f (m+l) = f m := by simpa only [Nat.add_zero] using hl
    have hlchange' : f (m+l) ≠ f (m+l+1) := by simpa only [Nat.add_assoc] using hlchange
    have hmem (z : ℕ) (hz : f z ≠ f (z+1)) : r z ∈ F i := by
      have hcolumn : r z % g = i := by
        have hmul : g ∣ z*t := dvd_mul_of_dvd_right hdivt z
        dsimp only [r]
        rw [Nat.mod_mod_of_dvd _ hdivp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hmul,
          Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hil]
      have hnext : f (z+1) = letter w (a+r z+t) := by
        simpa only [f, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
          changes_letter_congr w a ((hadd z).add_right t)
      have hchange : letter w (a+r z) ≠ letter w (a+r z+t) := by
        rw [← hvalue z, ← hnext]
        exact hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), decide_eq_true hchange⟩,
          hcolumn⟩
    have hdistinct : r j ≠ r (m+l) := by
      intro hr
      apply hends
      rw [← hj, ← hl', hvalue j, hvalue (m+l), hr]
    have hsubset : ({r j, r (m+l)} : Finset ℕ) ⊆ F i := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hmem j hjchange
      · exact hmem (m+l) hlchange'
    simpa [hdistinct] using Finset.card_le_card hsubset
  have hdisjoint : (↑(marks w a g) : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
  have hsubset : (marks w a g).biUnion F ⊆ D := by
    intro u hu
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp hui).1
  calc
    2 * (marks w a g).card = ∑ _i ∈ marks w a g, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ marks w a g, (F i).card := Finset.sum_le_sum hcards
    _ = ((marks w a g).biUnion F).card := (Finset.card_biUnion hdisjoint).symm
    _ ≤ D.card := Finset.card_le_card hsubset
    _ = distance w t := distance_translate w t a

end SyracuseColumns

/-!
# Counting departures in exceptional columns

Each letter occurring in a nonconstant column has a changed source in
that column. Counting these sources gives an extra departure whenever a
column contains three distinct letters.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- The residues of changed sources modulo the column width. -/
def exceptions (C : Cycle) (t g : ℕ) : Finset ℕ :=
  (C.changes t).image (fun z => z % g)

/-- Changed sources in a specified column. -/
private def departures (C : Cycle) (t g i : ℕ) : Finset ℕ :=
  (C.changes t).filter (fun z => z % g = i)

/-- Congruent cuts modulo the period have equal letters. -/
private theorem periodic_letter_eq (C : Cycle) {x y : ℕ} (h : Nat.ModEq C.p x y) :
    C.e x = C.e y := by
  rw [← C.letter_mod x, ← C.letter_mod y, show x%C.p = y%C.p from h]

/-- From any cut, positive-lag steps reach the letter at any cut in the same column. -/
private theorem column_reaches (C : Cycle) (t g x y : ℕ)
    (hd : Nat.gcd t C.p = g) (hxy : Nat.ModEq g x y) :
    ∃ k : ℕ, C.e (x+k*t) = C.e y := by
  have hgp : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
  let u := y+x*C.p
  have hxu : x ≤ u := by
    have hh := Nat.mul_le_mul_left x (show 1 ≤ C.p from C.hp)
    rw [mul_one] at hh
    exact hh.trans (Nat.le_add_left _ _)
  have hup : Nat.ModEq C.p u y := by
    have hh : Nat.ModEq C.p (x*C.p) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    simpa only [u, Nat.add_zero] using hh.add_left y
  have hxu' : Nat.ModEq g x u := hxy.trans (hup.of_dvd hgp).symm
  obtain ⟨l, hl⟩ := (Nat.modEq_iff_dvd' hxu).mp hxu'
  have hu : x+l*g = u := by
    rw [Nat.mul_comm l g, ← hl, Nat.add_sub_of_le hxu]
  obtain ⟨k, _, hk⟩ := SyracuseColumns.reach_column C.hp hd x l
  exact ⟨k, C.periodic_letter_eq ((hu ▸ hk).trans hup)⟩

/-- A walk ending at a different letter has a departure from its initial letter. -/
private theorem walk_departure (f : ℕ → ℕ) (m : ℕ) (h : f 0 ≠ f m) :
    ∃ i < m, f i = f 0 ∧ f i ≠ f (i+1) := by
  induction m with
  | zero => exact (h rfl).elim
  | succ m ih =>
    by_cases he : f 0 = f m
    · exact ⟨m, Nat.lt_succ_self m, he.symm, fun hh => h (he.trans hh)⟩
    · obtain ⟨i, hi, hv, hd⟩ := ih he
      exact ⟨i, by omega, hv, hd⟩

/-- Adding the lag stays in the same column. -/
private theorem lag_column (C : Cycle) (t g x : ℕ) (hd : Nat.gcd t C.p = g) :
    (x+t)%g = x%g := by
  have hgt : g ∣ t := hd ▸ Nat.gcd_dvd_left t C.p
  have he := (Nat.modEq_zero_iff_dvd.mpr hgt).add_left x
  simpa only [Nat.ModEq, Nat.add_zero] using he

/-- A letter in a nonconstant column has a departure representative in one lap. -/
private theorem letter_departure (C : Cycle) (t g x y : ℕ)
    (hd : Nat.gcd t C.p = g) (hxy : x%g = y%g) (hne : C.e x ≠ C.e y) :
    ∃ w ∈ C.departures t g (x%g), C.e w = C.e x := by
  obtain ⟨m, hm⟩ := C.column_reaches t g x y hd hxy
  let f (i : ℕ) := C.e (x+i*t)
  have hstart : f 0 = C.e x := by simp [f]
  have hend : f 0 ≠ f m := by
    change f 0 ≠ C.e (x+m*t)
    rwa [hstart, hm]
  obtain ⟨j, _, hj, hchange⟩ := walk_departure f m hend
  let w := (x+j*t)%C.p
  have hw : Nat.ModEq C.p (x+j*t) w := by simp [Nat.ModEq, w]
  have hval : f j = C.e w := C.periodic_letter_eq hw
  have hnext : f (j+1) = C.e (w+t) := by
    simpa only [f, Nat.succ_mul, ← Nat.add_assoc] using C.periodic_letter_eq (hw.add_right t)
  have hbranch : C.e w ≠ C.e (w+t) := by
    rwa [hval, hnext] at hchange
  have hcol : w%g = x%g := by
    have hgp : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
    have hgt : g ∣ t := hd ▸ Nat.gcd_dvd_left t C.p
    have ht := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hgt j)).add_left x
    exact (hw.of_dvd hgp).symm.trans (by simpa only [Nat.add_zero] using ht)
  refine ⟨w, Finset.mem_filter.mpr ⟨?_, hcol⟩, hval.symm.trans (hj.trans hstart)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ C.hp), hbranch⟩

/-- An exceptional column has at least two changed sources. -/
private theorem two_departures (C : Cycle) (t g i : ℕ) (hd : Nat.gcd t C.p = g)
    (hi : i ∈ C.exceptions t g) : 2 ≤ (C.departures t g i).card := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  have hne : C.e x ≠ C.e (x+t) := (Finset.mem_filter.mp hx).2
  have hcol := C.lag_column t g x hd
  obtain ⟨y, hy, hval⟩ := C.letter_departure t g (x+t) x hd hcol hne.symm
  rw [hcol] at hy
  have hxy : x ≠ y := by
    intro he
    exact hne ((congrArg C.e he).trans hval)
  have hsub : ({x, y} : Finset ℕ) ⊆ C.departures t g (x%g) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
    · exact hy
  simpa [hxy] using Finset.card_le_card hsub

/-- A column with three letter values has at least three changed sources. -/
private theorem three_departures (C : Cycle) (t g x y z : ℕ) (hd : Nat.gcd t C.p = g)
    (hxy : x%g = y%g) (hxz : x%g = z%g)
    (hexy : C.e x ≠ C.e y) (hexz : C.e x ≠ C.e z) (heyz : C.e y ≠ C.e z) :
    (x%g ∈ C.exceptions t g) ∧ 3 ≤ (C.departures t g (x%g)).card := by
  obtain ⟨u, hu, heu⟩ := C.letter_departure t g x y hd hxy hexy
  obtain ⟨v, hv, hev⟩ := C.letter_departure t g y x hd hxy.symm hexy.symm
  obtain ⟨w, hw, hew⟩ := C.letter_departure t g z x hd hxz.symm hexz.symm
  rw [← hxy] at hv
  rw [← hxz] at hw
  have huv : u ≠ v := by
    intro h
    apply hexy
    rw [← heu, ← hev, h]
  have huw : u ≠ w := by
    intro h
    apply hexz
    rw [← heu, ← hew, h]
  have hvw : v ≠ w := by
    intro h
    apply heyz
    rw [← hev, ← hew, h]
  have hsub : ({u, v, w} : Finset ℕ) ⊆ C.departures t g (x%g) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  refine ⟨Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩, ?_⟩
  have hc : ({u, v, w} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw])]
    simp [hvw]
  simpa only [hc] using Finset.card_le_card hsub

/-- The exceptional columns partition the changed sources into their departure sets. -/
private theorem sum_departures (C : Cycle) (t g : ℕ) :
    (∑ i ∈ C.exceptions t g, (C.departures t g i).card) = C.d t := by
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro u hu
  change u%g ∈ C.exceptions t g
  exact Finset.mem_image.mpr ⟨u, hu, rfl⟩

/-- Constant columns and lower bounds on departures from exceptional columns. -/
theorem columns_spec (C : Cycle) (t g : ℕ) (hg : 0 < g) (hd : Nat.gcd t C.p = g) :
    (∀ i ∈ C.exceptions t g, i < g) ∧ 2*(C.exceptions t g).card ≤ C.d t ∧
      (∀ x y, x%g = y%g → x%g ∉ C.exceptions t g → C.e x = C.e y) ∧
      (∀ x y z, x%g = y%g → x%g = z%g → C.e x ≠ C.e y → C.e x ≠ C.e z →
        C.e y ≠ C.e z → 2*(C.exceptions t g).card+1 ≤ C.d t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact Nat.mod_lt _ hg
  · calc
      2*(C.exceptions t g).card = ∑ _i ∈ C.exceptions t g, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ C.exceptions t g, (C.departures t g i).card :=
        Finset.sum_le_sum (fun i hi => C.two_departures t g i hd hi)
      _ = C.d t := C.sum_departures t g
  · intro x y hxy hnot
    by_contra! hne
    obtain ⟨w, hw, _⟩ := C.letter_departure t g x y hd hxy hne
    exact hnot (Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
  · intro x y z hxy hxz hexy hexz heyz
    obtain ⟨hmark, hthree⟩ := C.three_departures t g x y z hd hxy hxz hexy hexz heyz
    calc
      2*(C.exceptions t g).card+1 =
          ∑ i ∈ C.exceptions t g, ((2 : ℕ) + if i = x%g then 1 else 0) := by
        simp [Finset.sum_add_distrib, hmark, Nat.mul_comm]
      _ ≤ ∑ i ∈ C.exceptions t g, (C.departures t g i).card := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases he : i = x%g
        · simpa [he] using hthree
        · simpa [he] using C.two_departures t g i hd hi
      _ = C.d t := C.sum_departures t g

end SyracuseRotation.Cycle

/-!
# Padding and matching three marked columns

A large enough column interval admits three marked residues covering
all exceptional columns. Other residues match their translates.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Three increasing marked residues cover the exceptional columns. -/
theorem padded_positions (C : Cycle) (t g : ℕ) (hg : 3 ≤ g)
    (hd : Nat.gcd t C.p = g) (hc : (C.exceptions t g).card ≤ 3) :
    ∃ j b s : ℕ, j < b ∧ b < s ∧ s < g ∧ C.exceptions t g ⊆ {j,b,s} := by
  have hsub : C.exceptions t g ⊆ Finset.range g := by
    intro i hi
    exact Finset.mem_range.mpr ((C.columns_spec t g (by omega) hd).1 i hi)
  obtain ⟨S, hS, hrange, hcard⟩ :=
    Finset.exists_subsuperset_card_eq hsub hc (by simpa only [Finset.card_range] using hg)
  let e := S.orderEmbOfFin hcard
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_, ?_⟩
  · exact Finset.mem_range.mp (hrange (S.orderEmbOfFin_mem hcard (2 : Fin 3)))
  · intro i hi
    have hmem : i ∈ Set.range e := by
      dsimp only [e]
      rw [Finset.range_orderEmbOfFin]
      exact hS hi
    obtain ⟨a, rfl⟩ := hmem
    fin_cases a <;> simp

/-- The residue above a multiple of the column width equals the offset. -/
private theorem padded_residue {g u i : ℕ} (hu : g ∣ u) (hi : u ≤ i) (hr : i-u < g) :
    i%g = i-u := by
  have hh := (Nat.modEq_zero_iff_dvd.mpr hu).add_right (i-u)
  have hm : i%g = (i-u)%g := by
    simpa only [Nat.ModEq, Nat.add_sub_of_le hi, Nat.zero_add] using hh
  exact hm.trans (Nat.mod_eq_of_lt hr)

/-- A row whose offset avoids all padded marks matches its column translate. -/
theorem padded_match (C : Cycle) (t g j b s u i : ℕ) (hg : 0 < g)
    (hd : Nat.gcd t C.p = g) (hsub : C.exceptions t g ⊆ {j,b,s})
    (hu : g ∣ u) (hi : u ≤ i) (hr : i-u < g)
    (hj : i-u ≠ j) (hb : i-u ≠ b) (hs : i-u ≠ s) : C.e i = C.e (i+g) := by
  apply (C.columns_spec t g hg hd).2.2.1 i (i+g) (by simp)
  intro hh
  have hmem := hsub hh
  rw [padded_residue hu hi hr, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.elim hj (fun hm => hm.elim hb hs)

end SyracuseRotation.Cycle

/-!
# Exponent comparisons

A ternary factor can be moved to a nonnegative exponent and bounded by
dyadic powers. The unrounded forward height estimate gives the starting
clock bound for this comparison.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Clear the denominators and express the triple product bound in dyadic exponents. -/
theorem clear_triple (m X Y U M A L V B W : ℕ) (hm : 0 < m) (ha : A ≤ L)
    (hx : X ≤ 2^V) (hy : 2^L * Y ≤ 2^B * 3^L) (hu : U ≤ 2^W)
    (he : (2^M * 3^A)^m ≤ (X^2 * Y)^m * U) :
    200*m*(M+L) + 317*m*A ≤ 317*m*L + 200*m*(2*V+B) + 200*W := by
  let S := 2*V+B
  have hXY : 2^L*(X^2*Y) ≤ 2^S*3^L := by
    calc
      _ = X^2*(2^L*Y) := by ring
      _ ≤ (2^V)^2*(2^B*3^L) := Nat.mul_le_mul (Nat.pow_le_pow_left hx 2) hy
      _ = _ := by
        rw [← mul_assoc, ← pow_mul, ← pow_add, Nat.mul_comm V 2]
  have hjoined : (2^(M+L)*3^A)^m ≤ (2^S*3^L)^m*2^W := by
    calc
      _ = (2^L)^m*(2^M*3^A)^m := by
        rw [← mul_pow, pow_add]
        congr 1
        ring
      _ ≤ (2^L)^m*((X^2*Y)^m*U) := Nat.mul_le_mul_left _ he
      _ = (2^L*(X^2*Y))^m*U := by simp only [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hXY m) hu
  have hsplit : (3 : ℕ)^L = 3^A*3^(L-A) := by rw [← pow_add, Nat.add_sub_of_le ha]
  have h3m : 0 < (3 : ℕ)^m := (by decide : 0 < (3 : ℕ)^1).trans_le
    (Nat.pow_le_pow_right (by decide) (show 1 ≤ m from hm))
  have h3Am : 0 < (3 : ℕ)^(A*m) := by
    rw [Nat.mul_comm A m, pow_mul]
    exact pow_pos h3m _
  have hcancel : (2 : ℕ)^((M+L)*m) ≤ 2^(S*m+W)*3^((L-A)*m) := by
    apply Nat.le_of_mul_le_mul_left _ h3Am
    calc
      _ = (2^(M+L)*3^A)^m := by simp only [mul_pow, pow_mul]; ac_rfl
      _ ≤ (2^S*3^L)^m*2^W := hjoined
      _ = _ := by
        rw [hsplit, pow_add (2 : ℕ) (S*m) W]
        simp only [mul_pow]
        rw [pow_mul (2 : ℕ) S m, pow_mul (3 : ℕ) A m, pow_mul (3 : ℕ) (L-A) m]
        ac_rfl
  have h3 : (3 : ℕ)^200 ≤ 2^317 := by
    rw [show (317 : ℕ) = 200+117 by decide, pow_add]
    decide
  have hpow : (2 : ℕ)^(((M+L)*m)*200) ≤ 2^((S*m+W)*200+317*((L-A)*m)) := by
    calc
      _ = (2^((M+L)*m))^200 := pow_mul _ _ _
      _ ≤ (2^(S*m+W)*3^((L-A)*m))^200 := Nat.pow_le_pow_left hcancel 200
      _ = (2^(S*m+W))^200*(3^200)^((L-A)*m) := by
        rw [mul_pow, pow_right_comm 3 ((L-A)*m) 200]
      _ ≤ (2^(S*m+W))^200*(2^317)^((L-A)*m) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  have hdiff : (L-A)*m+A*m = L*m := by rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  change 200*m*(M+L)+317*m*A ≤ 317*m*L+200*m*S+200*W
  calc
    _ = ((M+L)*m)*200+317*(A*m) := by ring
    _ ≤ ((S*m+W)*200+317*((L-A)*m))+317*(A*m) := Nat.add_le_add_right hexp _
    _ = ((S*m+W)*200)+317*((L-A)*m+A*m) := by ring
    _ = _ := by rw [hdiff]; ring

end SyracuseSparse

namespace SyracuseRotation.Cycle

/-- The exact forward bound before replacing the ternary factor by a dyadic one. -/
theorem forward_rate (C : Cycle) (i : ℕ) : 2^i * (C.X i+C.K) ≤ 2^C.B * 3^i := by
  induction i with
  | zero => simpa only [pow_zero, one_mul, mul_one] using C.hlow
  | succ i ih =>
    calc
      _ = 2^i*(2*(C.X (i+1)+C.K)) := by rw [pow_succ, mul_assoc]
      _ ≤ 2^i*(3*(C.X i+C.K)) := Nat.mul_le_mul_left _ (C.row_growth_sharp i)
      _ = 3*(2^i*(C.X i+C.K)) := by ring
      _ ≤ 3*(2^C.B*3^i) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

end SyracuseRotation.Cycle

/-!
# Orientation at the preceding exceptional column

The later input and output can be reduced to forward cuts. If the
ternary divisor exceeds the later rescaled output, the other rescaled
output must be larger. The order of the unscaled outputs then fixes
which exponent is larger.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Forward bounds for the later path and its row at the preceding exception. -/
theorem upper_output (C : Cycle) (g l : ℕ) (hl : l+1 ≤ g) (hg : g < C.p) :
    let z := C.p-l-1
    let Y := C.X (z+1+g)
    2^(g-l)*Y ≤ 2^C.B*3^(g-l) ∧ 2^g*Y ≤ 2^C.B*3^g ∧
      2^(g-l)*(3*C.X (z+g)+C.K) ≤ 2*(2^C.B*3^(g-l)) := by
  let z := C.p-l-1
  let a := g-l
  let b := a-1
  have hab : b+1 = a := by omega
  have hag : a+l = g := by omega
  have hout : C.X (z+1+g) = C.X a := by
    rw [show z+1+g = a+C.p by omega, C.xp]
  have hin : C.X (z+g) = C.X b := by
    rw [show z+g = b+C.p by omega, C.xp]
  change 2^a*C.X (z+1+g) ≤ 2^C.B*3^a ∧
    2^g*C.X (z+1+g) ≤ 2^C.B*3^g ∧
    2^a*(3*C.X (z+g)+C.K) ≤ 2*(2^C.B*3^a)
  rw [hout, hin]
  have hy : 2^a*C.X a ≤ 2^C.B*3^a :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (C.forward_rate a)
  refine ⟨hy, ?_, ?_⟩
  · calc
      _ = 2^l*(2^a*C.X a) := by rw [← hag, pow_add]; ac_rfl
      _ ≤ 3^l*(2^C.B*3^a) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) l) hy
      _ = _ := by rw [← hag, pow_add]; ac_rfl
  · calc
      _ ≤ 2^a*(3*(C.X b+C.K)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*3*(2^b*(C.X b+C.K)) := by rw [← hab, pow_succ]; ring
      _ ≤ 2*3*(2^C.B*3^b) := Nat.mul_le_mul_left _ (C.forward_rate b)
      _ = _ := by rw [← hab, pow_succ]; ring

/-- A large ternary divisor orders the rescaled outputs and orients the exponent gap. -/
theorem ordered_mismatch (C : Cycle) (g l A : ℕ) (hl : l+1 ≤ g) (hg : g < C.p)
    (ha : A ≤ C.p-l-1)
    (h : ∀ i, C.p-l-1-A ≤ i → i < C.p-l-1 → C.e i = C.e (i+g))
    (hxy : C.X (C.p-l-1+1) < C.X (C.p-l-1+1+g))
    (hsmall : 2^C.B*3^(g-l) < 2^(g-l)*3^(A+1)) :
    let z := C.p-l-1
    let X := C.X (z+1)
    let Y := C.X (z+1+g)
    let k := C.e z-C.e (z+g)
    C.e (z+g) < C.e z ∧ 3^(A+1) < 2^k*X ∧ 3^(A+1) ∣ 2^k*X-Y ∧
      2^k*X ≤ 2^(C.B+C.p) := by
  let z := C.p-l-1
  let X := C.X (z+1)
  let Y := C.X (z+1+g)
  let e := C.e z
  let f := C.e (z+g)
  let s := min e f
  let x := 2^(e-s)*X
  let y := 2^(f-s)*Y
  let T := (3 : ℕ)^(A+1)
  let F := (2 : ℕ)^(g-l)
  let H := (2 : ℕ)^C.B*3^(g-l)
  have hs : 1 ≤ s := le_min (C.he z) (C.he (z+g))
  have htwo : (2 : ℕ) ≤ 2^s := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs
  have hxrow : 2^s*x = 3*C.X z+C.K := by
    dsimp only [x, e, X]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (min_le_left e f), C.row]
  have hyrow : 2^s*y = 3*C.X (z+g)+C.K := by
    dsimp only [y, f, Y]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (min_le_right e f)]
    simpa only [show z+g+1 = z+1+g by omega] using C.row (z+g)
  have hybound : F*y ≤ H := by
    have hinput : F*(3*C.X (z+g)+C.K) ≤ 2*H := (C.upper_output g l hl hg).2.2
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2 : ℕ))
    calc
      _ = F*(2*y) := by ac_rfl
      _ ≤ F*(2^s*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htwo)
      _ = _ := by rw [hyrow]
      _ ≤ _ := hinput
  have hysmall : y < T := by
    by_contra! hle
    exact (not_le_of_gt hsmall) ((Nat.mul_le_mul_left F hle).trans hybound)
  have hprev : (3 : ℕ)^A ∣ Nat.dist (C.X z) (C.X (z+g)) := by
    have hh := C.matching_past_dvd (z-A) g A (fun i hi => h _ (by omega) (by omega))
    have haz : A ≤ z := ha
    simpa only [Nat.sub_add_cancel haz] using hh
  have hrow : 2^s * Nat.dist x y = 3 * Nat.dist (C.X z) (C.X (z+g)) := by
    rw [← Nat.dist_mul_left, hxrow, hyrow, Nat.dist_add_add_right, Nat.dist_mul_left]
  have hdist : T ∣ Nat.dist x y := by
    have hmul : (3 : ℕ)^(A+1) ∣ 2^s * Nat.dist x y := by
      rw [hrow, pow_succ']
      exact mul_dvd_mul (dvd_refl 3) hprev
    have hcop := ((by decide : Nat.Coprime 3 2).pow_left (A+1)).pow_right s
    exact hcop.dvd_mul_left.mp hmul
  have hne : x ≠ y := by
    intro hsame
    have hsrow := congrArg (fun a : ℕ => 2^s*a) hsame
    change 2^s*x = 2^s*y at hsrow
    rw [hxrow, hyrow] at hsrow
    exact C.hneq z g (by omega) hg (by omega)
  have hT := Nat.le_of_dvd (Nat.dist_pos_of_ne hne) hdist
  have hypos : 0 < y := Nat.mul_pos (by positivity) (C.hx (z+1+g))
  have hxlarge : T < x := by
    unfold Nat.dist at hT
    omega
  have hlt : f < e := by
    by_contra! hle
    have hmin : s = e := min_eq_left hle
    have hXe : x = X := by simp [x, hmin]
    have hyone : 1 ≤ (2 : ℕ)^(f-s) := pow_pos (by decide : 0 < (2 : ℕ)) _
    have hYle : Y ≤ y := by
      simpa only [one_mul] using Nat.mul_le_mul_right Y hyone
    change X < Y at hxy
    omega
  have hmin : s = f := min_eq_right hlt.le
  have hXe : x = 2^(e-f)*X := by
    change 2^(e-s)*X = 2^(e-f)*X
    rw [hmin]
  have hYe : y = Y := by simp [y, hmin]
  have hupper : x ≤ 2^(C.B+C.p) := by
    have hxstep := Nat.mul_le_mul_right x htwo
    rw [hxrow] at hxstep
    have hgrowth := C.state_growth 0 z
    simp only [Nat.zero_add] at hgrowth
    calc
      x ≤ 2*(C.X z+C.K) := by omega
      _ ≤ 2*(2^z*(C.X 0+C.K)) := Nat.mul_le_mul_left _ hgrowth
      _ ≤ 2*(2^z*2^C.B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ C.hlow)
      _ = 2^(C.B+(z+1)) := by rw [pow_add, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.dist_eq_sub_of_le_right (by omega : y ≤ x), hXe, hYe] at hdist
  rw [hXe] at hxlarge hupper
  exact ⟨hlt, hxlarge, hdist, hupper⟩

end SyracuseRotation.Cycle

/-!
# Natural inequalities from the three marked rows

Forward height bounds and one transfer to the reference cut
convert the mixed products to comparisons of natural exponents.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- Replace a remaining upper ternary power by its dyadic majorant. -/
private theorem dyadic_majorant (a b c : ℕ) (h : (2 : ℕ)^a ≤ 2^b*3^c) :
    200*a ≤ 200*b+317*c := by
  have h3 : (3 : ℕ)^200 ≤ 2^317 := by
    rw [show (317 : ℕ) = 200+117 by decide, pow_add]
    decide
  have hpow : (2 : ℕ)^(a*200) ≤ 2^(b*200+317*c) := by
    calc
      _ = ((2 : ℕ)^a)^200 := pow_mul _ _ _
      _ ≤ (2^b*3^c)^200 := Nat.pow_le_pow_left h _
      _ = (2^b)^200*(3^200)^c := by rw [mul_pow, pow_right_comm 3 c 200]
      _ ≤ (2^b)^200*(2^317)^c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  omega

/-- Cancel the common ternary power before making the dyadic comparison. -/
private theorem clear_pair (r X Y a b u v A V W : ℕ)
    (hv : v+b ≤ V) (hcap : 2^u*3^v*(X*Y) ≤ 2^A*3^V)
    (hpair : (2^a*3^b)^r ≤ (X*Y)^r*2^W) :
    200*(r*(u+a))+317*(r*(v+b)) ≤ 200*(r*A+W)+317*(r*V) := by
  have hjoined : (2^(u+a)*3^(v+b))^r ≤ (2^A*3^V)^r*2^W := by
    calc
      _ = (2^u*3^v)^r*(2^a*3^b)^r := by
        rw [← mul_pow, pow_add (2 : ℕ), pow_add (3 : ℕ)]
        congr 1
        ac_rfl
      _ ≤ (2^u*3^v)^r*((X*Y)^r*2^W) := Nat.mul_le_mul_left _ hpair
      _ = (2^u*3^v*(X*Y))^r*2^W := by simp only [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcap _)
  let f := (3 : ℕ)^((v+b)*r)
  have hf : 0 < f := by dsimp only [f]; positivity
  have hsplit : v+b+(V-(v+b)) = V := Nat.add_sub_of_le hv
  have h3 : (3 : ℕ)^V = 3^(v+b)*3^(V-(v+b)) := by rw [← pow_add, hsplit]
  have hcancel : (2 : ℕ)^((u+a)*r) ≤ 2^(A*r+W)*3^((V-(v+b))*r) := by
    apply Nat.le_of_mul_le_mul_left _ hf
    calc
      _ = (2^(u+a)*3^(v+b))^r := by
        dsimp only [f]
        rw [mul_pow, pow_mul, pow_mul]
        ac_rfl
      _ ≤ (2^A*3^V)^r*2^W := hjoined
      _ = _ := by
        dsimp only [f]
        rw [h3, pow_add (2 : ℕ) (A*r) W]
        simp only [mul_pow, pow_mul]
        ac_rfl
  have hexp := dyadic_majorant _ _ _ hcancel
  rw [Nat.mul_comm (u+a) r, Nat.mul_comm A r, Nat.mul_comm (V-(v+b)) r] at hexp
  have hs : r*(v+b)+r*(V-(v+b)) = r*V := by rw [← Nat.mul_add, hsplit]
  omega

/-- The preceding marked row gives a charge after its clock to the reference cut cancels. -/
private theorem preceding_charge (r X Y j l g M E B W : ℕ) (hM : l+M ≤ g)
    (hx : 3^l*X ≤ 2^(B+E)) (hy : 2^g*Y ≤ 2^B*3^g)
    (h : (2^(E+j+1)*3^M)^r ≤ (X*Y)^r*2^W) :
    200*r*(j+l+1)+317*r*M+117*r*l ≤ 117*r*g+400*r*B+200*W := by
  have hcap : 2^g*3^l*(X*Y) ≤ 2^(B+E+B)*3^g := by
    calc
      _ = (3^l*X)*(2^g*Y) := by ac_rfl
      _ ≤ 2^(B+E)*(2^B*3^g) := Nat.mul_le_mul hx hy
      _ = _ := by rw [pow_add (2 : ℕ) (B+E) B, mul_assoc]
  have hh := clear_pair r X Y (E+j+1) M g l (B+E+B) g W hM hcap h
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hh ⊢
  omega

/-- A marked row whose outputs are bounded at forward cuts gives the ordinary charge. -/
private theorem forward_charge (C : Cycle) (r a g n m W : ℕ)
    (hm : m ≤ g)
    (h : (2^n*3^m)^r ≤ (C.X a*C.X (a+g))^r*2^W) :
    200*r*n+317*r*m ≤ 117*r*g+234*r*a+400*r*C.B+200*W := by
  have hx : 2^a*C.X a ≤ 2^C.B*3^a :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (C.forward_rate a)
  have hy : 2^(a+g)*C.X (a+g) ≤ 2^C.B*3^(a+g) :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (C.forward_rate (a+g))
  have hcap : 2^(a+(a+g))*3^0*(C.X a*C.X (a+g)) ≤ 2^(C.B+C.B)*3^(a+(a+g)) := by
    calc
      _ = (2^a*C.X a)*(2^(a+g)*C.X (a+g)) := by
        rw [pow_add (2 : ℕ) a (a+g), pow_zero, mul_one]
        ac_rfl
      _ ≤ (2^C.B*3^a)*(2^C.B*3^(a+g)) := Nat.mul_le_mul hx hy
      _ = _ := by rw [pow_add (2 : ℕ), pow_add (3 : ℕ) a (a+g)]; ac_rfl
  have hv : 0+m ≤ a+(a+g) := by omega
  have hh := clear_pair r _ _ n m (a+(a+g)) 0 (C.B+C.B) (a+(a+g)) W hv hcap h
  simp only [Nat.zero_add, Nat.mul_add, Nat.mul_assoc] at hh ⊢
  omega

/-- The padded layout gives the natural charge at each of its three marked rows. -/
theorem three_estimates (ht : SyracuseAmp.pair_estimate) (r : ℕ) (hr : 0 < r) :
    ∃ H₀ : ℕ, ∀ (C : Cycle) (t g : ℕ), 3 ≤ g → g < C.p →
      Nat.gcd t C.p = g → (C.exceptions t g).card ≤ 3 → H₀ ≤ 2^(C.B+C.p) →
      ∃ N M Q l : ℕ, N+M+Q = g ∧
        200*r*N+317*r*M+117*r*l ≤ 117*r*g+400*r*C.B+200*(C.B+C.p) ∧
        200*r*Q+83*r*N+234*r*l ≤ 117*r*g+400*r*C.B+200*(C.B+C.p) ∧
        200*r*M+83*r*Q+234*r*l ≤ 117*r*g+234*r*N+400*r*C.B+200*(C.B+C.p) := by
  obtain ⟨H₀, hpair⟩ := cyclic_pair ht r hr
  refine ⟨H₀, ?_⟩
  intro C t g hg hgp hd hc hH
  obtain ⟨j,b,s,hjb,hbs,hsg,hsub⟩ := C.padded_positions t g hg hd hc
  let l := g-s-1
  let N := j+l+1
  let M := s-b
  let Q := b-j
  let z := C.p-l-1
  let a := j+1
  let E := C.clock (z+1) l
  have hdvd : g ∣ C.p := hd ▸ Nat.gcd_dvd_right t C.p
  have hbase : g ∣ C.p-g := Nat.dvd_sub hdvd (dvd_refl g)
  have matchAt (u i : ℕ) := C.padded_match t g j b s u i (by omega) hd hsub
  have hnear (i : ℕ) (hi : C.p-l ≤ i) (hj : i < C.p+j) : C.e i = C.e (i+g) := by
    by_cases hp : i < C.p
    · exact matchAt (C.p-g) i hbase (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · exact matchAt C.p i hdvd (by omega) (by omega)
        (by omega) (by omega) (by omega)
  have hclock : E+j ≤ C.clock (z+1) (N-1) := by
    have hh : C.clock (z+1) (N-1) = E + C.clock (z+1+l) j := by
      rw [show N-1 = l+j by omega]
      simp only [Cycle.clock, E, Finset.sum_range_add, Nat.add_assoc]
    rw [hh]
    exact Nat.add_le_add_left (C.clock_size (z+1+l) j) _
  have h₁ := hpair C z g (M-1) (N-1) (E+j) hH (by omega) (by omega) hgp hclock
    (fun i hi => matchAt (C.p-g) (z-(M-1)+i) hbase (by omega) (by omega)
      (by omega) (by omega) (by omega))
    (fun i hi => hnear (z+1+i) (by omega) (by omega))
  rw [show M-1+1 = M by omega] at h₁
  have hz : z+1+l = C.p := by omega
  have hX : 3^l*C.X (z+1) ≤ 2^(C.B+E) := by
    have hb := C.clock_lower (z+1) l
    have hp0 : C.X C.p = C.X 0 := by simpa only [Nat.zero_add] using C.xp 0
    rw [hz, hp0] at hb
    calc
      _ ≤ 2^E*C.X 0 := hb
      _ ≤ 2^E*2^C.B := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans C.hlow)
      _ = _ := by rw [pow_add, mul_comm]
  have hY : 2^g*C.X (z+1+g) ≤ 2^C.B*3^g := (C.upper_output g l (by omega) hgp).2.1
  refine ⟨N,M,Q,l,by omega,?_,?_,?_⟩
  · exact preceding_charge r _ _ j l g M E C.B _ (by omega) hX hY h₁
  · have h₂ := hpair C (C.p+j) g (N-1) (Q-1) (Q-1)
      hH (by omega) (by omega) hgp (C.clock_size (C.p+j+1) (Q-1))
      (fun i hi => hnear (C.p+j-(N-1)+i) (by omega) (by omega))
      (fun i hi => matchAt C.p (C.p+j+1+i) hdvd (by omega) (by omega)
        (by omega) (by omega) (by omega))
    rw [show N-1+1 = N by omega, show Q-1+1 = Q by omega,
      show C.p+j+1 = a+C.p by omega, C.xp, Nat.add_right_comm a C.p g, C.xp] at h₂
    have hh := forward_charge C r a g Q N _ (by omega) h₂
    have hmul : r*a+r*l = r*N := by rw [← Nat.mul_add, show a+l = N by omega]
    simp only [Nat.mul_assoc] at hh ⊢
    omega
  · have h₃ := hpair C b g (Q-1) (M-1) (M-1)
      hH (by omega) (by omega) hgp (C.clock_size (b+1) (M-1))
      (fun i hi => matchAt 0 (b-(Q-1)+i) (dvd_zero g) (by omega) (by omega)
        (by omega) (by omega) (by omega))
      (fun i hi => matchAt 0 (b+1+i) (dvd_zero g) (by omega) (by omega)
        (by omega) (by omega) (by omega))
    rw [show M-1+1 = M by omega, show Q-1+1 = Q by omega] at h₃
    have hh := forward_charge C r (b+1) g M Q _ (by omega) h₃
    have hmul : r*(b+1)+r*l = r*N+r*Q := by
      rw [← Nat.mul_add, ← Nat.mul_add, show b+1+l = N+Q by omega]
    simp only [Nat.mul_assoc] at hh ⊢
    omega

end SyracuseRotation.Cycle

/-!
# The bounded-order restriction with three exceptional columns

The three natural charges give a linear height bound above the
arithmetic threshold. Positivity of the height budget absorbs
the remaining finite range.
-/

set_option autoImplicit false

namespace SyracuseRotation.Cycle

/-- The weighted sum of the charges removes the three separate gap lengths. -/
private theorem combined_charge (r N M Q l g B W : ℕ) (hsum : N+M+Q = g)
    (h₁ : 200*r*N+317*r*M+117*r*l ≤ 117*r*g+400*r*B+200*W)
    (h₂ : 200*r*Q+83*r*N+234*r*l ≤ 117*r*g+400*r*B+200*W)
    (h₃ : 200*r*M+83*r*Q+234*r*l ≤ 117*r*g+234*r*N+400*r*B+200*W) :
    5822*r*g ≤ 407778*r*B+203889*W := by
  have hs : r*N+r*M+r*Q = r*g := by rw [← Nat.mul_add, ← Nat.mul_add, hsum]
  have hh := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 77089 h₁) (Nat.mul_le_mul_left 123889 h₂))
    (Nat.mul_le_mul_left 2911 h₃)
  simp only [Nat.mul_add, Nat.mul_assoc] at hh ⊢
  omega

/-- At bounded order three exceptional columns force a linear height budget. -/
theorem three_columns (ht : SyracuseAmp.pair_estimate) (H : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (C : Cycle) (t g : ℕ), 0 < g → g < C.p →
      Nat.gcd t C.p = g → (C.exceptions t g).card ≤ 3 →
      C.p ≤ H*g → C.p < R*C.B := by
  let r := 100*(H+1)
  obtain ⟨H₀, he⟩ := three_estimates ht r (by dsimp only [r]; omega)
  let G := max 3 H₀
  let R := H*G+200*H+1
  refine ⟨R, by dsimp only [R]; omega, ?_⟩
  intro C t g hg hgp hd hc hp
  have hB : 1 ≤ C.B := by
    by_contra! hzero
    have hl := C.hlow
    rw [show C.B = 0 by omega, pow_zero] at hl
    have hx := C.hx 0
    have hK := C.hK
    omega
  by_cases hG : G ≤ g
  · have hthreshold : H₀ ≤ 2^(C.B+C.p) :=
      (le_max_right 3 H₀).trans (hG.trans (by
        exact (show g ≤ C.B+C.p by omega).trans Nat.lt_two_pow_self.le))
    obtain ⟨N,M,Q,l,hsum,h₁,h₂,h₃⟩ :=
      he C t g ((le_max_left 3 H₀).trans hG) hgp hd hc hthreshold
    have hcost := combined_charge r N M Q l g C.B (C.B+C.p) hsum h₁ h₂ h₃
    have hlin : g < 200*C.B := by
      by_contra! hbad
      have hb' := Nat.mul_le_mul_left (407778*r) hbad
      have hw : 200*(C.B+C.p) ≤ (1+200*H)*g := by
        calc
          _ = 200*C.B+200*C.p := by ring
          _ ≤ g+200*(H*g) := Nat.add_le_add hbad (Nat.mul_le_mul_left _ hp)
          _ = _ := by ring
      have hmul : (1164400*r)*g ≤ (407778*r+203889*(1+200*H))*g := by
        calc
          _ = 200*(5822*r*g) := by ring
          _ ≤ 200*(407778*r*C.B+203889*(C.B+C.p)) := Nat.mul_le_mul_left _ hcost
          _ = (407778*r)*(200*C.B)+203889*(200*(C.B+C.p)) := by ring
          _ ≤ (407778*r)*g+203889*((1+200*H)*g) :=
            Nat.add_le_add hb' (Nat.mul_le_mul_left _ hw)
          _ = _ := by ring
      have hfalse := Nat.le_of_mul_le_mul_right hmul hg
      dsimp only [r] at hfalse
      omega
    have hpos : 0 < H := by
      by_contra! hn
      rw [show H = 0 by omega, zero_mul] at hp
      exact (not_le_of_gt C.hp) hp
    calc
      C.p ≤ H*g := hp
      _ < H*(200*C.B) := Nat.mul_lt_mul_of_pos_left hlin hpos
      _ = (200*H)*C.B := by ring
      _ ≤ R*C.B := Nat.mul_le_mul_right _ (by dsimp only [R]; omega)
  · have hsmall : g ≤ G := by omega
    calc
      C.p ≤ H*g := hp
      _ ≤ H*G := Nat.mul_le_mul_left _ hsmall
      _ < R := by dsimp only [R]; omega
      _ = R*1 := by rw [mul_one]
      _ ≤ R*C.B := Nat.mul_le_mul_left _ hB

/-- At bounded translation order, at most seven changes force linear height. -/
theorem bounded_seven (ht : SyracuseAmp.pair_estimate) (H : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (C : Cycle) (t : ℕ), 0 < t → t < C.p →
      C.d t ≤ 7 → C.order t ≤ H → C.p < R*C.B := by
  obtain ⟨R, hR, hc⟩ := three_columns ht H
  refine ⟨R, hR, ?_⟩
  intro C t ht₀ htp hd ho
  let g := Nat.gcd t C.p
  have hg : 0 < g := Nat.gcd_pos_of_pos_right t C.hp
  have hgt : g ≤ t := Nat.le_of_dvd ht₀ (Nat.gcd_dvd_left t C.p)
  have hcount := (C.columns_spec t g hg rfl).2.1
  have hp : C.p ≤ H*g := by
    have he : C.order t*g = C.p := Nat.div_mul_cancel (Nat.gcd_dvd_right t C.p)
    exact he ▸ Nat.mul_le_mul_right g ho
  exact hc C t g hg (hgt.trans_lt htp) rfl (by omega) hp

end SyracuseRotation.Cycle

/-!
# Linear charge at bounded translation order

All arithmetic thresholds in these bounds come from the same
integer-vector subspace theorem. No effectiveness in the order
bound is asserted.
-/

set_option autoImplicit false

namespace SyracuseAmp

open SyracuseRotation

/-- Mixed divisibility at one row, with its only external premise made explicit. -/
theorem mixed_bound (hs : SyracuseSparse.subspace) : pair_estimate :=
  pair_of_cover (integer_of_subspace hs)

/-- At most three exceptional columns suffice for a linear height bound at bounded order. -/
theorem bounded_columns (hs : SyracuseSparse.subspace) (H : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (C : Cycle) (t : ℕ), 0 < t → t < C.p →
      (C.exceptions t (Nat.gcd t C.p)).card ≤ 3 → C.order t ≤ H → C.p < R*C.B := by
  obtain ⟨R, hR, h⟩ := Cycle.three_columns (mixed_bound hs) H
  refine ⟨R, hR, ?_⟩
  intro C t ht htp hc ho
  have hg := Nat.gcd_pos_of_pos_right t C.hp
  have hgp := (Nat.le_of_dvd ht (Nat.gcd_dvd_left t C.p)).trans_lt htp
  apply h C t _ hg hgp rfl hc
  calc
    C.p = C.order t * Nat.gcd t C.p := (Nat.div_mul_cancel (Nat.gcd_dvd_right t C.p)).symm
    _ ≤ H * Nat.gcd t C.p := Nat.mul_le_mul_right _ ho

/-- For a fixed order bound, seven changed rows force linear charge. -/
theorem bounded_order (hs : SyracuseSparse.subspace) (H : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (C : Cycle) (t : ℕ), 0 < t → t < C.p →
      C.d t ≤ 7 → C.order t ≤ H → C.p < R*C.B :=
  Cycle.bounded_seven (mixed_bound hs) H

end SyracuseAmp

/-!
# Data of successive returns of a rotation

The early convergents may be omitted. The positive error is the unit
of length and the ratio records the size of the preceding error.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- No nonzero multiple of this phase is an integer. -/
def aperiodic (α : ℝ) : Prop :=
  ∀ m l : ℤ, m ≠ 0 → (m : ℝ)*α ≠ l

/-- Consecutive signed convergents, indexed after the initial exceptional terms. -/
structure Returns (α : ℝ) where
  /-- Denominator. -/
  q : ℕ → ℤ
  /-- Numerator. -/
  p : ℕ → ℤ
  /-- Alternating sign. -/
  s : ℕ → ℤ
  /-- Absolute error. -/
  e : ℕ → ℝ
  /-- Ratio of previous to current error. -/
  r : ℕ → ℝ
  /-- Partial quotient. -/
  k : ℕ → ℕ
  /-- Positive denominators. -/
  hq : ∀ n, 0 < q n
  /-- Positive partial quotients. -/
  hk : ∀ n, 1 ≤ k n
  /-- The remaining term in the denominator recursion is positive. -/
  hQ : ∀ n, (k n : ℤ)*q n < q (n+1)
  /-- Allowed signs. -/
  hs : ∀ n, s n = 1 ∨ s n = -1
  /-- Errors alternate in sign. -/
  hflip : ∀ n, s (n+1) = -s n
  /-- Unimodularity. -/
  hdet : ∀ n, q n*p (n+1)-q (n+1)*p n = 1 ∨ q n*p (n+1)-q (n+1)*p n = -1
  /-- A signed integer approximation. -/
  heq : ∀ n, (q n : ℝ)*α-p n = (s n : ℝ)*e n
  /-- Positive errors. -/
  he : ∀ n, 0 < e n
  /-- The previous error exceeds the current one. -/
  hr : ∀ n, 1 < r n
  /-- Euclidean recursion for consecutive errors. -/
  hfold : ∀ n, r n * e n = (k n : ℝ)*e n + e (n+1)
  /-- The previous error at the next scale. -/
  hnext : ∀ n, r (n+1) * e (n+1) = e n
  /-- Smaller multiples cannot return inside the previous error. -/
  hbest : ∀ n (m l : ℤ), 0 < m → m < q n → r n * e n ≤ |(m : ℝ)*α-l|
  /-- The limiting width vanishes. -/
  hzero : Filter.Tendsto e Filter.atTop (nhds 0)
  /-- The denominators diverge. -/
  hinf : Filter.Tendsto q Filter.atTop Filter.atTop

/-- Signed comparison indices. The right endpoint is excluded for either sign. -/
def inBlock {α : ℝ} (T : Returns α) (n : ℕ) (j : ℤ) : Prop :=
  (T.s n = 1 ∧ 0 ≤ j ∧ j < T.q n) ∨
  (T.s n = -1 ∧ -T.q n ≤ j ∧ j < 0)

/-- A phase contributes an interior candidate at this rescaled position. -/
def visible {α : ℝ} (T : Returns α) (n : ℕ) (β x : ℝ) : Prop :=
  0 < x ∧ x < T.r n ∧ ∃ j l : ℤ, inBlock T n j ∧
    x * T.e n = β - (j : ℝ)*α - l

end SyracuseRotation

/-!
# Families of cyclic comparisons with a small initial height

A free ultrafilter fixes the limits of finitely many normalized quantities
at once. All inequalities in the individual laps are ordinary natural
number inequalities.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A single free ultrafilter used throughout the comparison. -/
noncomputable def tail : Ultrafilter ℕ := Ultrafilter.of atTop

/-- The filter of the chosen comparison sequence. -/
noncomputable abbrev along : Filter ℕ := tail

/-- Every ordinary tail condition holds along the comparison. -/
theorem along_le : along ≤ atTop := Ultrafilter.of_le _

/-- A finite disjunction valid along the comparison has a persistent witness. -/
theorem stable_choice {ι : Type} [Finite ι] (P : ℕ → ι → Prop)
    (h : ∀ᶠ n in along, ∃ i, P n i) : ∃ i, ∀ᶠ n in along, P n i := by
  by_contra hneg
  have hn : ∀ i, ∀ᶠ n in along, ¬ P n i :=
    fun i => Ultrafilter.eventually_not.mpr (fun hi => hneg ⟨i, hi⟩)
  obtain ⟨n, ⟨i, hi⟩, hh⟩ := (h.and (Filter.eventually_all.mpr hn)).exists
  exact hh i hi

/-- A bounded real sequence has a limit along the comparison. -/
theorem along_limit (f : ℕ → ℝ) (a b : ℝ) (hf : ∀ᶠ n in along, a ≤ f n ∧ f n ≤ b) :
    ∃ x ∈ Set.Icc a b, Tendsto f along (nhds x) := by
  obtain ⟨x, hx, h⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    (tail.map f) hf
  exact ⟨x, hx, h⟩

/-- Integer differences persist on taking real limits. -/
theorem integer_limit {f : ℕ → ℝ} {x : ℝ} (ht : Tendsto f along (nhds x))
    (hf : ∀ᶠ i in along, ∃ l : ℤ, f i = l) : ∃ l : ℤ, x = l := by
  by_contra h
  have hl : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun h' => h ⟨_, h'.symm⟩)
  have hm := (tendsto_order.mp ht).1 (⌊x⌋ : ℝ) hl
  have hn := (tendsto_order.mp ht).2 _ (Int.lt_floor_add_one x)
  obtain ⟨i, ⟨l, he⟩, hlo, hhi⟩ := (hf.and (hm.and hn)).exists
  rw [he] at hlo hhi
  have h₁ : ⌊x⌋ < l := by exact_mod_cast hlo
  have h₂ : l < ⌊x⌋ + 1 := by exact_mod_cast hhi
  omega

/-- A natural number expressed in units of the period. -/
noncomputable def Cycle.frac (C : Cycle) (i : ℕ) : ℝ := (i : ℝ) / C.p

/-- Additivity in the numerator of a normalized quantity. -/
theorem Cycle.frac_add (C : Cycle) (i j : ℕ) :
    C.frac (i+j) = C.frac i + C.frac j := by
  simp only [frac, Nat.cast_add, add_div]

/-- Multiplication by a natural coefficient before normalization. -/
theorem Cycle.frac_mul (C : Cycle) (i j : ℕ) :
    C.frac (i*j) = (i : ℝ) * C.frac j := by
  simp only [frac, Nat.cast_mul, mul_div_assoc]

/-- A normalized quantity is nonnegative. -/
theorem Cycle.frac_nonneg (C : Cycle) (i : ℕ) : 0 ≤ C.frac i := by
  unfold frac
  positivity

/-- The entire period has normalized size one. -/
theorem Cycle.frac_period (C : Cycle) : C.frac C.p = 1 :=
  div_self (by exact_mod_cast C.hp.ne' : (C.p : ℝ) ≠ 0)

/-- Strict order is preserved by normalization. -/
theorem Cycle.frac_lt (C : Cycle) {i j : ℕ} : C.frac i < C.frac j ↔ i < j := by
  unfold frac
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast C.hp : (0 : ℝ) < C.p)]
  exact Nat.cast_lt

/-- Weak order is preserved by normalization. -/
theorem Cycle.frac_le (C : Cycle) {i j : ℕ} : C.frac i ≤ C.frac j ↔ i ≤ j :=
  le_iff_le_iff_lt_iff_lt.mpr C.frac_lt

/-- Finitely many changed sources and their limiting phases and letters. -/
structure Family (d : ℕ) where
  /-- The laps. -/
  C : ℕ → Cycle
  /-- The proper shifts. -/
  t : ℕ → ℕ
  /-- Positions of the changed sources in one lap. -/
  b : ℕ → Fin d → ℕ
  /-- Limiting shift. -/
  α : ℝ
  /-- Limiting source positions. -/
  β : Fin d → ℝ
  /-- Limiting exponents at these positions. -/
  w : Fin d → ℝ
  /-- At most five labels. -/
  hd : d ≤ 5
  /-- Periods diverge. -/
  hp : Tendsto (fun i => (C i).p) along atTop
  /-- The height budget divided by the period goes to zero. -/
  hB : Tendsto (fun i => (C i).frac (C i).B) along (nhds 0)
  /-- Use the minimum as the initial state. -/
  hmin : ∀ i j, (C i).X 0 ≤ (C i).X j
  /-- Proper translation of each word. -/
  ht : ∀ i, 0 < t i ∧ t i < (C i).p
  /-- A uniform disagreement bound. -/
  hcount : ∀ i, (C i).d (t i) ≤ d
  /-- Labels cover all disagreements on one lap. -/
  hlist : ∀ i z, z < (C i).p → (C i).e z ≠ (C i).e (z+t i) → ∃ j, b i j = z
  /-- The labels are lap indices. -/
  hb : ∀ i j, b i j < (C i).p
  /-- Every fixed positive multiple is eventually a proper shift. -/
  horder : Tendsto (fun i => (C i).order (t i)) along atTop
  /-- The coarse cyclic lag estimate at all proper shifts. -/
  hlag : ∀ i s, 0 < s → s < (C i).p →
    (C i).p ≤ 2^((C i).d s) * ((C i).B + min s ((C i).p-s))
  /-- The positive-mass estimate at the chosen shift. -/
  hlarge : ∀ i M, (∀ z < (C i).p, (C i).e z ≤ M) →
    (C i).p ≤ 32 * ((C i).B + 5*M)
  /-- The shift phase converges. -/
  htend : Tendsto (fun i => (C i).frac (t i)) along (nhds α)
  /-- The changed positions converge. -/
  hpos : ∀ j, Tendsto (fun i => (C i).frac (b i j)) along (nhds (β j))
  /-- The normalized letters at the changed positions converge. -/
  hmass : ∀ j, Tendsto (fun i => (C i).frac ((C i).e (b i j))) along (nhds (w j))

/-- A point of the rotation orbit of the origin. -/
def anchored (α β : ℝ) : Prop := ∃ h l : ℤ, β = (h : ℝ)*α+l

end SyracuseRotation

/-!
# Normalized families with a fixed disagreement bound

A growing translation order and a vanishing relative initial
height will be used together with one limiting irrational phase.
The regularity condition refers only to the clock after a fixed
letter cutoff and the heights of fixed translates.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- The binary logarithm of three. -/
def delta : ℝ := Real.log 3 / Real.log 2

/-- Binary log-height per row of the period. -/
def logHeight (n p : ℕ) : ℝ := (Real.log n / Real.log 2) / p

/-- Comparisons along one limiting irrational direction. -/
structure Series (D : ℕ) where
  /-- The individual laps. -/
  C : ℕ → Cycle
  /-- Proper translations. -/
  t : ℕ → ℕ
  /-- Limit of the normalized translations. -/
  α : ℝ
  /-- Periods tend to infinity. -/
  hp : Tendsto (fun i => (C i).p) along atTop
  /-- The initial height in bits is sublinear. -/
  hB : Tendsto (fun i => (C i).frac (C i).B) along (nhds 0)
  /-- Every translation is proper. -/
  ht : ∀ i, 0 < t i ∧ t i < (C i).p
  /-- At most a fixed number of letters change. -/
  hcount : ∀ i, (C i).d (t i) ≤ D
  /-- The translation orders grow with the index. -/
  ho : ∀ i, i < (C i).order (t i)
  /-- The limiting direction is realized. -/
  hα : Tendsto (fun i => (C i).frac (t i)) along (nhds α)
  /-- No nonzero multiple of the limit is integral. -/
  hirr : aperiodic α

namespace Series

variable {D : ℕ} (f : Series D)

/-- The cut reached after a fixed number of translations. -/
def pos (q i : ℕ) : ℕ := (q * f.t i) % (f.C i).p

/-- Numerator at that cut. -/
def value (q i : ℕ) : ℕ := (f.C i).X (f.pos q i)

/-- A large letter is replaced by zero. -/
def trim (η : ℝ) (i j : ℕ) : ℕ :=
  if (f.C i).frac ((f.C i).e j) < η then (f.C i).e j else 0

/-- Positions removed from one lap of the clock. -/
def removed (η : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.range (f.C i).p).filter fun j => η ≤ (f.C i).frac ((f.C i).e j)

/-- Prefix sum of the retained letters. -/
def «prefix» (η : ℝ) (i k : ℕ) : ℕ := ∑ j ∈ Finset.range k, f.trim η i j

end Series

/-- Corrected prefix convergence and positive heights arbitrarily close to zero. -/
structure Regular {D : ℕ} (f : Series D) (η b : ℝ) : Prop where
  /-- Positive deletion threshold. -/
  hη : 0 < η
  /-- Positive limiting clock slope. -/
  hb : 0 < b
  /-- The homogeneous transfer has strictly positive limiting growth. -/
  hδ : b < delta
  /-- A bounded number of deletions suffices. -/
  hcut : ∃ M : ℕ, ∀ᶠ i in along, (f.removed η i).card ≤ M
  /-- Uniform prefix convergence expressed at arbitrary moving cuts. -/
  hunif : ∀ y : ℕ → ℕ, (∀ᶠ i in along, y i ≤ (f.C i).p) →
    Tendsto (fun i => (f.C i).frac (f.prefix η i (y i)) - b * (f.C i).frac (y i))
      along (nhds 0)
  /-- Fixed translates realize arbitrarily small positive limiting heights. -/
  hsmall : ∀ ε : ℝ, 0 < ε → ∃ (q : ℕ) (h : ℝ), 0 < h ∧ h < ε ∧
    Tendsto (fun i => logHeight (f.value q i) (f.C i).p) along (nhds h)

end

end SyracuseRigidity

/-!
# Total clock and height from a bounded number of changed rows

The two prime valuations of the paired difference telescope over the
lap. A match charges its exponent to the dyadic valuation and adds
one to the ternary valuation. The exceptional rows supply a finite
budget in either estimate.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation

/-- The paired difference before a row. -/
private def difference (C : Cycle) (t i : ℕ) : ℕ := Nat.dist (C.X i) (C.X (i+t))

/-- A complete lap preserves the paired difference. -/
private theorem difference_period (C : Cycle) (t : ℕ) :
    difference C t C.p = difference C t 0 := by
  unfold difference
  have h0 : C.X C.p = C.X 0 := by simpa only [Nat.zero_add] using C.xp 0
  rw [h0, Nat.add_comm C.p t, C.xp, Nat.zero_add]

/-- Matched rows transport both valuations exactly. -/
private theorem valuation_step (C : Cycle) (t i : ℕ) (ht : 0 < t) (hlt : t < C.p)
    (he : C.e i = C.e (i+t)) :
    C.e i + (difference C t (i+1)).factorization 2 = (difference C t i).factorization 2 ∧
      (difference C t (i+1)).factorization 3 = (difference C t i).factorization 3+1 := by
  have hpos (j : ℕ) : 0 < difference C t j := Nat.dist_pos_of_ne (C.hneq j t ht hlt)
  have hrow : 2^C.e i * difference C t (i+1) = 3 * difference C t i :=
    C.matching_difference i t he
  have hf := congrArg Nat.factorization hrow
  have hpow : (2 : ℕ)^C.e i ≠ 0 := by positivity
  rw [Nat.factorization_mul hpow (hpos (i+1)).ne',
    Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (hpos i).ne',
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization] at hf
  constructor
  · simpa only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), zero_add] using
      congrArg (fun g : ℕ →₀ ℕ => g 2) hf
  · simpa only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), zero_add, Nat.add_comm 1] using
      congrArg (fun g : ℕ →₀ ℕ => g 3) hf

/-- A dyadic height bound also bounds either prime valuation of a nonzero difference. -/
private theorem valuation_bound (C : Cycle) (t i r W : ℕ) (ht : 0 < t) (hlt : t < C.p)
    (hr : 2 ≤ r) (hX : ∀ j < C.p, C.X j ≤ 2^W) :
    (difference C t i).factorization r ≤ W := by
  have hs (j : ℕ) : C.X j ≤ 2^W := by
    rw [← C.state_mod j]
    exact hX _ (Nat.mod_lt _ C.hp)
  have hd : difference C t i ≤ 2^W := by
    unfold difference
    rw [Nat.dist_eq_max_sub_min]
    exact (Nat.sub_le _ _).trans (max_le (hs i) (hs (i+t)))
  have he : r^(difference C t i).factorization r ≤ difference C t i :=
    Nat.le_of_dvd (Nat.dist_pos_of_ne (C.hneq i t ht hlt)) (Nat.ordProj_dvd _ _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  exact (Nat.pow_le_pow_left hr _).trans (he.trans hd)

/-- A local charge inequality telescopes around a period. -/
private theorem periodic_charge (p W : ℕ) (bad : Finset ℕ) (u a : ℕ → ℕ)
    (hb : ∀ i ∈ bad, i < p) (hper : u p = u 0)
    (hstep : ∀ i < p, a i + u (i+1) ≤ u i + (if i ∈ bad then W else 0)) :
    (∑ i ∈ Finset.range p, a i) ≤ bad.card*W := by
  have hprefix (n : ℕ) (hn : n ≤ p) :
      (∑ i ∈ Finset.range n, a i)+u n ≤
        u 0 + ∑ i ∈ Finset.range n, if i ∈ bad then W else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hprev := ih (by omega)
      have hnext := hstep n (by omega)
      omega
  have h := hprefix p le_rfl
  have hfilter : (Finset.range p).filter (fun i => i ∈ bad) = bad := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨hb i hi, hi⟩⟩
  rw [hper, ← Finset.sum_filter, hfilter] at h
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
  omega

/-- Every state in the lap has a coarse dyadic bound from the initial height. -/
theorem lap_height_bound (C : Cycle) (i : ℕ) (hi : i < C.p) : C.X i+C.K ≤ 2^(C.B+C.p) := by
  have hg : C.X i+C.K ≤ 2^i*(C.X 0+C.K) := by
    simpa only [Nat.zero_add] using C.state_growth 0 i
  have h := hg.trans (Nat.mul_le_mul_left _ C.hlow)
  rw [← pow_add, Nat.add_comm i C.B] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hi.le _))

/-- Bounded disagreement and the lap height bound give a linear total-clock bound. -/
theorem lap_clock_bound (C : Cycle) (t : ℕ) (ht : 0 < t) (hlt : t < C.p) :
    C.clock 0 C.p ≤ C.d t * (2*(C.B+C.p)+2) := by
  let u (i : ℕ) := (difference C t i).factorization 2
  have hv (i : ℕ) : u i ≤ C.B+C.p :=
    valuation_bound C t i 2 _ ht hlt le_rfl
      (fun j hj => (Nat.le_add_right _ _).trans (lap_height_bound C j hj))
  unfold Cycle.clock Cycle.d
  simp only [Nat.zero_add]
  apply periodic_charge C.p _ (C.changes t) u C.e
  · intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · simp only [u, difference_period]
  · intro i hi
    by_cases hb : C.e i = C.e (i+t)
    · have hn : i ∉ C.changes t := by simp [Cycle.changes, hb]
      simpa only [if_neg hn, add_zero, u] using (valuation_step C t i ht hlt hb).1.le
    · have hy : i ∈ C.changes t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hb⟩
      have he := C.letter_cap i (C.B+C.p) (lap_height_bound C i hi)
      have hu := hv (i+1)
      rw [if_pos hy]
      omega

/-- If all states fit in a dyadic height, the changed rows bound the lap length. -/
theorem lap_length_of_height (C : Cycle) (t W : ℕ) (ht : 0 < t) (hlt : t < C.p)
    (hX : ∀ i < C.p, C.X i ≤ 2^W) : C.p ≤ C.d t*(W+1) := by
  let v (i : ℕ) := (difference C t i).factorization 3
  let u (i : ℕ) := W-v i
  have hv (i : ℕ) : v i ≤ W := valuation_bound C t i 3 W ht hlt (by decide) hX
  have h := periodic_charge C.p (W+1) (C.changes t) u (fun _ => 1)
    (fun _ hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    (by simp only [u, v, difference_period]) (by
      intro i hi
      change 1+(W-v (i+1)) ≤ W-v i+(if i ∈ C.changes t then W+1 else 0)
      by_cases hb : C.e i = C.e (i+t)
      · have hn : i ∉ C.changes t := by simp [Cycle.changes, hb]
        have he := (valuation_step C t i ht hlt hb).2
        change v (i+1) = v i+1 at he
        have hu := hv (i+1)
        rw [if_neg hn]
        omega
      · have hy : i ∈ C.changes t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hb⟩
        rw [if_pos hy]
        omega)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, Nat.mul_one,
    Cycle.d] using h

end SyracuseRigidity

/-!
# Disagreements near a large letter

Before the translation order is reached, distinct visited positions
contribute separately to the multiplicity of the initial letter.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- A sufficiently large letter has a forward disagreement within the given steps. -/
theorem Cycle.forward_exit (C : Cycle) (t z J : ℕ)
    (ho : J < C.order t)
    (hcost : 2*C.p + (J+1)*C.B < (J+1)*C.e z) :
    ∃ h : ℕ, h < J ∧ C.e (z+h*t) = C.e z ∧ C.e (z+h*t) ≠ C.e (z+h*t+t) := by
  by_contra! hstay
  have hsame (i : ℕ) (hi : i ≤ J) : C.e (z+i*t) = C.e z := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hin : i < J := by omega
      have he := ih hin.le
      rw [Nat.succ_mul, ← Nat.add_assoc, ← hstay i hin he]
      exact he
  let f (i : ℕ) := (z+i*t)%C.p
  let S := (Finset.range (J+1)).image f
  have hinj : Set.InjOn f (Finset.range (J+1)) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    exact C.translation_inj t z i j (by omega) (by omega) he
  have hcard : S.card = J+1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hs (a : ℕ) (ha : a ∈ S) : a < C.p := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.mod_lt _ C.hp
  have he (a : ℕ) (ha : a ∈ S) : C.e z ≤ C.e a := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hi' := Finset.mem_range.mp hi
    dsimp only [f]
    rw [C.letter_mod, hsame i (by omega)]
  have hbound := C.multiplicity S (C.e z) hs he
  rw [hcard] at hbound
  exact (not_le_of_gt hcost) hbound

/-- A sufficiently large letter also has a disagreement within the reverse steps. -/
theorem Cycle.backward_exit (C : Cycle) (t z J : ℕ)
    (ht : t < C.p) (ho : J < C.order t)
    (hcost : 2*C.p + (J+1)*C.B < (J+1)*C.e z) :
    ∃ k : ℕ, 0 < k ∧ k ≤ J ∧
      C.e (z+k*(C.p-t)) ≠ C.e (z+k*(C.p-t)+t) := by
  have horder : C.order (C.p-t) = C.order t := by
    simp only [Cycle.order, Nat.gcd_self_sub_left ht.le]
  obtain ⟨h, hh, _, hne⟩ := C.forward_exit (C.p-t) z J (by rwa [horder]) hcost
  refine ⟨h+1, by omega, by omega, ?_⟩
  have hend : z+(h+1)*(C.p-t)+t = z+h*(C.p-t)+C.p := by
    rw [Nat.succ_mul]
    omega
  rw [hend, C.ep, Nat.succ_mul, ← Nat.add_assoc]
  exact hne.symm

end SyracuseRotation

/-!
# A common cutoff for the clock

Every letter of positive normalized size reaches a changed row in a
bounded number of steps. The finitely many limiting sizes of those
changed letters supply the cutoff.
-/

set_option autoImplicit false

namespace SyracuseRigidity.Series

open Filter SyracuseRotation

variable {D : ℕ} (f : Series D)

/-- A constant number of rows is negligible relative to the period. -/
theorem constant_frac (m : ℕ) :
    Tendsto (fun i => (f.C i).frac m) along (nhds 0) := by
  have h : Tendsto (fun i => (((f.C i).p : ℝ))⁻¹) along (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp f.hp)
  simpa only [Cycle.frac, div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds (x := (m : ℝ))).mul h

/-- The total clock has a linear bound after discarding small periods. -/
theorem clock_budget : ∀ᶠ i in along, (f.C i).clock 0 (f.C i).p ≤ (6*D)*(f.C i).p := by
  filter_upwards [(tendsto_order.mp f.hB).2 1 zero_lt_one] with i hi
  let C := f.C i
  have hB : C.B ≤ C.p :=
    (C.frac_le.mp (hi.le.trans_eq C.frac_period.symm))
  have hc := lap_clock_bound C (f.t i) (f.ht i).1 (f.ht i).2
  have hp := C.hp
  calc
    _ ≤ C.d (f.t i) * (2*(C.B+C.p)+2) := hc
    _ ≤ D * (6*C.p) := Nat.mul_le_mul (f.hcount i) (by omega)
    _ = (6*D)*C.p := by ac_rfl

/-- The retained letter is either unchanged or zero. -/
theorem trim_le (η : ℝ) (i j : ℕ) : f.trim η i j ≤ (f.C i).e j := by
  unfold trim
  split <;> simp

/-- Replacing oversized letters preserves the period. -/
theorem trim_period (η : ℝ) (i j : ℕ) : f.trim η i (j+(f.C i).p) = f.trim η i j := by
  simp only [trim, (f.C i).ep]

/-- Reducing an index modulo the period preserves its retained letter. -/
theorem trim_mod (η : ℝ) (i j : ℕ) : f.trim η i (j%(f.C i).p) = f.trim η i j := by
  simp only [trim, (f.C i).letter_mod]

/-- A retained prefix is bounded by the original clock over that prefix. -/
theorem prefix_le_clock (η : ℝ) (i j : ℕ) : f.prefix η i j ≤ (f.C i).clock 0 j := by
  unfold «prefix» Cycle.clock
  simp only [Nat.zero_add]
  exact Finset.sum_le_sum (fun k _ => f.trim_le η i k)

/-- Number the sources of disagreements, padding spare labels with zero. -/
private theorem number_sources (i : ℕ) :
    ∃ b : Fin D → ℕ, (∀ j, b j < (f.C i).p) ∧
      ∀ z, z < (f.C i).p → (f.C i).e z ≠ (f.C i).e (z+f.t i) → ∃ j, b j = z := by
  let C := f.C i
  let s := C.changes (f.t i)
  let b (j : Fin D) := if hj : (j : ℕ) < s.card
    then s.orderEmbOfFin rfl ⟨j, hj⟩ else 0
  refine ⟨b, ?_, ?_⟩
  · intro j
    dsimp only [b]
    split
    · have hm := s.orderEmbOfFin_mem rfl ⟨j, by assumption⟩
      exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    · exact C.hp
  · intro z hz hne
    have hs : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, hne⟩
    have hr : z ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hs
    obtain ⟨j, hj⟩ := hr
    have hc : s.card ≤ D := f.hcount i
    refine ⟨⟨j, j.isLt.trans_le hc⟩, ?_⟩
    simpa [b, j.isLt] using hj

/-- A large letter eventually has the same size as some changed source. -/
private theorem heavy_source (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in along, ∀ z, ε ≤ (f.C i).frac ((f.C i).e z) →
      ∃ r, r < (f.C i).p ∧ (f.C i).e r = (f.C i).e z ∧
        (f.C i).e r ≠ (f.C i).e (r+f.t i) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (2/ε)
  let K : ℝ := ((J+1 : ℕ) : ℝ)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hcast : (J : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast Nat.le_succ J
  have hlarge : 2 < K*ε := (div_lt_iff₀ he).mp (hJ.trans_le hcast)
  have hmargin : 0 < (K*ε-2)/K := div_pos (sub_pos.mpr hlarge) hK
  have horder : ∀ᶠ i in along, J < i := (eventually_gt_atTop J).filter_mono along_le
  filter_upwards [horder, (tendsto_order.mp f.hB).2 _ hmargin] with i hi hs
  intro z hz
  let C := f.C i
  let t := f.t i
  have hcost : 2*C.p+(J+1)*C.B < (J+1)*C.e z := by
    apply C.frac_lt.mp
    rw [C.frac_add, C.frac_mul, C.frac_period, C.frac_mul, C.frac_mul]
    change 2*1 + K*C.frac C.B < K*C.frac (C.e z)
    have hm := (lt_div_iff₀ hK).mp hs
    rw [mul_comm _ K] at hm
    have hleft : 2*1 + K*C.frac C.B < K*ε := by linarith only [hm]
    exact hleft.trans_le (mul_le_mul_of_nonneg_left hz hK.le)
  obtain ⟨h, _, hsame, hne⟩ := C.forward_exit t z J (hi.trans (f.ho i)) hcost
  let a := z+h*t
  let r := a % C.p
  have hre : C.e r = C.e a := C.letter_mod _
  have hnext : C.e (r+t) = C.e (a+t) := by
    rw [← C.letter_mod (r+t), ← C.letter_mod (a+t)]
    dsimp only [r]
    rw [Nat.mod_add_mod]
  exact ⟨r, Nat.mod_lt _ C.hp, hre.trans hsame, by rwa [hre, hnext]⟩

/-- A single positive number is below all positive limits in a finite family. -/
private theorem positive_floor (w : Fin D → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ j, 0 < w j → η < w j := by
  classical
  let S : Finset ℝ := insert 1 ((Finset.univ.filter (fun j => 0 < w j)).image w)
  have hs : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hmin : 0 < S.min' hs := by
    rcases Finset.mem_insert.mp (S.min'_mem hs) with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact (Finset.mem_filter.mp hj).2
  refine ⟨S.min' hs / 2, by positivity, ?_⟩
  intro j hj
  have hjS : w j ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
  exact (half_lt_self hmin).trans_le (S.min'_le _ hjS)

/-- Below the common cutoff all normalized retained letters converge uniformly to zero. -/
theorem cutoff_exists : ∃ η : ℝ, 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in along, ∀ j, (f.C i).frac (f.trim η i j) < ε := by
  choose b hb using f.number_sources
  have hlim (j : Fin D) : ∃ w : ℝ,
      Tendsto (fun i => (f.C i).frac ((f.C i).e (b i j))) along (nhds w) := by
    obtain ⟨w, _, hw⟩ := along_limit (fun i => (f.C i).frac ((f.C i).e (b i j))) 0 (6*D) (by
      filter_upwards [f.clock_budget] with i hi
      let C := f.C i
      refine ⟨C.frac_nonneg _, ?_⟩
      have hem : b i j ∈ Finset.range C.p := Finset.mem_range.mpr ((hb i).1 j)
      have hrow : C.e (b i j) ≤ C.clock 0 C.p := by
        unfold Cycle.clock
        simp only [Nat.zero_add]
        exact Finset.single_le_sum (f := C.e) (fun _ _ => Nat.zero_le _) hem
      have h := C.frac_le.mpr (hrow.trans hi)
      rwa [C.frac_mul, C.frac_period, mul_one, Nat.cast_mul, Nat.cast_ofNat] at h)
    exact ⟨w, hw⟩
  choose w hw using hlim
  obtain ⟨η, hη, hf⟩ := positive_floor w
  refine ⟨η, hη, ?_⟩
  intro ε he
  have hl : ∀ᶠ i in along, ∀ j, ε ≤ (f.C i).frac ((f.C i).e (b i j)) →
      η ≤ (f.C i).frac ((f.C i).e (b i j)) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : 0 < w j
    · filter_upwards [(tendsto_order.mp (hw j)).1 η (hf j h)] with i hi
      exact fun _ => hi.le
    · filter_upwards [(tendsto_order.mp (hw j)).2 ε ((le_of_not_gt h).trans_lt he)] with i hi
      exact fun hz => (not_le_of_gt hi hz).elim
  filter_upwards [f.heavy_source ε he, hl] with i hi hli
  intro z
  unfold trim
  split
  · rename_i hz
    by_contra! hn
    obtain ⟨r, hr, hre, hne⟩ := hi z hn
    obtain ⟨j, hj⟩ := (hb i).2 r hr hne
    have hletter : (f.C i).e (b i j) = (f.C i).e z := by rw [hj, hre]
    have hsmall : ε ≤ (f.C i).frac ((f.C i).e (b i j)) := by rwa [hletter]
    have hlarge := hli j hsmall
    rw [hletter] at hlarge
    exact (not_le_of_gt hz) hlarge
  · simpa only [Cycle.frac, Nat.cast_zero, zero_div] using he

/-- The total clock bound controls the number of deletions at any positive cutoff. -/
theorem removed_bound (η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, ∀ᶠ i in along, (f.removed η i).card ≤ M := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt ((6*(D : ℝ))/η)
  have hm := (div_lt_iff₀ hη).mp hM
  refine ⟨M, ?_⟩
  filter_upwards [f.clock_budget] with i hi
  let C := f.C i
  let S := f.removed η i
  have hsub : S ⊆ Finset.range C.p := Finset.filter_subset _ _
  have hp : 0 < (C.p : ℝ) := by exact_mod_cast C.hp
  have hsum : (∑ j ∈ S, C.e j) ≤ (6*D)*C.p := by
    apply le_trans _ hi
    unfold Cycle.clock
    simp only [Nat.zero_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hlow : ∀ j ∈ S, η*(C.p : ℝ) ≤ (C.e j : ℝ) := by
    intro j hj
    exact (le_div_iff₀ hp).mp (Finset.mem_filter.mp hj).2
  have h := Finset.sum_le_sum hlow
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hh : (∑ j ∈ S, (C.e j : ℝ)) ≤ (6*(D : ℝ))*(C.p : ℝ) := by exact_mod_cast hsum
  have hcard : (S.card : ℝ)*η ≤ 6*(D : ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    exact h.trans hh
  have hle : (S.card : ℝ) ≤ M := (le_of_lt (lt_of_mul_lt_mul_right (hcard.trans_lt hm) hη.le))
  exact_mod_cast hle

/-- The full retained clock counts at least one per nondeleted row. -/
theorem prefix_baseline (η : ℝ) (i : ℕ) :
    (f.C i).p ≤ f.prefix η i (f.C i).p + (f.removed η i).card := by
  classical
  let C := f.C i
  let S := f.removed η i
  have hs : (Finset.range C.p).filter (fun j => j ∈ S) = S := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hj => ⟨(Finset.mem_filter.mp hj).1, hj⟩⟩
  have h : (∑ j ∈ Finset.range C.p, 1) ≤
      ∑ j ∈ Finset.range C.p, (f.trim η i j + if j ∈ S then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases hlt : C.frac (C.e j) < η
    · have hp := C.he j
      change C.frac (C.e j) < η at hlt
      change 1 ≤ (if C.frac (C.e j) < η then C.e j else 0) + _
      rw [if_pos hlt]
      omega
    · have hin : j ∈ S := Finset.mem_filter.mpr ⟨hj, le_of_not_gt hlt⟩
      simp [if_pos hin]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hs] at h
  have hprefix : (∑ j ∈ Finset.range (f.C i).p, (1:ℕ)) ≤
      f.prefix η i (f.C i).p + ∑ j ∈ f.removed η i, (1:ℕ) := h
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one] using hprefix

end SyracuseRigidity.Series

/-!
# Affine height bounds from homogeneous suffixes
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation

/-- Split the first letter from a nonempty clock. -/
private theorem clock_head (C : Cycle) (a L : ℕ) :
    C.clock a (L+1) = C.e a + C.clock (a+1) L := by
  simp only [Cycle.clock, Finset.sum_range_succ', Nat.add_zero]
  rw [add_comm (C.e a)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

/-- Bound the state by the number of affine terms and their largest suffix factor. -/
theorem height_of_suffixes (C : Cycle) (k : ℕ) (U : ℝ)
    (hU : ∀ j ≤ k, (3:ℝ)^(k-j)/(2:ℝ)^(C.clock j (k-j)) ≤ U) :
    (C.X k : ℝ) ≤ ((k:ℝ)+1)*(2:ℝ)^C.B*U := by
  let F (j : ℕ) : ℝ := (3:ℝ)^(k-j)/(2:ℝ)^(C.clock j (k-j))
  have hFpos (j : ℕ) : 0 < F j := by dsimp [F]; positivity
  have hx : (C.X 0 : ℝ) ≤ (2:ℝ)^C.B := by
    exact_mod_cast (show C.X 0 ≤ 2^C.B by have := C.hlow; omega)
  have hKn : (C.K : ℝ) ≤ (2:ℝ)^C.B := by
    exact_mod_cast (show C.K ≤ 2^C.B by have := C.hlow; omega)
  have hK : (C.K : ℝ) / 3 ≤ (2:ℝ)^C.B := by
    have hp : 0 ≤ (C.K : ℝ) := by positivity
    linarith
  have hprefix (j : ℕ) (hj : j ≤ k) :
      (C.X j : ℝ)*F j ≤ ((j:ℝ)+1)*(2:ℝ)^C.B*U := by
    induction j with
    | zero =>
        have hF0 : F 0 ≤ U := hU 0 hj
        simpa only [Nat.cast_zero, zero_add, one_mul] using
          mul_le_mul hx hF0 (hFpos 0).le (by positivity : 0 ≤ (2:ℝ)^C.B)
    | succ j ih =>
        have heq : F j = (3/(2:ℝ)^C.e j)*F (j+1) := by
          dsimp [F]
          rw [show k-j = (k-(j+1))+1 by omega, clock_head, pow_succ, pow_add]
          field_simp
        have hrow : (C.X (j+1) : ℝ) = (3*(C.X j : ℝ)+C.K)/(2:ℝ)^C.e j := by
          apply (eq_div_iff (by positivity : (2:ℝ)^C.e j ≠ 0)).mpr
          rw [mul_comm]
          exact_mod_cast C.row j
        have hterm : ((C.K : ℝ)/3)*F j ≤ (2:ℝ)^C.B*U :=
          mul_le_mul hK (hU j (by omega)) (hFpos j).le (by positivity)
        calc
          (C.X (j+1) : ℝ)*F (j+1) = (C.X j : ℝ)*F j + ((C.K : ℝ)/3)*F j := by
            rw [hrow, heq]
            ring
          _ ≤ ((j:ℝ)+1)*(2:ℝ)^C.B*U + (2:ℝ)^C.B*U :=
            add_le_add (ih (by omega)) hterm
          _ = ((↑(j+1):ℝ)+1)*(2:ℝ)^C.B*U := by push_cast; ring
  simpa [F, Cycle.clock] using hprefix k le_rfl

end SyracuseRigidity

/-!
# Logarithmic normalization of height bounds
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- The natural logarithm of two is positive. -/
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- The binary logarithm of three multiplied by the unit logarithm. -/
theorem delta_log_two : delta * Real.log 2 = Real.log 3 :=
  div_mul_cancel₀ _ log_two_pos.ne'

/-- A homogeneous transfer is bounded by a binary power of its logarithm. -/
theorem suffix_le_rpow (n H : ℕ) (u : ℝ) (h : delta*n-H ≤ u) :
    (3:ℝ)^n/(2:ℝ)^H ≤ (2:ℝ)^u := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  have he : (delta*n-(H:ℝ))*Real.log 2 = n*Real.log 3-H*Real.log 2 := by
    rw [sub_mul, mul_right_comm delta, delta_log_two, mul_comm (Real.log 3)]
  rw [← he]
  exact mul_le_mul_of_nonneg_right h log_two_pos.le

/-- Convert a dyadic state bound to a normalized logarithmic bound. -/
theorem height_le_iff (C : Cycle) (n W : ℕ) (hn : 0 < n) :
    logHeight n C.p ≤ C.frac W ↔ n ≤ 2^W := by
  have hp : 0 < (C.p : ℝ) := by exact_mod_cast C.hp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold logHeight Cycle.frac
  rw [div_le_div_iff_of_pos_right hp, div_le_iff₀ log_two_pos, ← Real.log_pow]
  rw [Real.log_le_log_iff hnR (by positivity)]
  exact_mod_cast (Iff.rfl : n ≤ 2^W ↔ n ≤ 2^W)

/-- A homogeneous clock lower bound gives the corresponding height lower bound. -/
theorem height_ge_clock (C : Cycle) (n H : ℕ) (h : 3^n ≤ 2^H*C.X n) :
    delta*C.frac n - C.frac H ≤ logHeight (C.X n) C.p := by
  have hp : 0 < (C.p : ℝ) := by exact_mod_cast C.hp
  have hx : 0 < (C.X n : ℝ) := by exact_mod_cast C.hx n
  have hR : (3:ℝ)^n ≤ (2:ℝ)^H*(C.X n : ℝ) := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity : 0 < (3:ℝ)^n) hR
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow, Real.log_pow] at hl
  unfold logHeight Cycle.frac
  rw [← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right hp,
    le_div_iff₀ log_two_pos, sub_mul, mul_right_comm delta, delta_log_two]
  linarith only [hl]

/-- The binary logarithm of the number of terms of an affine sum is sublinear. -/
theorem log_lap_zero {D : ℕ} (f : Series D) :
    Tendsto (fun i => logHeight ((f.C i).p+1) (f.C i).p) along (nhds 0) := by
  have hp : Tendsto (fun i => ((f.C i).p : ℝ)) along atTop :=
    tendsto_natCast_atTop_atTop.comp f.hp
  have h1 : Tendsto (fun i => ((f.C i).p : ℝ)+1) along atTop :=
    tendsto_atTop_add_const_right _ 1 hp
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact ha.trans_le (div_nonneg (Real.log_nonneg hx) (by linarith))
    · intro a ha
      let M : ℝ := 2/a
      have hM : 0 < M := by dsimp [M]; positivity
      filter_upwards [eventually_gt_atTop (0:ℝ),
        eventually_gt_atTop (2*Real.log M/a)] with x hx hbound
      have hbound' := (div_lt_iff₀ ha).mp hbound
      have h := Real.log_le_sub_one_of_pos (div_pos hx hM)
      rw [Real.log_div hx.ne' hM.ne'] at h
      have he : x/M = x*a/2 := by dsimp [M]; rw [div_div_eq_mul_div]
      rw [he] at h
      apply (div_lt_iff₀ hx).mpr
      nlinarith only [h, hbound']
  have hsmall := hlog.comp h1
  have hratio : Tendsto (fun i => ((f.C i).p+1 : ℝ)/(f.C i).p) along (nhds 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) along (nhds 1) := tendsto_const_nhds
    have h := hconst.add (tendsto_inv_atTop_zero.comp hp)
    convert h using 1
    · funext i
      have hp' : ((f.C i).p : ℝ) ≠ 0 := by exact_mod_cast (f.C i).hp.ne'
      rw [add_div, div_self hp', one_div]
      rfl
    · simp
  have ht := (hsmall.mul hratio).div_const (Real.log 2)
  convert ht using 1
  · funext i
    have h1' : ((f.C i).p : ℝ)+1 ≠ 0 := by positivity
    dsimp [logHeight, Function.comp_def]
    push_cast
    field_simp
  · simp

end SyracuseRigidity

/-!
# Strictness of the normalized retained-clock slope
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- Testing the error at arbitrary moving cuts bounds it across the whole lap. -/
private theorem prefix_error {D : ℕ} (f : Series D) (η b ε : ℝ) (hε : 0 < ε)
    (hunif : ∀ y : ℕ → ℕ, (∀ᶠ i in along, y i ≤ (f.C i).p) →
      Tendsto (fun i => (f.C i).frac (f.prefix η i (y i)) -
        b*(f.C i).frac (y i)) along (nhds 0)) :
    ∀ᶠ i in along, ∀ k ≤ (f.C i).p,
      |(f.C i).frac (f.prefix η i k)-b*(f.C i).frac k| < ε := by
  classical
  let bad (i k : ℕ) := k ≤ (f.C i).p ∧
    ε ≤ |(f.C i).frac (f.prefix η i k)-b*(f.C i).frac k|
  by_contra h
  have hbad : ∀ᶠ i in along, ∃ k, bad i k := by
    filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
    obtain ⟨k, hk⟩ := not_forall.mp hi
    obtain ⟨hle, hnlt⟩ := Classical.not_imp.mp hk
    exact ⟨k, hle, le_of_not_gt hnlt⟩
  let y (i : ℕ) := if h : ∃ k, bad i k then Classical.choose h else 0
  have hy : ∀ᶠ i in along, bad i (y i) := by
    filter_upwards [hbad] with i hi
    simpa only [y, dif_pos hi] using Classical.choose_spec hi
  have hcut : ∀ᶠ i in along, y i ≤ (f.C i).p := hy.mono (fun _ h => h.1)
  have ht := (hunif y hcut).abs
  rw [abs_zero] at ht
  obtain ⟨i, hi, hlt⟩ := (hy.and ((tendsto_order.mp ht).2 ε hε)).exists
  exact (not_lt_of_ge hi.2) hlt

/-- A retained-clock segment is at most its original clock. -/
private theorem prefix_segment {D : ℕ} (f : Series D) (η : ℝ) (i j k : ℕ) (hjk : j ≤ k) :
    f.prefix η i k ≤ f.prefix η i j + (f.C i).clock j (k-j) := by
  unfold Series.prefix Cycle.clock
  conv_lhs =>
    rw [show k = j+(k-j) by omega, Finset.sum_range_add]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro l _
  unfold Series.trim
  split <;> omega

/-- If the retained slope dominates the binary growth rate, every state is small. -/
private theorem upper_of_error {D : ℕ} (f : Series D) (η b ε : ℝ)
    (hδ : delta ≤ b) (i : ℕ)
    (he : ∀ k ≤ (f.C i).p,
      |(f.C i).frac (f.prefix η i k)-b*(f.C i).frac k| < ε)
    (k : ℕ) (hk : k ≤ (f.C i).p) :
    logHeight ((f.C i).X k) (f.C i).p ≤ (f.C i).frac (f.C i).B + 2*ε +
      logHeight ((f.C i).p+1) (f.C i).p := by
  let C := f.C i
  have hp : 0 < (C.p : ℝ) := by exact_mod_cast C.hp
  have hclock (j : ℕ) (hj : j ≤ k) :
      delta*(↑(k-j):ℝ)-(C.clock j (k-j) : ℝ) ≤ 2*ε*(C.p : ℝ) := by
    have hu := (abs_lt.mp (he j (hj.trans hk))).2
    have hl := (abs_lt.mp (he k hk)).1
    change (f.prefix η i j : ℝ)/(C.p : ℝ)-b*((j:ℝ)/C.p) < ε at hu
    change -ε < (f.prefix η i k : ℝ)/(C.p : ℝ)-b*((k:ℝ)/C.p) at hl
    rw [← mul_div_assoc, ← sub_div, div_lt_iff₀ hp] at hu
    rw [← mul_div_assoc, ← sub_div, lt_div_iff₀ hp] at hl
    have hs : (f.prefix η i k : ℝ) ≤ (f.prefix η i j : ℝ)+(C.clock j (k-j) : ℝ) := by
      exact_mod_cast prefix_segment f η i j k hj
    have hm := mul_le_mul_of_nonneg_right hδ (show 0 ≤ (↑(k-j):ℝ) by positivity)
    rw [Nat.cast_sub hj] at hm ⊢
    linarith only [hu, hl, hs, hm]
  let U := (2:ℝ)^(2*ε*(C.p : ℝ))
  have hU : 0 < U := by dsimp [U]; positivity
  have hx : (C.X k : ℝ) ≤ ((C.p:ℝ)+1)*(2:ℝ)^C.B*U := by
    refine (height_of_suffixes C k U (fun j hj => suffix_le_rpow _ _ _ (hclock j hj))).trans ?_
    have hkp : (k:ℝ) ≤ C.p := by exact_mod_cast hk
    gcongr
  have hXpos : (0:ℝ) < C.X k := by exact_mod_cast C.hx k
  have hlog := Real.log_le_log hXpos hx
  rw [Real.log_mul (by positivity) hU.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hUlog : Real.log U = (2*ε*(C.p : ℝ))*Real.log 2 :=
    Real.log_rpow (by norm_num : (0:ℝ) < 2) _
  rw [hUlog] at hlog
  change (Real.log (C.X k) / Real.log 2) / (C.p : ℝ) ≤
    (C.B : ℝ) / C.p + 2*ε + (Real.log ((C.p+1 : ℕ) : ℝ) / Real.log 2) / C.p
  push_cast
  rw [div_le_iff₀ hp, div_le_iff₀ log_two_pos]
  simp only [add_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [hlog]

/-- Uniformly sublinear log heights would contradict the ternary period count. -/
theorem strict_clock_slope {D : ℕ} (f : Series D) (η b : ℝ)
    (hunif : ∀ y : ℕ → ℕ, (∀ᶠ i in along, y i ≤ (f.C i).p) →
      Tendsto (fun i => (f.C i).frac (f.prefix η i (y i)) -
        b*(f.C i).frac (y i)) along (nhds 0)) :
    b < delta := by
  by_contra! hδ
  let γ : ℝ := 1/(2*((D:ℝ)+1))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have he := prefix_error f η b (γ/4) (by positivity) hunif
  have ht : Tendsto (fun i => (f.C i).frac (f.C i).B +
      logHeight ((f.C i).p+1) (f.C i).p) along (nhds 0) := by
    simpa only [add_zero] using f.hB.add (log_lap_zero f)
  have hsmall := (tendsto_order.mp ht).2 (γ/2) (by positivity)
  have hlarge := f.hp.eventually (eventually_gt_atTop (4*D))
  obtain ⟨i, herror, hsmall', hlarge'⟩ := (he.and (hsmall.and hlarge)).exists
  let C := f.C i
  let W : ℕ := ⌈γ*(C.p:ℝ)⌉₊
  have hp : 0 < (C.p : ℝ) := by exact_mod_cast C.hp
  have hγp : 0 ≤ γ*(C.p : ℝ) := by positivity
  have hγW : γ ≤ C.frac W := (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  have hX (k : ℕ) (hk : k < C.p) : C.X k ≤ 2^W := by
    apply (height_le_iff C _ W (C.hx k)).mp
    apply le_trans _ hγW
    have hu := upper_of_error f η b (γ/4) hδ i herror k hk.le
    linarith only [hu, hsmall']
  have hlap := lap_length_of_height C (f.t i) W (f.ht i).1 (f.ht i).2 hX
  have hlap' : C.p ≤ D*(W+1) :=
    hlap.trans (Nat.mul_le_mul_right _ (f.hcount i))
  have hW : (W : ℝ) < γ*(C.p : ℝ)+1 := Nat.ceil_lt_add_one hγp
  have hfrac : (D:ℝ)*γ ≤ 1/2 := by
    dsimp [γ]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0:ℝ) < 2*((D:ℝ)+1))]
    ring_nf
    linarith only
  have hf := mul_le_mul_of_nonneg_right hfrac hp.le
  have hbound := mul_le_mul_of_nonneg_left hW.le (show (0:ℝ) ≤ D by positivity)
  have hlargeR : 4*(D:ℝ) < C.p := by exact_mod_cast hlarge'
  have hreal : (C.p : ℝ) ≤ (D:ℝ)*((W:ℝ)+1) := by exact_mod_cast hlap'
  nlinarith only [hf, hbound, hlargeR, hreal]

end SyracuseRigidity

/-!
# Limits of fixed translation powers

An irrational limiting phase keeps a fixed positive power away from
the discontinuities of the floor. Its quotient is therefore constant
along the comparison, while its residue converges.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- A fixed translation power has an eventual integral quotient and a limiting phase. -/
theorem phase_power {D : ℕ} (f : Series D) (q : ℕ) :
    ∃ m : ℕ, (∀ᶠ i in along, f.pos q i + m*(f.C i).p = q*f.t i) ∧
      Tendsto (fun i => (f.C i).frac (f.pos q i)) along (nhds ((q : ℝ)*f.α-m)) := by
  by_cases hq : q = 0
  · subst q
    refine ⟨0, Eventually.of_forall (fun i => by simp [Series.pos]), ?_⟩
    simp [Series.pos, Cycle.frac]
  let u := (q : ℝ)*f.α
  let m := ⌊u⌋₊
  have hα : 0 ≤ f.α := ge_of_tendsto f.hα
    (Eventually.of_forall fun i => (f.C i).frac_nonneg _)
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg q) hα
  have hmlo : (m : ℝ) < u := by
    have hne := f.hirr (q : ℤ) (m : ℤ) (by exact_mod_cast hq)
    apply lt_of_le_of_ne (Nat.floor_le hu)
    intro h
    apply hne
    simpa only [Int.cast_natCast] using h.symm
  have hmhi : u < (m : ℝ)+1 := Nat.lt_floor_add_one u
  have hlim : Tendsto (fun i => (q : ℝ)*(f.C i).frac (f.t i)) along (nhds u) :=
    tendsto_const_nhds.mul f.hα
  have hquot : ∀ᶠ i in along, (q*f.t i)/(f.C i).p = m := by
    filter_upwards [(tendsto_order.mp hlim).1 _ hmlo, (tendsto_order.mp hlim).2 _ hmhi]
      with i hlow hhigh
    let C := f.C i
    have hlo : m*C.p ≤ q*f.t i := C.frac_le.mp (by
      rw [C.frac_mul, C.frac_period, mul_one, C.frac_mul]
      exact hlow.le)
    have hhi : q*f.t i < (m+1)*C.p := C.frac_lt.mp (by
      rw [C.frac_mul, C.frac_mul, C.frac_period, mul_one, Nat.cast_add, Nat.cast_one]
      exact hhigh)
    exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul C.hp).mpr hhi))
      ((Nat.le_div_iff_mul_le C.hp).mpr hlo)
  have hpos : ∀ᶠ i in along, f.pos q i+m*(f.C i).p = q*f.t i := by
    filter_upwards [hquot] with i hi
    unfold Series.pos
    rw [← hi, Nat.mul_comm ((q*f.t i)/(f.C i).p), Nat.mod_add_div]
  refine ⟨m, hpos, ?_⟩
  apply (hlim.sub tendsto_const_nhds).congr'
  filter_upwards [hpos] with i hi
  have hh := congrArg (f.C i).frac hi
  rw [Cycle.frac_add, Cycle.frac_mul, Cycle.frac_period, mul_one, Cycle.frac_mul] at hh
  linarith only [hh]

end SyracuseRigidity

/-!
# Signed errors in a unimodular basis

A basis with opposite signed errors controls shorter returns and
restricts the coefficient of a comparison between consecutive scales.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- A pair with determinant `1` or `-1` generates every integer pair. -/
private theorem return_basis (q p Q P m l : ℤ)
    (hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1) :
    ∃ A C : ℤ, m = A*q+C*Q ∧ l = A*p+C*P := by
  have hsquare : (q*P-Q*p)^2 = 1 := by
    rcases hdet with h | h <;> rw [h] <;> norm_num
  refine ⟨(q*P-Q*p)*(m*P-Q*l), (q*P-Q*p)*(q*l-m*p), ?_, ?_⟩
  · calc
      m = m*(q*P-Q*p)^2 := by rw [hsquare, mul_one]
      _ = _ := by ring
  · calc
      l = l*(q*P-Q*p)^2 := by rw [hsquare, mul_one]
      _ = _ := by ring

/-- The signed error is linear in the two integer basis coefficients. -/
private theorem return_error_coordinates (q p Q P σ m l : ℤ) (α θ φ : ℝ)
    (hs : σ = 1 ∨ σ = -1) (hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1)
    (he : (q : ℝ)*α-p = (σ : ℝ)*θ) (hf : (Q : ℝ)*α-P = -(σ : ℝ)*φ) :
    ∃ A C : ℤ, m = A*q+C*Q ∧
      (σ : ℝ)*((m : ℝ)*α-l) = (A : ℝ)*θ-(C : ℝ)*φ := by
  obtain ⟨A, C, hm, hl⟩ := return_basis q p Q P m l hdet
  have hsquare : (σ : ℝ)^2 = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  have herror : (m : ℝ)*α-l = (A : ℝ)*((q : ℝ)*α-p)+(C : ℝ)*((Q : ℝ)*α-P) := by
    rw [hm, hl]
    push_cast
    ring
  refine ⟨A, C, hm, ?_⟩
  rw [herror, he, hf]
  calc
    _ = (σ : ℝ)^2 * ((A : ℝ)*θ-(C : ℝ)*φ) := by ring
    _ = _ := by rw [hsquare, one_mul]

/-- A positive denominator with a nonpositive right coefficient has a positive left one. -/
private theorem return_left_positive {q Q m A C : ℤ} (hq : 0 < q) (hQ : 0 < Q)
    (hm : 0 < m) (hcoord : m = A*q+C*Q) (hC : C ≤ 0) : 1 ≤ A := by
  by_contra! hA
  have hqa := mul_nonpos_of_nonpos_of_nonneg (show A ≤ 0 by omega) hq.le
  have hQc := mul_nonpos_of_nonpos_of_nonneg hC hQ.le
  omega

/-- A positive denominator below `Q` has absolute error at least that of `q`. -/
theorem separation (q p Q P σ : ℤ) (α θ φ : ℝ)
    (hq : 0 < q) (hQ : q < Q) (hs : σ = 1 ∨ σ = -1)
    (hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1)
    (hθ : 0 < θ) (hφ : 0 < φ)
    (he : (q : ℝ)*α-p = (σ : ℝ)*θ) (hf : (Q : ℝ)*α-P = -(σ : ℝ)*φ)
    (m l : ℤ) (hm : 0 < m) (hlt : m < Q) : θ ≤ |(m : ℝ)*α-l| := by
  obtain ⟨A, C, hcoord, herror⟩ := return_error_coordinates q p Q P σ m l α θ φ hs hdet he hf
  have habs : |(σ : ℝ)*((m : ℝ)*α-l)| = |(m : ℝ)*α-l| := by
    rcases hs with h | h
    · rw [h, Int.cast_one, one_mul]
    · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul, abs_neg]
  rw [← habs, herror]
  have hQpos := hq.trans hQ
  by_cases hC : C ≤ 0
  · have hA := return_left_positive hq hQpos hm hcoord hC
    have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hC' : (C : ℝ) ≤ 0 := by exact_mod_cast hC
    have hleft := mul_le_mul_of_nonneg_right hA' hθ.le
    have hright := mul_nonpos_of_nonpos_of_nonneg hC' hφ.le
    exact (show θ ≤ (A : ℝ)*θ-(C : ℝ)*φ by linarith only [hleft, hright]).trans (le_abs_self _)
  · have hC1 : 1 ≤ C := by omega
    have hA : A ≤ -1 := by
      by_contra! h
      have hleft := mul_nonneg (show 0 ≤ A by omega) hq.le
      have hright := mul_le_mul_of_nonneg_right hC1 hQpos.le
      rw [one_mul] at hright
      omega
    have hA' : (A : ℝ) ≤ -1 := by exact_mod_cast hA
    have hC' : (0 : ℝ) ≤ C := by exact_mod_cast (show 0 ≤ C by omega)
    have hleft := mul_le_mul_of_nonneg_right hA' hθ.le
    have hright := mul_nonneg hC' hφ.le
    exact (show θ ≤ -((A : ℝ)*θ-(C : ℝ)*φ) by linarith only [hleft, hright]).trans (neg_le_abs _)

/-- An error in the open transition interval uses the right coefficient one. -/
theorem link_error (q p Q P σ : ℤ) (k : ℕ) (α θ φ : ℝ)
    (hq : 0 < q) (hk : 1 ≤ k) (hQ : (k : ℤ)*q < Q)
    (hs : σ = 1 ∨ σ = -1) (hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1)
    (hθ : 0 < θ) (hφ : 0 < φ)
    (he : (q : ℝ)*α-p = (σ : ℝ)*θ) (hf : (Q : ℝ)*α-P = -(σ : ℝ)*φ)
    (m l : ℤ) (hm : 0 < m) (hlt : m < q+Q)
    (hlo : -((k : ℝ)*θ+φ) < (σ : ℝ)*((m : ℝ)*α-l))
    (hhi : (σ : ℝ)*((m : ℝ)*α-l) < θ) :
    ∃ h : ℕ, h < k ∧ (σ : ℝ)*((m : ℝ)*α-l) = -φ-(h : ℝ)*θ := by
  obtain ⟨A, C, hcoord, herror⟩ := return_error_coordinates q p Q P σ m l α θ φ hs hdet he hf
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hqk : q ≤ (k : ℤ)*q := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hq.le
  have hQpos := (hq.trans_le hqk).trans hQ
  rw [herror] at hlo hhi
  have hC1 : C = 1 := by
    by_contra hn
    by_cases hC : C ≤ 0
    · have hA := return_left_positive hq hQpos hm hcoord hC
      have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
      have hC' : (C : ℝ) ≤ 0 := by exact_mod_cast hC
      have hleft := mul_le_mul_of_nonneg_right hA' hθ.le
      have hright := mul_nonpos_of_nonpos_of_nonneg hC' hφ.le
      linarith only [hhi, hleft, hright]
    · have hC2 : 2 ≤ C := by omega
      have hA : A ≤ -(k : ℤ) := by
        by_contra! h
        have h1 : 1-(k : ℤ) ≤ A := by omega
        have hleft := mul_le_mul_of_nonneg_right h1 hq.le
        rw [sub_mul, one_mul] at hleft
        have hright := mul_le_mul_of_nonneg_right hC2 hQpos.le
        omega
      have hA' : (A : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hA
      have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC2
      have hleft := mul_le_mul_of_nonneg_right hA' hθ.le
      have hright := mul_le_mul_of_nonneg_right hC' hφ.le
      linarith only [hlo, hleft, hright, hφ]
  subst C
  simp only [one_mul] at hcoord
  simp only [Int.cast_one, one_mul] at herror hlo
  have hA : A ≤ 0 := by
    by_contra! hn
    have hleft := mul_le_mul_of_nonneg_right (show 1 ≤ A by omega) hq.le
    rw [one_mul] at hleft
    omega
  let h := (-A).toNat
  have hcast : (h : ℤ) = -A := Int.toNat_of_nonneg (neg_nonneg.mpr hA)
  have hcast' : (h : ℝ) = -(A : ℝ) := by exact_mod_cast hcast
  have hh : (h : ℝ) < k := by
    by_contra! hn
    have hleft := mul_le_mul_of_nonneg_right hn hθ.le
    rw [hcast', neg_mul] at hleft
    linarith only [hlo, hleft]
  refine ⟨h, by exact_mod_cast hh, ?_⟩
  rw [herror, hcast']
  ring

end SyracuseRotation

/-!
# The Euclidean expansion of an aperiodic phase

Each step keeps two integer approximations and their opposite signed
errors. Aperiodicity keeps the Euclidean remainder positive.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Two successive approximations before the initial terms are discarded. -/
private structure ExpansionPair (α : ℝ) where
  /-- The previous denominator. -/
  q : ℤ
  /-- The previous numerator. -/
  p : ℤ
  /-- The current denominator. -/
  Q : ℤ
  /-- The current numerator. -/
  P : ℤ
  /-- The sign of the previous error. -/
  sign : ℤ
  /-- The magnitude of the previous error. -/
  prev : ℝ
  /-- The magnitude of the current error. -/
  err : ℝ
  /-- The previous denominator can be zero at the entrance. -/
  hq : 0 ≤ q
  /-- The current denominator is positive. -/
  hQ : 0 < Q
  /-- The sign is a unit. -/
  hsign : sign = 1 ∨ sign = -1
  /-- The two integer columns have unit determinant. -/
  hdet : q*P-Q*p = 1 ∨ q*P-Q*p = -1
  /-- The error of the previous approximation. -/
  hprev : (q : ℝ)*α-p = (sign : ℝ)*prev
  /-- The current error has the opposite sign. -/
  herr : (Q : ℝ)*α-P = -(sign : ℝ)*err
  /-- The current error is positive. -/
  hpos : 0 < err
  /-- The Euclidean errors strictly decrease. -/
  hlt : err < prev

/-- Start with the integer columns `(0,1)` and `(1,0)`. -/
private def expansion_start {α : ℝ} (ha : 0 < α) (hb : α < 1) : ExpansionPair α where
  q := 0
  p := 1
  Q := 1
  P := 0
  sign := -1
  prev := 1
  err := α
  hq := by decide
  hQ := by decide
  hsign := Or.inr rfl
  hdet := by norm_num
  hprev := by norm_num
  herr := by norm_num
  hpos := ha
  hlt := hb

/-- The quotient of the two errors rounded down to a natural number. -/
private noncomputable def expansion_digit {α : ℝ} (S : ExpansionPair α) : ℕ :=
  ⌊S.prev / S.err⌋₊

/-- Each quotient is at least one because the previous error is larger. -/
private theorem expansion_digit_pos {α : ℝ} (S : ExpansionPair α) :
    1 ≤ expansion_digit S := by
  unfold expansion_digit
  apply Nat.le_floor
  exact (le_div_iff₀ S.hpos).mpr (by simpa only [Nat.cast_one, one_mul] using S.hlt.le)

/-- One Euclidean step updates the integer columns and subtracts the quotient times the error. -/
private noncomputable def expansion_next {α : ℝ} (S : ExpansionPair α)
    (hi : aperiodic α) : ExpansionPair α := by
  let k := expansion_digit S
  have hk : (0 : ℤ) < k := by exact_mod_cast (Nat.zero_lt_of_lt (expansion_digit_pos S))
  have hQ : 0 < (k : ℤ)*S.Q+S.q := add_pos_of_pos_of_nonneg (mul_pos hk S.hQ) S.hq
  have htotal : (((k : ℤ)*S.Q+S.q : ℤ) : ℝ)*α-↑((k : ℤ)*S.P+S.p) =
      (S.sign : ℝ)*(S.prev-(k : ℝ)*S.err) := by
    push_cast
    calc
      _ = (k : ℝ)*((S.Q : ℝ)*α-S.P)+((S.q : ℝ)*α-S.p) := by ring
      _ = _ := by rw [S.herr, S.hprev]; ring
  have hnonneg : 0 ≤ S.prev-(k : ℝ)*S.err := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ S.hpos).mp
    exact Nat.floor_le (div_nonneg (S.hpos.trans S.hlt).le S.hpos.le)
  have hremainder : 0 < S.prev-(k : ℝ)*S.err := by
    by_contra! h
    have hzero := le_antisymm h hnonneg
    exact hi _ ((k : ℤ)*S.P+S.p) hQ.ne' (sub_eq_zero.mp (by rw [htotal, hzero, mul_zero]))
  have hsmall : S.prev-(k : ℝ)*S.err < S.err := by
    have h : S.prev < ((k : ℝ)+1)*S.err := (div_lt_iff₀ S.hpos).mp (Nat.lt_floor_add_one _)
    linarith only [h]
  refine {
    q := S.Q
    p := S.P
    Q := (k : ℤ)*S.Q+S.q
    P := (k : ℤ)*S.P+S.p
    sign := -S.sign
    prev := S.err
    err := S.prev-(k : ℝ)*S.err
    hq := S.hQ.le
    hQ := hQ
    hsign := ?_
    hdet := ?_
    hprev := ?_
    herr := ?_
    hpos := hremainder
    hlt := hsmall }
  · rcases S.hsign with h | h <;> simp [h]
  · rw [show S.Q*((k : ℤ)*S.P+S.p)-((k : ℤ)*S.Q+S.q)*S.P = -(S.q*S.P-S.Q*S.p) by ring]
    rcases S.hdet with h | h <;> simp [h]
  · simpa only [Int.cast_neg] using S.herr
  · simpa only [Int.cast_neg, neg_neg] using htotal

/-- After the previous denominator becomes positive, the next denominator grows strictly. -/
private theorem expansion_next_order {α : ℝ} (S : ExpansionPair α) (hi : aperiodic α)
    (hq : 0 < S.q) : (expansion_next S hi).q < (expansion_next S hi).Q := by
  change S.Q < (expansion_digit S : ℤ)*S.Q+S.q
  have h : (1 : ℤ) ≤ expansion_digit S := by exact_mod_cast expansion_digit_pos S
  have hm := mul_le_mul_of_nonneg_right h S.hQ.le
  rw [one_mul] at hm
  omega

/-- A decreasing positive error sequence that halves in two steps tends to zero. -/
private theorem expansion_errors_zero (e : ℕ → ℝ) (hp : ∀ n, 0 < e n)
    (hd : ∀ n, e (n+1) ≤ e n) (hh : ∀ n, e (n+2) ≤ e n/2) :
    Filter.Tendsto e Filter.atTop (nhds 0) := by
  have hanti : Antitone e := antitone_nat_of_succ_le hd
  have hbound (n : ℕ) : e (2*n) ≤ e 0*(1/2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_succ]
      calc
        _ ≤ e (2*n)/2 := hh (2*n)
        _ ≤ (e 0*(1/2 : ℝ)^n)/2 := by linarith only [ih]
        _ = _ := by ring
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have hlim : Filter.Tendsto (fun n : ℕ => e 0*(1/2 : ℝ)^n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hgeo.const_mul (e 0)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans (hp n))
  · intro a ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 a ha)
    exact Filter.eventually_atTop.mpr ⟨2*N, fun n hn =>
      (hanti hn).trans_lt ((hbound N).trans_lt (hN N le_rfl))⟩

/-- Discarding the initial exceptional terms gives signed return data at every scale. -/
theorem exists_returns (α : ℝ) (ha : 0 < α) (hb : α < 1) (hi : aperiodic α) :
    Nonempty (Returns α) := by
  let base := expansion_next (expansion_start ha hb) hi
  let S : ℕ → ExpansionPair α := Nat.rec (expansion_next base hi) (fun _ F => expansion_next F hi)
  let e (n : ℕ) := (S n).err
  have hprev (n : ℕ) : (S (n+1)).prev = e n := rfl
  have hnext (n : ℕ) : e (n+1) = (S n).prev-(expansion_digit (S n) : ℝ)*e n := rfl
  have hpos (n : ℕ) : 0 < e n := (S n).hpos
  have hdec (n : ℕ) : e (n+1) < e n := (S (n+1)).hlt
  have hq (n : ℕ) : 0 < (S n).q := by
    cases n with
    | zero => exact base.hQ
    | succ n => exact (S n).hQ
  have horder (n : ℕ) : (S n).q < (S n).Q := by
    cases n with
    | zero => exact expansion_next_order base hi (expansion_start ha hb).hQ
    | succ n => exact expansion_next_order (S n) hi (hq n)
  have hfold (n : ℕ) : (S n).prev = (expansion_digit (S n) : ℝ)*e n+e (n+1) := by
    rw [hnext]
    ring
  have hhalf (n : ℕ) : e (n+2) ≤ e n/2 := by
    have h := hfold (n+1)
    rw [hprev] at h
    have hk : (1 : ℝ) ≤ expansion_digit (S (n+1)) := by exact_mod_cast expansion_digit_pos (S (n+1))
    have hm := mul_le_mul_of_nonneg_right hk (hpos (n+1)).le
    rw [one_mul] at hm
    linarith only [h, hm, hdec (n+1)]
  have hden (n : ℕ) : (n : ℤ) ≤ (S n).Q := by
    induction n with
    | zero => exact (S 0).hQ.le
    | succ n ih =>
      have h : (S n).Q < (S (n+1)).Q := horder (n+1)
      omega
  refine ⟨{
    q := fun n => (S n).Q
    p := fun n => (S n).P
    s := fun n => -(S n).sign
    e := e
    r := fun n => (S n).prev / e n
    k := fun n => expansion_digit (S n)
    hq := fun n => (S n).hQ
    hk := fun n => expansion_digit_pos (S n)
    hQ := ?_
    hs := ?_
    hflip := fun _ => rfl
    hdet := fun n => (S (n+1)).hdet
    heq := ?_
    he := hpos
    hr := ?_
    hfold := ?_
    hnext := ?_
    hbest := ?_
    hzero := expansion_errors_zero e hpos (fun n => (hdec n).le) hhalf
    hinf := ?_ }⟩
  · intro n
    change (expansion_digit (S n) : ℤ)*(S n).Q < (expansion_digit (S n) : ℤ)*(S n).Q+(S n).q
    have h := hq n
    omega
  · intro n
    rcases (S n).hsign with h | h <;> simp [h]
  · intro n
    simpa only [Int.cast_neg] using (S n).herr
  · intro n
    exact (lt_div_iff₀ (hpos n)).mpr (by simpa only [one_mul] using (S n).hlt)
  · intro n
    rw [div_mul_cancel₀ _ (hpos n).ne']
    exact hfold n
  · intro n
    rw [div_mul_cancel₀ _ (hpos (n+1)).ne', hprev]
  · intro n m l hm hl
    rw [div_mul_cancel₀ _ (hpos n).ne']
    exact separation (S n).q (S n).p (S n).Q (S n).P (S n).sign α (S n).prev (e n)
      (hq n) (horder n) (S n).hsign (S n).hdet ((S n).hpos.trans (S n).hlt) (hpos n)
      (S n).hprev (S n).herr m l hm hl
  · apply Filter.tendsto_atTop.mpr
    intro z
    refine Filter.eventually_atTop.mpr ⟨z.toNat, fun n hn => ?_⟩
    have h : (z.toNat : ℤ) ≤ n := by exact_mod_cast hn
    have hz : z ≤ (z.toNat : ℤ) := by omega
    exact hz.trans (h.trans (hden n))

end SyracuseRotation

/-!
# Small forward returns

The positive-sign convergents already supply arbitrarily small positive
phases. The quotient argument identifies their wrapped positions in each
word without an equidistribution result.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- Positive signed convergents give arbitrarily small positive fractional parts. -/
private theorem phase_witness {D : ℕ} (f : Series D) (ε : ℝ) (he : 0 < ε) :
    ∃ q m : ℕ, 0 < (q : ℝ)*f.α-m ∧ (q : ℝ)*f.α-m < min 1 ε := by
  have hlo : 0 ≤ f.α := ge_of_tendsto f.hα
    (Eventually.of_forall fun i => (f.C i).frac_nonneg _)
  have hhi : f.α ≤ 1 := le_of_tendsto f.hα (Eventually.of_forall fun i =>
    ((f.C i).frac_le.mpr (f.ht i).2.le).trans_eq (f.C i).frac_period)
  have hzero := f.hirr 1 0 one_ne_zero
  have hone := f.hirr 1 1 one_ne_zero
  norm_num at hzero hone
  obtain ⟨T⟩ := exists_returns f.α (lt_of_le_of_ne hlo (Ne.symm hzero)) (lt_of_le_of_ne hhi hone) f.hirr
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp T.hzero).2 (min 1 ε) (lt_min zero_lt_one he))
  obtain ⟨j, hj, hs⟩ : ∃ j : ℕ, n ≤ j ∧ T.s j = 1 := by
    rcases T.hs n with h | h
    · exact ⟨n, le_rfl, h⟩
    · exact ⟨n+1, Nat.le_succ _, by rw [T.hflip, h, neg_neg]⟩
  have heq := T.heq j
  rw [hs, Int.cast_one, one_mul] at heq
  have hp : 0 ≤ T.p j := by
    by_contra! hn'
    have hneg : (T.p j : ℝ) ≤ -1 := by exact_mod_cast (show T.p j ≤ -1 by omega)
    have hm := mul_nonneg (by exact_mod_cast (T.hq j).le : 0 ≤ (T.q j : ℝ)) hlo
    linarith only [hneg, hm, heq, (hn j hj).trans_le (min_le_left _ _)]
  have hq : ((T.q j).toNat : ℝ) = (T.q j : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (T.hq j).le]
  have hp' : ((T.p j).toNat : ℝ) = (T.p j : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp]
  refine ⟨(T.q j).toNat, (T.p j).toNat, ?_, ?_⟩ <;> rw [hq, hp', heq]
  · exact T.he j
  · exact hn j hj

/-- Constant powers realize arbitrarily small strictly positive limiting phases. -/
theorem small_translate {D : ℕ} (f : Series D) (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℕ, ∃ x : ℝ, 0 < x ∧ x < ε ∧
      Tendsto (fun i => (f.C i).frac (f.pos q i)) along (nhds x) := by
  obtain ⟨q, m, hlo, hhi⟩ := phase_witness f ε he
  obtain ⟨n, _, hn⟩ := phase_power f q
  have hnlo : 0 ≤ (q : ℝ)*f.α-n := ge_of_tendsto hn
    (Eventually.of_forall fun i => (f.C i).frac_nonneg _)
  have hnhi : (q : ℝ)*f.α-n ≤ 1 := le_of_tendsto hn (Eventually.of_forall fun i =>
    ((f.C i).frac_le.mpr (Nat.mod_lt _ (f.C i).hp).le).trans_eq (f.C i).frac_period)
  have hn' : n < m+1 := by
    exact_mod_cast (show (n : ℝ) < (m : ℝ)+1 by
      linarith only [hnlo, hhi.trans_le (min_le_left _ _)])
  have hm' : m < n+1 := by
    exact_mod_cast (show (m : ℝ) < (n : ℝ)+1 by linarith only [hlo, hnhi])
  have heq : n = m := by omega
  rw [heq] at hn
  exact ⟨q, _, hlo, hhi.trans_le (min_le_right _ _), hn⟩

end SyracuseRigidity

/-!
# Arbitrarily small positive heights on fixed translates
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- The coarse row bound, with the actual number of rows before the cut. -/
private theorem initial_height (C : Cycle) (k : ℕ) : C.X k+C.K ≤ 2^(C.B+k) := by
  have h := (C.state_growth 0 k).trans (Nat.mul_le_mul_left (2^k) C.hlow)
  simpa only [Nat.zero_add, ← pow_add, Nat.add_comm k C.B] using h

/-- Before a cut smaller than the deletion threshold, the entire prefix is retained. -/
private theorem early_clock {D : ℕ} (f : Series D) (η : ℝ) (i k : ℕ)
    (hk : (f.C i).frac (f.C i).B + (f.C i).frac k + (f.C i).frac 2 < η) :
    f.prefix η i k = (f.C i).clock 0 k := by
  unfold Series.prefix Cycle.clock
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  let C := f.C i
  have he : C.e j ≤ C.B+j+2 := C.letter_cap j _ (initial_height C j)
  have hlt : C.frac (C.e j) < η := by
    calc
      C.frac (C.e j) ≤ C.frac (C.B+k+2) := C.frac_le.mpr (by omega)
      _ = C.frac C.B + C.frac k + C.frac 2 := by rw [C.frac_add, C.frac_add]
      _ < η := hk
  exact if_pos hlt

/-- At a cut within the initial short prefix, the state height has two clock bounds. -/
private theorem early_height {D : ℕ} (f : Series D) (η : ℝ) (i k : ℕ)
    (hk : (f.C i).frac (f.C i).B + (f.C i).frac k + (f.C i).frac 2 < η) :
    delta*(f.C i).frac k - (f.C i).frac (f.prefix η i k) ≤
      logHeight ((f.C i).X k) (f.C i).p := by
  let C := f.C i
  rw [early_clock f η i k hk]
  apply height_ge_clock
  calc
    3^k ≤ 3^k*C.X 0 := by
      have hx : 3^k*1 ≤ 3^k*C.X 0 := Nat.mul_le_mul_left (3^k) (C.hx 0)
      rw [Nat.mul_one] at hx
      exact hx
    _ ≤ 2^(C.clock 0 k)*C.X k := by simpa only [Nat.zero_add] using C.clock_lower 0 k

/-- A uniform retained clock below the growth rate produces small positive limiting heights. -/
theorem clock_height {D : ℕ} (f : Series D) (η b : ℝ) (hη : 0 < η) (hb : 0 < b)
    (hunif : ∀ y : ℕ → ℕ, (∀ᶠ i in along, y i ≤ (f.C i).p) →
      Tendsto (fun i => (f.C i).frac (f.prefix η i (y i)) -
        b * (f.C i).frac (y i)) along (nhds 0)) :
    b < delta ∧ ∀ ε : ℝ, 0 < ε → ∃ (q : ℕ) (h : ℝ), 0 < h ∧ h < ε ∧
      Tendsto (fun i => logHeight (f.value q i) (f.C i).p) along (nhds h) := by
  have hδ := strict_clock_slope f η b hunif
  refine ⟨hδ, ?_⟩
  intro ε hε
  obtain ⟨q, θ, hθ, hq, hphase⟩ := small_translate f (min ε (min η b))
    (lt_min hε (lt_min hη hb))
  have hpos (i : ℕ) : f.pos q i ≤ (f.C i).p := (Nat.mod_lt _ (f.C i).hp).le
  have hsmall : ∀ᶠ i in along, (f.C i).frac (f.C i).B + (f.C i).frac (f.pos q i) +
      (f.C i).frac 2 < η := by
    have ht : Tendsto (fun i => (f.C i).frac (f.C i).B + (f.C i).frac (f.pos q i) +
        (f.C i).frac 2) along (nhds θ) := by
      simpa only [zero_add, add_zero] using (f.hB.add hphase).add (f.constant_frac 2)
    exact (tendsto_order.mp ht).2 η ((lt_min_iff.mp (lt_min_iff.mp hq).2).1)
  have hclock : Tendsto (fun i => (f.C i).frac (f.prefix η i (f.pos q i)))
      along (nhds (b*θ)) := by
    have h := (hunif (f.pos q) (Eventually.of_forall hpos)).add (hphase.const_mul b)
    simpa only [sub_add_cancel, zero_add] using h
  have hup (i : ℕ) : logHeight (f.value q i) (f.C i).p ≤
      (f.C i).frac (f.C i).B + (f.C i).frac (f.pos q i) := by
    rw [← Cycle.frac_add]
    exact (height_le_iff (f.C i) _ _ ((f.C i).hx _)).mpr
      ((Nat.le_add_right _ _).trans (initial_height (f.C i) (f.pos q i)))
  have hbdd : ∀ᶠ i in along, 0 ≤ logHeight (f.value q i) (f.C i).p ∧
      logHeight (f.value q i) (f.C i).p ≤ 2 := by
    filter_upwards [(tendsto_order.mp f.hB).2 1 zero_lt_one] with i hBi
    have hp : (0 : ℝ) < (f.C i).p := by exact_mod_cast (f.C i).hp
    have hx : (1:ℝ) ≤ f.value q i := by exact_mod_cast (f.C i).hx (f.pos q i)
    have hk : (f.C i).frac (f.pos q i) ≤ 1 :=
      ((f.C i).frac_le.mpr (hpos i)).trans_eq (f.C i).frac_period
    exact ⟨div_nonneg (div_nonneg (Real.log_nonneg hx) log_two_pos.le) hp.le,
      (hup i).trans (by linarith only [hBi, hk])⟩
  obtain ⟨h, _, hh⟩ := along_limit _ 0 2 hbdd
  have hright : h ≤ θ := by
    apply le_of_tendsto_of_tendsto hh _ (Eventually.of_forall hup)
    simpa only [zero_add] using f.hB.add hphase
  have hleft : delta*θ - b*θ ≤ h := by
    exact le_of_tendsto_of_tendsto ((hphase.const_mul delta).sub hclock) hh
      (hsmall.mono (fun i hi => early_height f η i (f.pos q i) hi))
  exact ⟨q, h, lt_of_lt_of_le (by rw [← sub_mul]; exact mul_pos (sub_pos.mpr hδ) hθ) hleft,
    hright.trans_lt (lt_min_iff.mp hq).1, hh⟩

end SyracuseRigidity

/-!
# Corrected window estimates

Each change of a window sum is paid for by one disagreement of the
uncorrected letters. Averaging the windows and partitioning a prefix
into complete windows and one remainder gives a uniform bound.
-/

set_option autoImplicit false

namespace SyracuseRigidity.Series

open SyracuseRotation

variable {D : ℕ} (f : Series D)


/-- Consecutive window sums differ by the entering and departing terms. -/
private theorem window_step (g : ℕ → ℕ) (s L : ℕ) :
    (∑ j ∈ Finset.range L, g (s+1+j)) + g s =
      (∑ j ∈ Finset.range L, g (s+j)) + g (s+L) := by
  rw [← Finset.sum_range_succ (fun j => g (s+j))]
  rw [Finset.sum_range_succ']
  simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]

/-- Translating all positions of a period preserves the sum. -/
private theorem lap_sum (g : ℕ → ℕ) (p : ℕ) (hp : ∀ j, g (j+p) = g j) (s : ℕ) :
    (∑ j ∈ Finset.range p, g (j+s)) = ∑ j ∈ Finset.range p, g j := by
  induction s with
  | zero => simp only [Nat.add_zero]
  | succ s ih =>
    have h := window_step g s p
    rw [hp] at h
    have hs := Nat.add_right_cancel h
    calc
      _ = ∑ j ∈ Finset.range p, g (s+1+j) :=
        Finset.sum_congr rfl (fun j _ => congrArg g (Nat.add_comm j (s+1)))
      _ = ∑ j ∈ Finset.range p, g (s+j) := hs
      _ = _ := by simpa only [Nat.add_comm s] using ih

/-- Each length-`L` window differs from the lap average by its disagreement budget. -/
theorem window_average (η : ℝ) (i L M : ℕ) (hM : ∀ j, f.trim η i j ≤ M)
    (s : ℕ) (hs : s ≤ (f.C i).p) :
    let C := f.C i
    let H := f.prefix η i C.p
    let W := ∑ j ∈ Finset.range L, f.trim η i (s+j)
    let K := C.d L * M
    C.p*W ≤ L*H+C.p*K ∧ L*H ≤ C.p*W+C.p*K := by
  classical
  let C := f.C i
  let g := f.trim η i
  let W (s : ℕ) := ∑ j ∈ Finset.range L, g (s+j)
  let A (n : ℕ) := ∑ j ∈ Finset.range n, if j ∈ C.changes L then M else 0
  let H := f.prefix η i C.p
  let K := C.d L*M
  have hstep (u : ℕ) (hu : u < C.p) :
      W (u+1)+A u ≤ W u+A (u+1) ∧ W u+A u ≤ W (u+1)+A (u+1) := by
    have hW : W (u+1) + g u = W u + g (u+L) := window_step g u L
    have hA : A (u+1) = A u + (if u ∈ C.changes L then M else 0) := Finset.sum_range_succ _ _
    rw [hA]
    by_cases he : C.e u = C.e (u+L)
    · have hn : u ∉ C.changes L := by simp [Cycle.changes, he]
      have hg : g u = g (u+L) := by
        change (f.C i).e u = (f.C i).e (u+L) at he
        simp only [g, trim, he]
      rw [if_neg hn]
      omega
    · have hy : u ∈ C.changes L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, he⟩
      have hleft : g u ≤ M := hM u
      have hright : g (u+L) ≤ M := hM (u+L)
      rw [if_pos hy]
      omega
  have hsegment (a b : ℕ) (hab : a ≤ b) (hb : b ≤ C.p) :
      W b+A a ≤ W a+A b ∧ W a+A a ≤ W b+A b := by
    induction b with
    | zero =>
      rw [Nat.eq_zero_of_le_zero hab]
      exact ⟨le_rfl, le_rfl⟩
    | succ b ih =>
      by_cases he : a = b+1
      · rw [he]
        exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨hleft, hright⟩ := ih (by omega) (by omega)
        obtain ⟨hstep₁, hstep₂⟩ := hstep b (by omega)
        exact ⟨by omega, by omega⟩
  have hAP : A C.p = K := by
    have hfilter : (Finset.range C.p).filter (fun j => j ∈ C.changes L) = C.changes L := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hj => ⟨(Finset.mem_filter.mp hj).1, hj⟩⟩
    simp only [A, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
      K, Cycle.d]
  have hA (a : ℕ) (ha : a ≤ C.p) : A a ≤ K := by
    rw [← hAP]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr ha) (fun _ _ _ => Nat.zero_le _)
  have hnear (x y : ℕ) (hx : x ≤ C.p) (hy : y ≤ C.p) : W x ≤ W y+K := by
    rcases le_total x y with h | h
    · have hseg := (hsegment x y h hy).2
      have hb := hA y hy
      omega
    · have hseg := (hsegment y x h hx).1
      have hb := hA x hx
      omega
  have hsum : (∑ x ∈ Finset.range C.p, W x) = L*H := by
    unfold W
    rw [Finset.sum_comm]
    have hper (j : ℕ) : g (j+C.p) = g j := f.trim_period η i j
    simp only [lap_sum g C.p hper, H, «prefix», g, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_id]
  have hlarge := Finset.sum_le_sum (s := Finset.range C.p)
    (f := fun _ => W s) (g := fun x => W x+K)
    (fun x hx => hnear s x hs (Finset.mem_range.mp hx).le)
  have hsmall := Finset.sum_le_sum (s := Finset.range C.p)
    (f := W) (g := fun _ => W s+K)
    (fun x hx => hnear x s (Finset.mem_range.mp hx).le hs)
  rw [Finset.sum_add_distrib, hsum] at hlarge
  rw [hsum] at hsmall
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, Nat.mul_add] at hlarge hsmall
  exact ⟨hlarge, hsmall⟩

/-- The remainder costs at most another full window and a fraction of the lap clock. -/
theorem prefix_error (η : ℝ) (i L M y : ℕ) (hL : 0 < L)
    (hM : ∀ j, f.trim η i j ≤ M) (hy : y ≤ (f.C i).p) :
    let C := f.C i
    let H := f.prefix η i C.p
    let K := C.d L*M
    |C.frac (f.prefix η i y) - C.frac H * C.frac y| ≤
      ↑(y/L+1)*C.frac K + C.frac L * C.frac H := by
  let C := f.C i
  let g := f.trim η i
  let S (n : ℕ) := f.prefix η i n
  let H := S C.p
  let K := C.d L*M
  let W (s l : ℕ) := ∑ j ∈ Finset.range l, g (s+j)
  have hwindow (s : ℕ) (hs : s ≤ C.p) :
      C.p*W s L ≤ L*H+C.p*K ∧ L*H ≤ C.p*W s L+C.p*K :=
    f.window_average η i L M hM s hs
  have hsplit (s l : ℕ) : S (s+l) = S s+W s l := by
    unfold S «prefix» W
    rw [Finset.sum_range_add]
  have hfull (q : ℕ) (hq : q*L ≤ C.p) :
      C.p*S (q*L) ≤ (q*L)*H+q*(C.p*K) ∧ (q*L)*H ≤ C.p*S (q*L)+q*(C.p*K) := by
    induction q with
    | zero => simp [S, «prefix»]
    | succ q ih =>
      rw [Nat.succ_mul] at hq ⊢
      have hstart : q*L ≤ C.p := by omega
      obtain ⟨h₁, h₂⟩ := ih hstart
      obtain ⟨h₃, h₄⟩ := hwindow (q*L) hstart
      rw [hsplit, Nat.mul_add, Nat.add_mul, Nat.succ_mul]
      exact ⟨by omega, by omega⟩
  let q := y/L
  let r := y%L
  have hyq : y = q*L+r := by
    dsimp only [q, r]
    rw [Nat.add_comm, Nat.mul_comm (y/L) L, Nat.mod_add_div]
  have hr : r ≤ L := (Nat.mod_lt y hL).le
  change y ≤ C.p at hy
  have hs : q*L ≤ C.p := by omega
  obtain ⟨h₁, h₂⟩ := hfull q hs
  have hrW : W (q*L) r ≤ W (q*L) L :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hr) (fun _ _ _ => Nat.zero_le _)
  have h₃ : C.p*W (q*L) r ≤ L*H+C.p*K :=
    (Nat.mul_le_mul_left _ hrW).trans (hwindow (q*L) hs).1
  have h₄ : r*H ≤ L*H := Nat.mul_le_mul_right _ hr
  have hsY : C.p*S y = C.p*S (q*L)+C.p*W (q*L) r := by
    conv_lhs => rw [hyq, hsplit, Nat.mul_add]
  have hmY : y*H = (q*L)*H+r*H := by
    conv_lhs => rw [hyq, Nat.add_mul]
  have hupper : C.p*S y ≤ y*H+(q+1)*(C.p*K)+L*H := by
    rw [hsY, hmY, Nat.add_mul, Nat.one_mul]
    omega
  have hlower : y*H ≤ C.p*S y+(q+1)*(C.p*K)+L*H := by
    rw [hsY, hmY, Nat.add_mul, Nat.one_mul]
    omega
  change |C.frac (S y)-C.frac H*C.frac y| ≤ ↑(q+1)*C.frac K+C.frac L*C.frac H
  rw [abs_le]
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.hp
  have hn : (C.p : ℝ) ≠ 0 := hp.ne'
  have hreal₁ : (C.p : ℝ)*(S y : ℝ) ≤ y*(H : ℝ)+(q+1)*((C.p : ℝ)*K)+L*(H : ℝ) := by
    exact_mod_cast hupper
  have hreal₂ : (y : ℝ)*(H : ℝ) ≤ C.p*(S y : ℝ)+(q+1)*((C.p : ℝ)*K)+L*(H : ℝ) := by
    exact_mod_cast hlower
  unfold Cycle.frac
  constructor
  · apply (mul_le_mul_iff_right₀ (mul_pos hp hp)).mp
    field_simp [hn]
    push_cast
    nlinarith only [hreal₂]
  · apply (mul_le_mul_iff_right₀ (mul_pos hp hp)).mp
    field_simp [hn]
    push_cast
    nlinarith only [hreal₁]

end SyracuseRigidity.Series

/-!
# Uniform corrected clock slopes

A short translated residue bounds every prefix through complete
windows of that length and a single remainder. Its disagreement
budget stays bounded as the periods grow.
-/

set_option autoImplicit false

namespace SyracuseRigidity.Series

open Filter SyracuseRotation

variable {D : ℕ} (f : Series D)

/-- A lap contains a retained letter of maximum size. -/
private theorem maximum_retained (η : ℝ) (i : ℕ) :
    ∃ M : ℕ, (∀ j, f.trim η i j ≤ M) ∧ ∃ j, f.trim η i j = M := by
  let C := f.C i
  let S := (Finset.range C.p).image (f.trim η i)
  have hS : S.Nonempty := by
    refine ⟨f.trim η i 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr C.hp, rfl⟩⟩
  refine ⟨S.max' hS, ?_, ?_⟩
  · intro j
    rw [← f.trim_mod η i j]
    exact S.le_max' _ (Finset.mem_image.mpr ⟨j%C.p, Finset.mem_range.mpr (Nat.mod_lt _ C.hp), rfl⟩)
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.max'_mem hS)
    exact ⟨j, hj⟩

/-- Normalized full retained clocks have a uniformly bounded limit. -/
theorem lap_slope (η : ℝ) (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun i => (f.C i).frac (f.prefix η i (f.C i).p)) along (nhds b) := by
  obtain ⟨b, _, hb⟩ := along_limit (fun i => (f.C i).frac (f.prefix η i (f.C i).p)) 0 (6*D) (by
    filter_upwards [f.clock_budget] with i hi
    let C := f.C i
    refine ⟨C.frac_nonneg _, ?_⟩
    have h := C.frac_le.mpr ((f.prefix_le_clock η i C.p).trans hi)
    rwa [C.frac_mul, C.frac_period, mul_one, Nat.cast_mul, Nat.cast_ofNat] at h)
  obtain ⟨M, hM⟩ := f.removed_bound η hη
  have hle : ∀ᶠ i in along, (1 : ℝ) ≤
      (f.C i).frac (f.prefix η i (f.C i).p) + (f.C i).frac M := by
    filter_upwards [hM] with i hi
    let C := f.C i
    have h := C.frac_le.mpr ((f.prefix_baseline η i).trans (Nat.add_le_add_left hi _))
    rwa [C.frac_period, C.frac_add] at h
  have hlower := le_of_tendsto_of_tendsto tendsto_const_nhds (hb.add (f.constant_frac M)) hle
  exact ⟨b, zero_lt_one.trans_le (by simpa only [add_zero] using hlower), hb⟩

/-- Moving prefixes approach the line through the retained lap average. -/
theorem prefix_near_average (η : ℝ)
    (hcut : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in along, ∀ j, (f.C i).frac (f.trim η i j) < ε)
    (y : ℕ → ℕ) (hy : ∀ᶠ i in along, y i ≤ (f.C i).p) :
    Tendsto (fun i => (f.C i).frac (f.prefix η i (y i)) -
      (f.C i).frac (f.prefix η i (f.C i).p) * (f.C i).frac (y i)) along (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U : ℝ := 6*(D : ℝ)+1
  have hU : 0 < U := by dsimp only [U]; positivity
  have hhalf : 0 < ε/(2*U) := by positivity
  obtain ⟨q, θ, hθ, hsmall, hL⟩ := small_translate f (ε/(2*U)) hhalf
  obtain ⟨N, hN⟩ := exists_nat_gt (2/θ)
  have hNpos : (0 : ℝ) < N := (by positivity : 0 < 2/θ).trans hN
  have hNθ := (div_lt_iff₀ hθ).mp hN
  let V : ℝ := (N : ℝ)*((q*D : ℕ)+1)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hbudget : 0 < ε/(2*V) := by positivity
  have hLlow := (tendsto_order.mp hL).1 (θ/2) (half_lt_self hθ)
  have hLhigh := (tendsto_order.mp hL).2 (ε/(2*U)) hsmall
  filter_upwards [hy, f.clock_budget, hLlow, hLhigh, hcut _ hbudget] with i hi hclock hlo hhi htrim
  let C := f.C i
  let L := f.pos q i
  let H := f.prefix η i C.p
  obtain ⟨M, hM, z, hz⟩ := f.maximum_retained η i
  let K := C.d L*M
  have hMsmall : C.frac M < ε/(2*V) := by rw [← hz]; exact htrim z
  have hp : 0 < (C.p : ℝ) := by exact_mod_cast C.hp
  have hLpos : 0 < L := by
    apply C.frac_lt.mp
    simpa only [Cycle.frac, Nat.cast_zero, zero_div] using
      ((by positivity : 0 < θ/2).trans hlo)
  have hNfrac : 1 < (N : ℝ)*C.frac L := by
    have hA : 1 < (N : ℝ)*(θ/2) := by linarith only [hNθ]
    exact hA.trans (mul_lt_mul_of_pos_left hlo hNpos)
  have hNreal : (C.p : ℝ) < (N : ℝ)*(L : ℝ) := by
    rw [Cycle.frac, ← mul_div_assoc] at hNfrac
    simpa only [one_mul] using (lt_div_iff₀ hp).mp hNfrac
  have hNnat : C.p < N*L := by exact_mod_cast hNreal
  have hdiv : y i/L+1 ≤ N := (Nat.div_lt_iff_lt_mul hLpos).mpr (hi.trans_lt hNnat)
  have hcount : C.d L ≤ q*D :=
    (C.distance_mul (f.t i) q).trans (Nat.mul_le_mul_left q (f.hcount i))
  have hK : C.frac K ≤ ((q*D : ℕ) : ℝ)*C.frac M := by
    rw [show K = C.d L*M from rfl, C.frac_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (C.frac_nonneg _)
  have hH : C.frac H ≤ U := by
    have hc := C.frac_le.mpr ((f.prefix_le_clock η i C.p).trans hclock)
    rw [C.frac_mul, C.frac_period, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hc
    exact hc.trans (le_add_of_nonneg_right zero_le_one)
  have hterm₁ : (↑(y i/L+1) : ℝ)*C.frac K < ε/2 := by
    calc
      _ ≤ (N : ℝ)*C.frac K := mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv) (C.frac_nonneg _)
      _ ≤ (N : ℝ)*(((q*D : ℕ) : ℝ)*C.frac M) := mul_le_mul_of_nonneg_left hK hNpos.le
      _ ≤ V*C.frac M := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (C.frac_nonneg _)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hNpos.le
      _ < V*(ε/(2*V)) := mul_lt_mul_of_pos_left hMsmall hV
      _ = ε/2 := by field_simp
  have hterm₂ : C.frac L*C.frac H < ε/2 := by
    calc
      _ ≤ C.frac L*U := mul_le_mul_of_nonneg_left hH (C.frac_nonneg _)
      _ < (ε/(2*U))*U := mul_lt_mul_of_pos_right hhi hU
      _ = ε/2 := by field_simp
  have h := (f.prefix_error η i L M (y i) hLpos hM hi).trans_lt (add_lt_add hterm₁ hterm₂)
  rw [add_halves] at h
  simpa only [Real.dist_eq, sub_zero] using h

/-- Convergence at the lap endpoint and uniform window control give the common slope. -/
theorem uniform_clock (η b : ℝ)
    (hcut : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in along, ∀ j, (f.C i).frac (f.trim η i j) < ε)
    (hb : Tendsto (fun i => (f.C i).frac (f.prefix η i (f.C i).p)) along (nhds b))
    (y : ℕ → ℕ) (hy : ∀ᶠ i in along, y i ≤ (f.C i).p) :
    Tendsto (fun i => (f.C i).frac (f.prefix η i (y i)) - b*(f.C i).frac (y i))
      along (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₂ := half_pos hε
  have hnear := Metric.tendsto_nhds.mp (f.prefix_near_average η hcut y hy) _ hε₂
  have hslope := Metric.tendsto_nhds.mp hb _ hε₂
  filter_upwards [hy, hnear, hslope] with i hi hn hs
  let C := f.C i
  let A := C.frac (f.prefix η i (y i))
  let B := C.frac (f.prefix η i C.p)
  let Y := C.frac (y i)
  have hY : Y ≤ 1 := (C.frac_le.mpr hi).trans_eq C.frac_period
  have h₁ : |A-B*Y| < ε/2 := by simpa only [Real.dist_eq, sub_zero] using hn
  have h₂ : |B-b| < ε/2 := by simpa only [Real.dist_eq] using hs
  have h₃ : |(B-b)*Y| ≤ |B-b| := by
    rw [abs_mul, abs_of_nonneg (C.frac_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) hY
  rw [Real.dist_eq, sub_zero]
  change |A-b*Y| < ε
  calc
    _ = |(A-B*Y)+(B-b)*Y| := by congr 1; ring
    _ ≤ |A-B*Y| + |(B-b)*Y| := abs_add_le _ _
    _ < ε := by simpa only [add_halves] using add_lt_add h₁ (h₃.trans_lt h₂)

end SyracuseRigidity.Series

/-!
# Regularity of corrected clocks
-/

set_option autoImplicit false

namespace SyracuseRigidity

/-- Every irrational limiting comparison has a regular corrected clock. -/
theorem regular_exists {D : ℕ} (f : Series D) : ∃ η b : ℝ, Regular f η b := by
  obtain ⟨η, hη, hcut⟩ := f.cutoff_exists
  obtain ⟨b, hb, hlap⟩ := f.lap_slope η hη
  have hunif := f.uniform_clock η b hcut hlap
  obtain ⟨hδ, hsmall⟩ := clock_height f η b hη hb hunif
  exact ⟨η, b, ⟨hη, hb, hδ, f.removed_bound η hη, hunif, hsmall⟩⟩

end SyracuseRigidity

/-!
# Ordinary logarithmic rates on the comparison sequence

All rates are binary, normalized by the period. A strict inequality
of rates implies that the smaller positive sequence is negligible
after division by the larger one.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- A family together with a choice of its regular clock. -/
structure Profile where
  /-- Bound on the number of changes. -/
  D : ℕ
  /-- The underlying family of laps. -/
  f : Series D
  /-- Threshold for removed letters. -/
  η : ℝ
  /-- Corrected clock slope. -/
  b : ℝ
  /-- Estimates for the corrected clock. -/
  h : Regular f η b

namespace Profile

/-- Real growth per unit of displacement. -/
def a (F : Profile) : ℝ := delta - F.b

/-- Strict positive growth after correction. -/
theorem apos (F : Profile) : 0 < F.a := sub_pos.mpr F.h.hδ

/-- The period as a positive real scale. -/
def scale (F : Profile) (i : ℕ) : ℝ := ((F.f.C i).p : ℝ) * Real.log 2

/-- Positivity of the scale permits comparison of normalized values. -/
theorem scale_pos (F : Profile) (i : ℕ) : 0 < F.scale i :=
  mul_pos (Nat.cast_pos.mpr (F.f.C i).hp) (Real.log_pos (by norm_num))

/-- Divergence of the real logarithmic scale. -/
theorem scale_top (F : Profile) : Tendsto F.scale along atTop :=
  (tendsto_natCast_atTop_atTop.comp F.f.hp).atTop_mul_const (Real.log_pos (by norm_num))

/-- A positive rational sequence has the specified binary log-height per row. -/
def Rate (F : Profile) (x : ℕ → ℚ) (h : ℝ) : Prop :=
  Tendsto (fun i => Real.log (x i : ℝ) / F.scale i) along (nhds h)

/-- Natural sequences with a limiting log-height have the same rate as rational sequences. -/
theorem rate_nat (F : Profile) {x : ℕ → ℕ} {h : ℝ}
    (hx : Tendsto (fun i => logHeight (x i) (F.f.C i).p) along (nhds h)) :
    F.Rate (fun i => (x i : ℚ)) h := by
  unfold Rate
  apply hx.congr'
  exact Eventually.of_forall fun i => by simp only [logHeight, scale, Rat.cast_natCast,
    div_div, mul_comm]

variable {F : Profile} {x y : ℕ → ℚ} {h k : ℝ}

/-- Rates add on products of positive rational sequences. -/
theorem Rate.mul (hx : F.Rate x h) (hy : F.Rate y k)
    (hxp : ∀ i, 0 < x i) (hyp : ∀ i, 0 < y i) :
    F.Rate (fun i => x i * y i) (h+k) := by
  unfold Rate at *
  apply (hx.add hy).congr'
  refine Eventually.of_forall fun i => ?_
  have hu : (x i : ℝ) ≠ 0 := by exact_mod_cast (hxp i).ne'
  have hv : (y i : ℝ) ≠ 0 := by exact_mod_cast (hyp i).ne'
  simp only [Rat.cast_mul, Real.log_mul hu hv, add_div]

/-- A strict rate difference gives a vanishing ordinary ratio. -/
theorem Rate.negligible (hx : F.Rate x h) (hy : F.Rate y k)
    (hxp : ∀ i, 0 < x i) (hyp : ∀ i, 0 < y i) (hl : h < k) :
    Tendsto (fun i => (x i : ℝ) / (y i : ℝ)) along (nhds 0) := by
  unfold Rate at hx hy
  have ht := (hx.sub hy).neg
  have hp : 0 < -(h-k) := by linarith
  have hb := tendsto_neg_atBot_iff.mpr (ht.pos_mul_atTop hp F.scale_top)
  apply (Real.tendsto_exp_atBot.comp hb).congr'
  refine Eventually.of_forall fun i => ?_
  have hu : 0 < (x i : ℝ) := by exact_mod_cast hxp i
  have hv : 0 < (y i : ℝ) := by exact_mod_cast hyp i
  simp only [Function.comp_apply, neg_mul, neg_neg, ← sub_div,
    div_mul_cancel₀ _ (F.scale_pos i).ne', ← Real.log_div hu.ne' hv.ne',
    Real.exp_log (div_pos hu hv)]

end Profile

end

end SyracuseRigidity

/-!
# Monomials in the translation multipliers

The exact ternary exponent is an integral combination of the lag
and period on the filter. Its limiting rate determines that of
the dyadic denominator.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- A product of positive ternary powers divided by dyadic powers. -/
structure Term (F : Profile) where
  /-- Ternary exponent. -/
  v : ℕ → ℕ
  /-- Dyadic exponent in the denominator. -/
  u : ℕ → ℕ
  /-- Coefficient of the lag. -/
  L : ℕ
  /-- Number of periods subtracted. -/
  K : ℕ
  /-- The numerator has the exact rotation exponent. -/
  hv : ∀ᶠ i in along, v i + K * (F.f.C i).p = L * F.f.t i
  /-- The denominator follows the corrected clock. -/
  hu : Tendsto (fun i => (F.f.C i).frac (u i)) along (nhds (F.b * (L * F.f.α - K)))

namespace Term

variable {F : Profile}

/-- Phase weight of a monomial. -/
def weight (x : Term F) : ℝ := x.L * F.f.α - x.K

/-- The rational value at one index. -/
def eval (x : Term F) (i : ℕ) : ℚ := (3 : ℚ)^x.v i / (2 : ℚ)^x.u i

/-- All monomials are positive. -/
theorem pos (x : Term F) (i : ℕ) : 0 < x.eval i := by unfold eval; positivity

/-- The translated monomial at a fixed power of the lag. -/
theorem translate (F : Profile) (q : ℕ) :
    ∃ x : Term F, ∀ i, x.eval i =
      (3 : ℚ)^F.f.pos q i / (2 : ℚ)^F.f.prefix F.η i (F.f.pos q i) := by
  obtain ⟨m, hm, ht⟩ := phase_power F.f q
  have hu := F.h.hunif (F.f.pos q)
    (Eventually.of_forall fun i => (Nat.mod_lt _ (F.f.C i).hp).le)
  have hb := hu.add (ht.const_mul F.b)
  simp only [zero_add, sub_add_cancel] at hb
  exact ⟨⟨F.f.pos q, fun i => F.f.prefix F.η i (F.f.pos q i), q, m, hm, hb⟩, fun _ => rfl⟩

/-- The empty product of multipliers. -/
def unit (F : Profile) : Term F where
  v := fun _ => 0
  u := fun _ => 0
  L := 0
  K := 0
  hv := Eventually.of_forall fun _ => by simp
  hu := by simp [Cycle.frac]

/-- The empty product has unit value. -/
theorem eval_unit (F : Profile) (i : ℕ) : (unit F).eval i = 1 := by simp [eval, unit]

/-- Products retain the exact coefficient data and the limiting slopes. -/
def prod (x y : Term F) : Term F where
  v i := x.v i + y.v i
  u i := x.u i + y.u i
  L := x.L + y.L
  K := x.K + y.K
  hv := by
    filter_upwards [x.hv, y.hv] with i hx hy
    rw [add_mul, add_mul]
    omega
  hu := by
    have ht := x.hu.add y.hu
    simp only [Cycle.frac_add, Nat.cast_add]
    convert ht using 2
    ring

/-- Evaluation commutes with multiplication. -/
theorem eval_prod (x y : Term F) (i : ℕ) : (x.prod y).eval i = x.eval i * y.eval i := by
  simp only [eval, prod, pow_add, div_mul_div_comm]

/-- Weight is additive. -/
theorem weight_prod (x y : Term F) : (x.prod y).weight = x.weight + y.weight := by
  simp only [weight, prod, Nat.cast_add]
  ring

/-- The normalized ternary exponent converges to the weight. -/
theorem ternary (x : Term F) :
    Tendsto (fun i => (F.f.C i).frac (x.v i)) along (nhds x.weight) := by
  apply ((F.f.hα.const_mul (x.L : ℝ)).sub_const (x.K : ℝ)).congr'
  filter_upwards [x.hv] with i hi
  have he := congrArg (F.f.C i).frac hi
  rw [Cycle.frac_add, Cycle.frac_mul, Cycle.frac_period, mul_one, Cycle.frac_mul] at he
  linarith only [he]

/-- Ordinary growth of a monomial at the indicated phase weight. -/
theorem rate (x : Term F) : F.Rate x.eval (F.a * x.weight) := by
  have hx : Tendsto (fun i => (F.f.C i).frac (x.u i)) along (nhds (F.b * x.weight)) := x.hu
  rw [Profile.a, sub_mul]
  apply ((x.ternary.const_mul delta).sub hx).congr'
  refine Eventually.of_forall fun i => ?_
  simp only [Cycle.frac, Profile.scale, delta, eval, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    Real.log_div (by positivity : (3 : ℝ)^x.v i ≠ 0) (by positivity : (2 : ℝ)^x.u i ≠ 0),
    Real.log_pow]
  have hp : ((F.f.C i).p : ℝ) ≠ 0 := by exact_mod_cast (F.f.C i).hp.ne'
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp

/-- Irrationality forces exact equality of ternary exponents on equal weights. -/
theorem same_ternary {x y : Term F} (he : x.weight = y.weight) :
    ∀ᶠ i in along, x.v i = y.v i := by
  unfold weight at he
  have hl : x.L = y.L := by
    by_contra hn
    apply F.f.hirr ((x.L : ℤ) - y.L) ((x.K : ℤ) - y.K) (by omega)
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, sub_mul]
    linarith only [he]
  rw [hl] at he
  have hk : x.K = y.K := by
    have hcast : (x.K : ℝ) = y.K := by linarith only [he]
    exact_mod_cast hcast
  filter_upwards [x.hv, y.hv] with i hx hy
  rw [hl, hk] at hx
  omega

end Term

end

end SyracuseRigidity

/-!
# Separation of distinct rotation monomials

The normalized rates distinguish unequal weights. At a tie, the
ordinary ratio is a power of two on the filter. The difference of
the dyadic exponents either stabilizes or tends to one of the two
infinities there.
-/

set_option autoImplicit false

namespace SyracuseRigidity.Term

open Filter SyracuseRotation

variable {F : Profile}

/-- Equality up to one positive rational, on the filter. -/
def Same (x y : Term F) : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∀ᶠ i in along, x.eval i = c * y.eval i

/-- Strict dominance of the second representative. -/
def Smaller (x y : Term F) : Prop :=
  Tendsto (fun i => (x.eval i : ℝ) / (y.eval i : ℝ)) along (nhds 0)

/-- Positivity of a real evaluation. -/
theorem real_pos (x : Term F) (i : ℕ) : 0 < (x.eval i : ℝ) := by exact_mod_cast x.pos i

/-- Proportionality is reflexive. -/
theorem same_self (x : Term F) : x.Same x :=
  ⟨1, one_pos, Eventually.of_forall fun _ => (one_mul _).symm⟩

/-- Proportionality respects reversal. -/
theorem Same.symm {x y : Term F} (h : x.Same y) : y.Same x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  filter_upwards [h] with i hi
  rw [hi, inv_mul_cancel_left₀ hc.ne']

/-- Proportionality is transitive. -/
theorem Same.trans {x y z : Term F} (h : x.Same y) (h' : y.Same z) : x.Same z := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨d, hd, hf⟩ := h'
  refine ⟨c*d, mul_pos hc hd, ?_⟩
  filter_upwards [he, hf] with i hi hj
  rw [hi, hj, mul_assoc]

/-- Proportionality is preserved by products. -/
theorem Same.prod {x y z w : Term F} (h : x.Same y) (h' : z.Same w) :
    (x.prod z).Same (y.prod w) := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨d, hd, hf⟩ := h'
  refine ⟨c*d, mul_pos hc hd, ?_⟩
  filter_upwards [he, hf] with i hi hj
  rw [eval_prod, eval_prod, hi, hj, mul_mul_mul_comm]

/-- Distinct exponential rates give strict dominance. -/
theorem smaller_weight {x y : Term F} (h : x.weight < y.weight) : x.Smaller y :=
  x.rate.negligible y.rate x.pos y.pos (mul_lt_mul_of_pos_left h F.apos)

/-- A strict ordinary ratio is incompatible with proportionality. -/
theorem Smaller.not_same {x y : Term F} (h : x.Smaller y) : ¬ x.Same y := by
  rintro ⟨c, hc, he⟩
  have ht : Tendsto (fun i => (x.eval i : ℝ) / (y.eval i : ℝ)) along (nhds (c : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with i hi
    rw [hi, Rat.cast_mul, mul_div_cancel_right₀ _ (y.real_pos i).ne']
  have hn : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  exact hn (tendsto_nhds_unique ht h)

/-- Equivalent representatives have equal weights. -/
theorem Same.weight_eq {x y : Term F} (h : x.Same y) : x.weight = y.weight :=
  le_antisymm (not_lt.mp (fun lt => (smaller_weight lt).not_same h.symm))
    (not_lt.mp (fun lt => (smaller_weight lt).not_same h))

/-- Strict dominance is transitive. -/
theorem Smaller.trans {x y z : Term F} (h : x.Smaller y) (h' : y.Smaller z) :
    x.Smaller z := by
  unfold Smaller at *
  have ht := h.mul h'
  rw [zero_mul] at ht
  apply ht.congr'
  refine Eventually.of_forall fun i => ?_
  exact div_mul_div_cancel₀ (y.real_pos i).ne'

/-- Strict dominance survives replacing both representatives. -/
theorem Smaller.congr {x y z w : Term F} (h : x.Smaller y)
    (hx : z.Same x) (hy : w.Same y) : z.Smaller w := by
  obtain ⟨c, _, he⟩ := hx
  obtain ⟨d, _, hf⟩ := hy
  unfold Smaller at *
  have ht := h.const_mul ((c : ℝ) / (d : ℝ))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [he, hf] with i hi hj
  rw [hi, hj, Rat.cast_mul, Rat.cast_mul, div_mul_div_comm]

/-- Multiplication by a common monomial leaves the ordinary ratio unchanged. -/
theorem Smaller.prod {x y : Term F} (h : x.Smaller y) (z : Term F) :
    (z.prod x).Smaller (z.prod y) := by
  unfold Smaller at *
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [eval_prod, Rat.cast_mul, mul_div_mul_left _ _ (z.real_pos i).ne']

/-- A nonnegative integer sequence is either unbounded along the filter or constant there. -/
private theorem integer_alternative (u : ℕ → ℕ) :
    Tendsto u along atTop ∨ ∃ n, ∀ᶠ i in along, u i = n := by
  by_cases hu : Tendsto u along atTop
  · exact Or.inl hu
  rw [tendsto_atTop] at hu
  push Not at hu
  obtain ⟨N, hN⟩ := hu
  have hb : ∀ᶠ i in along, u i < N := hN
  obtain ⟨n, hn⟩ := stable_choice (fun i (j : Fin N) => u i = j.val)
    (hb.mono fun i hi => ⟨⟨u i, hi⟩, rfl⟩)
  exact Or.inr ⟨n.val, hn⟩

/-- In one orientation of an equal-weight pair the ratio is a reciprocal dyadic power. -/
private theorem dyadic {x y : Term F} (he : x.weight = y.weight)
    (hle : ∀ᶠ i in along, y.u i ≤ x.u i) : x.Smaller y ∨ x.Same y := by
  let u := fun i => x.u i - y.u i
  have hv : ∀ᶠ i in along, x.eval i = (2 : ℚ)⁻¹ ^ (u i) * y.eval i := by
    filter_upwards [same_ternary he, hle] with i hi hj
    have hd : x.u i = u i + y.u i := (Nat.sub_add_cancel hj).symm
    simp only [eval, hi, hd, pow_add, inv_pow, div_eq_mul_inv, mul_inv]
    ring
  rcases integer_alternative u with hu | ⟨n, hn⟩
  · left
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).comp hu
    apply ht.congr'
    filter_upwards [hv] with i hi
    rw [hi, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
      mul_div_cancel_right₀ _ (y.real_pos i).ne']
    rfl
  · right
    refine ⟨(2 : ℚ)⁻¹ ^ n, by positivity, ?_⟩
    filter_upwards [hv, hn] with i hi hj
    rw [hi, hj]

/-- Distinct classes have a strict ordinary dominance order. -/
theorem separate (x y : Term F) : x.Smaller y ∨ x.Same y ∨ y.Smaller x := by
  rcases lt_trichotomy x.weight y.weight with hl | he | hg
  · exact Or.inl (smaller_weight hl)
  · by_cases h : ∀ᶠ i in along, y.u i ≤ x.u i
    · exact (dyadic he h).imp_right Or.inl
    · have h' := Ultrafilter.eventually_not.mpr h
      rcases dyadic he.symm (h'.mono fun _ hi => le_of_not_ge hi) with hs | hs
      · exact Or.inr (Or.inr hs)
      · exact Or.inr (Or.inl hs.symm)
  · exact Or.inr (Or.inr (smaller_weight hg))

end SyracuseRigidity.Term

/-!
# Monomial classes ordered by ordinary dominance

Proportional representatives are identified. A chosen representative
retains a pair of nonnegative exponents, with rational conversion
factors when taking products.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- Proportionality of monomials over the constant rationals. -/
def proportional (F : Profile) : Setoid (Term F) where
  r := Term.Same
  iseqv := ⟨Term.same_self, Term.Same.symm, Term.Same.trans⟩

/-- Rotation monomials modulo multiplication by positive constant rationals. -/
def Monomial (F : Profile) : Type := Quotient (proportional F)

namespace Monomial

variable {F : Profile}

/-- Class of a term. -/
def ofTerm (x : Term F) : Monomial F := Quotient.mk (proportional F) x

/-- One representative of each proportionality class. -/
def rep (m : Monomial F) : Term F := Quotient.out (s := proportional F) m

/-- Class equality is proportionality. -/
theorem eq_iff {x y : Term F} : ofTerm x = ofTerm y ↔ x.Same y :=
  ⟨Quotient.exact, @Quotient.sound _ (proportional F) x y⟩

/-- The chosen representative belongs to the class. -/
theorem of_rep (m : Monomial F) : ofTerm m.rep = m :=
  Quotient.out_eq (s := proportional F) m

/-- The chosen representative differs by a fixed rational factor. -/
theorem rep_same (x : Term F) : (ofTerm x).rep.Same x :=
  eq_iff.mp (of_rep _)

/-- The product is represented by the ordinary product of representatives. -/
instance instMul : Mul (Monomial F) := ⟨fun x y => ofTerm (x.rep.prod y.rep)⟩

/-- Product of the classes of any representatives. -/
theorem of_prod (x y : Term F) : ofTerm (x.prod y) = ofTerm x * ofTerm y :=
  eq_iff.mpr ((rep_same x).prod (rep_same y)).symm

/-- Equality of all values suffices to identify the classes. -/
private theorem of_equal {x y : Term F} (h : ∀ i, x.eval i = y.eval i) :
    ofTerm x = ofTerm y :=
  eq_iff.mpr ⟨1, one_pos, Eventually.of_forall fun i => by rw [one_mul, h]⟩

/-- Multiplication of classes is commutative with the empty product as identity. -/
instance instCommMonoid : CommMonoid (Monomial F) where
  one := ofTerm (Term.unit F)
  mul_assoc x y z := by
    rw [← of_rep x, ← of_rep y, ← of_rep z, ← of_prod, ← of_prod, ← of_prod, ← of_prod]
    exact of_equal fun i => by simp only [Term.eval_prod, mul_assoc]
  one_mul x := by
    change ofTerm (Term.unit F) * x = x
    rw [← of_rep x, ← of_prod]
    exact of_equal fun i => by rw [Term.eval_prod, Term.eval_unit, one_mul]
  mul_one x := by
    change x * ofTerm (Term.unit F) = x
    rw [← of_rep x, ← of_prod]
    exact of_equal fun i => by rw [Term.eval_prod, Term.eval_unit, mul_one]
  mul_comm x y := by
    change ofTerm (x.rep.prod y.rep) = ofTerm (y.rep.prod x.rep)
    exact of_equal fun i => by rw [Term.eval_prod, Term.eval_prod, mul_comm]

/-- The ordinary dominance relation is independent of the chosen representatives. -/
private def before (x y : Monomial F) : Prop := x.rep.Smaller y.rep

/-- Distinct classes are ordered by a vanishing ratio. -/
private theorem compare (x y : Monomial F) : before x y ∨ x = y ∨ before y x := by
  rcases x.rep.separate y.rep with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((of_rep x).symm.trans ((eq_iff.mpr h).trans (of_rep y))))
  · exact Or.inr (Or.inr h)

/-- Strict dominance defines a total order on the class set. -/
private instance instStrict : IsStrictTotalOrder (Monomial F) before where
  toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {x y} => compare x y
  irrefl x h := Term.Smaller.not_same h (x.rep.same_self)
  trans _ _ _ h k := Term.Smaller.trans h k

/-- The induced linear order on rotation monomials. -/
instance instLinearOrder : LinearOrder (Monomial F) := by
  classical
  exact linearOrderOfSTO before

/-- Strict order gives an ordinary vanishing ratio. -/
theorem dominated {x y : Monomial F} (h : x < y) : x.rep.Smaller y.rep := h

/-- Strict order is preserved under multiplication by any class. -/
theorem mul_lt (s : Monomial F) {x y : Monomial F} (h : x < y) : s*x < s*y :=
  ((dominated h).prod s.rep).congr (rep_same _) (rep_same _)

/-- Multiplication by a given class is injective. -/
theorem mul_inj (s : Monomial F) : Function.Injective (fun x => s*x) :=
  (show StrictMono (fun x => s*x) from fun _ _ h => mul_lt s h).injective

/-- Weight read from the chosen representative. -/
def w (m : Monomial F) : ℝ := m.rep.weight

/-- Multiplication adds the weights even when representatives are rescaled. -/
theorem w_mul (s x : Monomial F) : (s*x).w = s.w + x.w :=
  (rep_same (s.rep.prod x.rep)).weight_eq.trans (Term.weight_prod _ _)

/-- The weight is monotone for ordinary dominance. -/
theorem w_mono : Monotone (w (F := F)) := by
  intro x y h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  apply not_lt.mp
  intro hlt
  exact ((dominated h).trans (Term.smaller_weight hlt)).not_same (x.rep.same_self)

/-- Fixed positive rational conversion from a product to its chosen representative. -/
theorem product_factor (s x : Monomial F) :
    ∃ c : ℚ, 0 < c ∧ ∀ᶠ i in along,
      s.rep.eval i * x.rep.eval i = c * (s*x).rep.eval i := by
  obtain ⟨c, hc, he⟩ := (rep_same (s.rep.prod x.rep)).symm
  refine ⟨c, hc, ?_⟩
  filter_upwards [he] with i hi
  rw [← Term.eval_prod]
  exact hi

end Monomial

end

end SyracuseRigidity

/-!
# Relations on integer translates

Work with rational sequences up to equality on the comparison
filter. The coefficient ring is generated by constants and the
rotation monomials. Only the selected lower states are required
to be independent over this ring.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- Rational values modulo equality on the filter. -/
abbrev Value := Germ along ℚ

/-- The map taking a sequence to its germ. -/
def seq : (ℕ → ℚ) →+* Value := Germ.coeRingHom along

/-- Equality in the rational sequence ring. -/
theorem seq_eq {x y : ℕ → ℚ} : seq x = seq y ↔ ∀ᶠ i in along, x i = y i :=
  Germ.coe_eq

/-- Constant sequences in the comparison field. -/
def scalar (x : ℚ) : Value := seq fun _ => x

/-- A natural numerator sequence as a rational germ. -/
def state (x : ℕ → ℕ) : Value := seq fun i => (x i : ℚ)

/-- The coefficient ring generated by rational constants and all admissible terms. -/
def Profile.coeffs (F : Profile) : Subring Value :=
  Subring.closure (Set.range scalar ∪ Set.range (fun t : Term F => seq t.eval))

/-- Terms give elements of the coefficient ring. -/
theorem Term.mem {F : Profile} (t : Term F) : seq t.eval ∈ F.coeffs :=
  Subring.subset_closure (Or.inr ⟨t, rfl⟩)

/-- Rational constants give elements of the coefficient ring. -/
theorem scalar_mem (F : Profile) (x : ℚ) : scalar x ∈ F.coeffs :=
  Subring.subset_closure (Or.inl ⟨x, rfl⟩)

/-- One dependent family with positive separated heights and an independent lower part. -/
structure Relation (F : Profile) where
  /-- Finite set of lower labels. -/
  J : Type
  /-- Enumeration of the lower labels. -/
  [finite : Fintype J]
  /-- Equality of lower labels. -/
  [dec : DecidableEq J]
  /-- A right side is present. -/
  [ne : Nonempty J]
  /-- Numerators at the highest cut. -/
  X : ℕ → ℕ
  /-- Numerators at the remaining cuts. -/
  Y : J → ℕ → ℕ
  /-- Positive integers on the left. -/
  hx : ∀ i, 0 < X i
  /-- Positive integers on the right. -/
  hy : ∀ j i, 0 < Y j i
  /-- Height of the highest cut. -/
  H : ℝ
  /-- Heights of the other cuts. -/
  h : J → ℝ
  /-- Convergence on the left. -/
  limX : Tendsto (fun i => logHeight (X i) (F.f.C i).p) along (nhds H)
  /-- Convergence on the right. -/
  limY : ∀ j, Tendsto (fun i => logHeight (Y j i) (F.f.C i).p) along (nhds (h j))
  /-- Each lower height is positive. -/
  pos : ∀ j, 0 < h j
  /-- A gap larger than the total height cost after scaling. -/
  gap : ∀ j, F.a * (∑ k, h k) < F.b * (H - h j)
  /-- Left coefficient in the monomial ring. -/
  Q : F.coeffs
  /-- Right coefficients in the monomial ring. -/
  P : J → F.coeffs
  /-- The left coefficient is nonzero. -/
  q_ne : Q ≠ 0
  /-- Each right coefficient is nonzero. -/
  p_ne : ∀ j, P j ≠ 0
  /-- The exact relation in the field of rational germs. -/
  eqn : (Q : Value) * state X = ∑ j, (P j : Value) * state (Y j)
  /-- There is no relation on the lower cuts alone. -/
  indep : ∀ c : J → F.coeffs, (∑ j, (c j : Value) * state (Y j)) = 0 → ∀ j, c j = 0

attribute [instance] Relation.finite Relation.dec Relation.ne

end

end SyracuseRigidity

/-!
# A finite family of exact translation offsets

The corrected normalizer conjugates paired differences to constants
between breaks. The number of breaks is bounded by the original
changes, the translated deletions, and the translated seam.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- The translated cut in the same lap. -/
private def translate {D : ℕ} (f : Series D) (i x : ℕ) : ℕ :=
  (x+f.t i)%(f.C i).p

/-- The transitions where the paired difference or the normalizer can change. -/
private def breaks {D : ℕ} (f : Series D) (η : ℝ) (i : ℕ) : Finset ℕ :=
  (f.C i).changes (f.t i) ∪
    ((Finset.range (f.C i).p).filter fun x =>
      translate f i x ∈ insert ((f.C i).p-1) (f.removed η i))

/-- Translated deletions and the seam cost at most one break for each target. -/
private theorem breaks_card {D : ℕ} (f : Series D) (η : ℝ) (i : ℕ) :
    (breaks f η i).card ≤ D+(f.removed η i).card+1 := by
  let C := f.C i
  let T := insert (C.p-1) (f.removed η i)
  let S := (Finset.range C.p).filter fun x => translate f i x ∈ T
  have hmaps : Set.MapsTo (translate f i) (↑S) (↑T) := by
    intro x hx
    change x ∈ S at hx
    change translate f i x ∈ T
    exact (Finset.mem_filter.mp hx).2
  have hinj : Set.InjOn (translate f i) (↑S) := by
    intro x hx y hy h
    have hm : Nat.ModEq C.p (x+f.t i) (y+f.t i) := h
    have hh := Nat.ModEq.add_right_cancel' (f.t i) hm
    change x%C.p = y%C.p at hh
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] at hh
  have hs := Finset.card_le_card_of_injOn (translate f i) hmaps hinj
  calc
    (breaks f η i).card ≤ C.d (f.t i) + S.card := Finset.card_union_le _ _
    _ ≤ D + T.card := Nat.add_le_add (f.hcount i) hs
    _ ≤ _ := by
      have ht : T.card ≤ (f.removed η i).card+1 :=
        Finset.card_insert_le (s := f.removed η i) (C.p-1)
      omega

/-- The corrected clock normalizes the difference to a rational offset. -/
private def offset {D : ℕ} (f : Series D) (η : ℝ) (i x : ℕ) : ℚ :=
  let y := translate f i x
  (2:ℚ)^f.prefix η i y / (3:ℚ)^y * ((f.C i).X y - ((f.C i).X x : ℚ))

/-- On a transition without a break the normalized difference is unchanged. -/
private theorem offset_step {D : ℕ} (f : Series D) (η : ℝ) (i x : ℕ)
    (hx : x < (f.C i).p) (hb : x ∉ breaks f η i) :
    offset f η i x = offset f η i (x+1) := by
  let C := f.C i
  let y := translate f i x
  have hy : y < C.p := Nat.mod_lt _ C.hp
  have hletter : C.e x = C.e (x+f.t i) := by
    by_contra hn
    exact hb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hn⟩))
  have hel : C.e x = C.e y := hletter.trans (C.letter_mod _).symm
  have htarget : y ∉ insert (C.p-1) (f.removed η i) := by
    intro hh
    exact hb (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hh⟩))
  simp only [Finset.mem_insert, not_or] at htarget
  have hnext : translate f i (x+1) = y+1 := by
    have hm : Nat.ModEq C.p (x+f.t i) y := by
      change (x+f.t i)%C.p = ((x+f.t i)%C.p)%C.p
      rw [Nat.mod_mod]
    have hz := hm.add_right 1
    change (x+f.t i+1)%C.p = (y+1)%C.p at hz
    rw [Nat.mod_eq_of_lt (by omega : y+1 < C.p)] at hz
    change (x+1+f.t i)%C.p = y+1
    rwa [Nat.add_right_comm x 1 (f.t i)]
  have htrim : f.trim η i y = C.e y := by
    have hh : (C.frac (C.e y)) < η := by
      by_contra! hle
      exact htarget.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, hle⟩)
    exact if_pos hh
  have hprefix : f.prefix η i (y+1) = f.prefix η i y + C.e y := by
    unfold Series.prefix
    rw [Finset.sum_range_succ, htrim]
  have hrx : (2:ℚ)^C.e y * (C.X (x+1):ℚ) = 3*C.X x+C.K := by
    rw [← hel]
    exact_mod_cast C.row x
  have hry : (2:ℚ)^C.e y * (C.X (y+1):ℚ) = 3*C.X y+C.K := by
    exact_mod_cast C.row y
  have hdiff : (2:ℚ)^C.e y * ((C.X (y+1):ℚ)-C.X (x+1)) =
      3*((C.X y:ℚ)-C.X x) := by
    rw [mul_sub, hry, hrx]
    ring
  change (2:ℚ)^f.prefix η i y / (3:ℚ)^y * ((C.X y:ℚ)-C.X x) =
    (2:ℚ)^f.prefix η i (translate f i (x+1)) / (3:ℚ)^translate f i (x+1) *
      ((C.X (translate f i (x+1)):ℚ)-C.X (x+1))
  rw [hnext, hprefix, pow_add, pow_succ]
  rw [show (2:ℚ)^f.prefix η i y * (2:ℚ)^C.e y / ((3:ℚ)^y*3) *
      ((C.X (y+1):ℚ)-C.X (x+1)) =
      ((2:ℚ)^f.prefix η i y / ((3:ℚ)^y*3)) *
        ((2:ℚ)^C.e y*((C.X (y+1):ℚ)-C.X (x+1))) by ring, hdiff]
  field_simp

/-- Count the breaks strictly before a cut. -/
private def slot {D : ℕ} (f : Series D) (η : ℝ) (i x : ℕ) : ℕ :=
  ((breaks f η i).filter fun y => y < x).card

/-- A segment with no intervening break has constant offset. -/
private theorem offset_interval {D : ℕ} (f : Series D) (η : ℝ) (i a b : ℕ)
    (hab : a ≤ b) (hb : b < (f.C i).p)
    (h : ∀ x, a ≤ x → x < b → x ∉ breaks f η i) :
    offset f η i a = offset f η i b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (ih (by omega) (fun x hx hxb => h x hx (by omega))).trans
      (offset_step f η i b (by omega) (h b hab (by omega)))

/-- Equal break counts identify the same offset. -/
private theorem offset_slot {D : ℕ} (f : Series D) (η : ℝ) (i a b : ℕ)
    (ha : a < (f.C i).p) (hb : b < (f.C i).p) (hslot : slot f η i a = slot f η i b) :
    offset f η i a = offset f η i b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a hb ha hslot.symm (by omega)).symm
  have hsub : ((breaks f η i).filter fun x => x<a) ⊆
      ((breaks f η i).filter fun x => x<b) := by
    intro x hx
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hm, hn.trans_le hab⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hslot.ge
  apply offset_interval f η i a b hab hb
  intro x hax hxb hm
  have hmem : x ∈ ((breaks f η i).filter fun x => x<b) := Finset.mem_filter.mpr ⟨hm, hxb⟩
  rw [← heq] at hmem
  exact (not_lt_of_ge hax) (Finset.mem_filter.mp hmem).2

/-- All fixed translates have their successive differences in one finite family of normalizers. -/
theorem offsets {D : ℕ} (f : Series D) {η b : ℝ} (h : Regular f η b) :
    ∃ (R : ℕ) (Z : Fin R → ℕ → ℚ), ∀ q : ℕ, ∃ j : Fin R, ∀ᶠ i in along,
      (f.value (q+1) i : ℚ) - f.value q i =
        (3:ℚ)^f.pos (q+1) i / (2:ℚ)^f.prefix η i (f.pos (q+1) i) * Z j i := by
  classical
  obtain ⟨M, hM⟩ := h.hcut
  let R := D+M+2
  let Z (j : Fin R) (i : ℕ) : ℚ :=
    if hx : ∃ x < (f.C i).p, slot f η i x = (j : ℕ) then
      offset f η i (Classical.choose hx) else 0
  refine ⟨R, Z, ?_⟩
  intro q
  obtain ⟨j, hj⟩ := stable_choice
    (fun i (j : Fin R) => offset f η i (f.pos q i) = Z j i)
    (hM.mono fun i hi => by
      let x := f.pos q i
      have hx : x < (f.C i).p := Nat.mod_lt _ (f.C i).hp
      have hs := breaks_card f η i
      have hc : slot f η i x ≤ (breaks f η i).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      let j : Fin R := ⟨slot f η i x, by dsimp only [R]; omega⟩
      have he : ∃ y < (f.C i).p, slot f η i y = (j : ℕ) := ⟨x, hx, rfl⟩
      refine ⟨j, ?_⟩
      change offset f η i x = Z j i
      dsimp only [Z]
      rw [dif_pos he]
      obtain ⟨hy, hys⟩ := Classical.choose_spec he
      exact offset_slot f η i x (Classical.choose he) hx hy hys.symm)
  refine ⟨j, hj.mono fun i hi => ?_⟩
  have hstep : translate f i (f.pos q i) = f.pos (q+1) i := by
    unfold translate Series.pos
    rw [Nat.succ_mul, Nat.add_mod ((q*f.t i)%(f.C i).p), Nat.mod_mod, ← Nat.add_mod]
  rw [← hi]
  simp only [offset, hstep, Series.value]
  field_simp

end

end SyracuseRigidity

/-!
# Dependence of finite coordinate vectors over a domain
-/

set_option autoImplicit false

namespace SyracuseRigidity

/-- One more vector than coordinates gives a nonzero relation over the coefficient domain. -/
theorem coordinates_dependent {A : Type} [CommRing A] [IsDomain A]
    (n : ℕ) (v : Fin (n+1) → Fin n → A) :
    ∃ c : Fin (n+1) → A, (∃ j, c j ≠ 0) ∧ ∀ k, ∑ j, c j*v j k = 0 := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun k => k.elim0⟩
  | succ n ih =>
    have hp : ∃ (p : Fin (n+2)) (a : A), a ≠ 0 ∧ ∀ q, a*v q 0 = v q 0*v p 0 := by
      by_cases h : ∃ p, v p 0 ≠ 0
      · obtain ⟨p, hp⟩ := h
        exact ⟨p, _, hp, fun _ => mul_comm _ _⟩
      · have h (j) : v j 0 = 0 := not_ne_iff.mp (fun hn => h ⟨j, hn⟩)
        exact ⟨0, 1, one_ne_zero, fun q => by simp [h q]⟩
    obtain ⟨p, a, ha, hp⟩ := hp
    let w (j : Fin (n+1)) (k : Fin n) :=
      a*v (p.succAbove j) k.succ - v (p.succAbove j) 0*v p k.succ
    obtain ⟨b, ⟨j, hj⟩, hb⟩ := ih w
    let c : Fin (n+2) → A := Fin.insertNth p (-(∑ i, b i*v (p.succAbove i) 0))
      (fun i => a*b i)
    have hzero : c p = -(∑ i, b i*v (p.succAbove i) 0) := Fin.insertNth_apply_same _ _ _
    have hrest (i : Fin (n+1)) : c (p.succAbove i) = a*b i :=
      Fin.insertNth_apply_succAbove _ _ _ _
    refine ⟨c, ⟨p.succAbove j, ?_⟩, ?_⟩
    · rw [hrest]
      exact mul_ne_zero ha hj
    · intro k
      have hk : (∑ i, b i*(a*v (p.succAbove i) k - v (p.succAbove i) 0*v p k)) = 0 := by
        refine Fin.cases ?_ (fun l => hb l) k
        simp only [hp, sub_self, mul_zero, Finset.sum_const_zero]
      rw [Fin.sum_univ_succAbove _ p, hzero]
      simp only [hrest]
      calc
        -(∑ i, b i*v (p.succAbove i) 0)*v p k +
            ∑ i, (a*b i)*v (p.succAbove i) k =
            ∑ i, b i*(a*v (p.succAbove i) k-v (p.succAbove i) 0*v p k) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := hk

end SyracuseRigidity

/-!
# Finite coordinates for the fixed translates
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- Successive offsets put all translated states in the same finite span. -/
theorem translate_coordinates (F : Profile) :
    ∃ (r : ℕ) (G : Fin r → Value), ∀ q : ℕ, ∃ v : Fin r → F.coeffs,
      state (F.f.value q) = ∑ k, (v k : Value)*G k := by
  classical
  obtain ⟨R, Z, hZ⟩ := offsets F.f F.h
  let G : Fin (R+1) → Value := Fin.cons (state (F.f.value 0)) (fun j => seq (Z j))
  refine ⟨R+1, G, ?_⟩
  intro q
  induction q with
  | zero =>
    refine ⟨Fin.cons 1 (fun _ => 0), ?_⟩
    simp [Fin.sum_univ_succ, G]
  | succ q ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨j, hj⟩ := hZ q
    obtain ⟨x, hx⟩ := Term.translate F (q+1)
    have hstep : state (F.f.value (q+1)) - state (F.f.value q) =
        seq x.eval * seq (Z j) := by
      unfold state
      rw [← map_sub, ← map_mul]
      exact seq_eq.mpr (hj.mono fun i hi => by
        change (F.f.value (q+1) i : ℚ) - F.f.value q i = x.eval i * Z j i
        rw [hx]
        exact hi)
    let u (k : Fin (R+1)) : F.coeffs := if k = j.succ then ⟨seq x.eval, x.mem⟩ else 0
    have hu : (∑ k, (u k : Value)*G k) = seq x.eval * seq (Z j) := by
      rw [Finset.sum_eq_single j.succ]
      · simp [u, G]
      · intro k _ hk
        simp [u, hk]
      · simp
    refine ⟨fun k => v k + u k, ?_⟩
    simp only [Subring.coe_add, add_mul, Finset.sum_add_distrib, hu, ← hv, ← hstep]
    ring

/-- Any sufficiently large selection of translates has a nonzero relation. -/
theorem translates_dependent (F : Profile) :
    ∃ r : ℕ, ∀ q : Fin (r+1) → ℕ, ∃ c : Fin (r+1) → F.coeffs,
      (∃ j, c j ≠ 0) ∧ (∑ j, (c j : Value)*state (F.f.value (q j))) = 0 := by
  classical
  obtain ⟨r, G, hG⟩ := translate_coordinates F
  refine ⟨r, fun q => ?_⟩
  choose v hv using fun j => hG (q j)
  obtain ⟨c, hn, hc⟩ := coordinates_dependent r v
  refine ⟨c, hn, ?_⟩
  have hc' (k : Fin r) : (∑ j, (c j : Value)*(v j k : Value)) = 0 := by
    have h := congrArg F.coeffs.subtype (hc k)
    simp only [map_sum, map_mul, map_zero] at h
    exact h
  calc
    (∑ j, (c j : Value)*state (F.f.value (q j))) =
        ∑ j, ∑ k, (c j : Value)*((v j k : Value)*G k) := by
      simp only [hv, Finset.mul_sum]
    _ = ∑ k, (∑ j, (c j : Value)*(v j k : Value))*G k := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, mul_assoc]
    _ = 0 := by simp only [hc', zero_mul, Finset.sum_const_zero]

end

end SyracuseRigidity

/-!
# Finite selections of separated positive heights
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- A common ratio small enough to pay for every member of the selected family. -/
def height_ratio (F : Profile) (n : ℕ) : ℝ := F.b/(2*(F.a*n+F.b))

/-- The separation ratio is positive. -/
theorem height_ratio_pos (F : Profile) (n : ℕ) : 0 < height_ratio F n := by
  have ha := F.apos
  have hb := F.h.hb
  unfold height_ratio
  positivity

/-- Each new height may be chosen below all previous heights. -/
theorem height_ratio_le_one (F : Profile) (n : ℕ) : height_ratio F n ≤ 1 := by
  have ha : 0 ≤ F.a*(n:ℝ) := mul_nonneg F.apos.le (by positivity)
  have hb := F.h.hb
  unfold height_ratio
  rw [div_le_iff₀ (by positivity)]
  linarith only [ha, hb]

/-- A family with sufficiently small lower heights pays the gap at every lower label. -/
theorem height_gap {J : Type} [Fintype J] (F : Profile) (n : ℕ) (hn : Fintype.card J ≤ n)
    {H : ℝ} (hH : 0 < H) (h : J → ℝ)
    (hsmall : ∀ j, h j ≤ height_ratio F n*H) :
    ∀ j, F.a*(∑ k, h k) < F.b*(H-h j) := by
  intro j
  let u := height_ratio F n
  have hu : 0 ≤ u*H := mul_nonneg (height_ratio_pos F n).le hH.le
  have hcard : (Fintype.card J : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (∑ k, h k) ≤ (n:ℝ)*(u*H) := by
    calc
      (∑ k, h k) ≤ ∑ _k : J, u*H := Finset.sum_le_sum fun j _ => hsmall j
      _ = (Fintype.card J : ℝ)*(u*H) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hu
  have hb := F.h.hb
  have ha := F.apos
  have hd : 0 < 2*(F.a*(n:ℝ)+F.b) := by positivity
  have hpay : (F.a*(n:ℝ)+F.b)*(u*H) = F.b*H/2 := by
    dsimp [u, height_ratio]
    field_simp
  have hsa := mul_le_mul_of_nonneg_left hs F.apos.le
  have hsj := mul_le_mul_of_nonneg_left (hsmall j) F.h.hb.le
  nlinarith only [hpay, hsa, hsj, mul_pos hb hH]

/-- Finite induction selects translates with positive heights and a common positive lower bound. -/
private theorem bounded_selection (F : Profile) (u : ℝ) (hu : 0 < u) (hle : u ≤ 1) (n : ℕ) :
    ∃ (q : Fin n → ℕ) (h : Fin n → ℝ) (m : ℝ), 0 < m ∧
      (∀ j, m ≤ h j ∧ Tendsto (fun i => logHeight (F.f.value (q j) i) (F.f.C i).p)
        along (nhds (h j))) ∧
      ∀ j k, j < k → h j < u*h k := by
  induction n with
  | zero =>
    exact ⟨fun j => j.elim0, fun j => j.elim0, 1, one_pos, fun j => j.elim0,
      fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨q, h, m, hm, hq, hs⟩ := ih
    obtain ⟨Q, H, hH, hHm, ht⟩ := F.h.hsmall (u*m) (mul_pos hu hm)
    have hHm' : H ≤ m := hHm.le.trans (by simpa using mul_le_mul_of_nonneg_right hle hm.le)
    refine ⟨Fin.cons Q q, Fin.cons H h, H, hH, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_zero] using And.intro le_rfl ht
      · simpa only [Fin.cons_succ] using ⟨hHm'.trans (hq j).1, (hq j).2⟩
    · intro j k
      refine Fin.cases ?_ (fun j => ?_) j
      · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun k _ => ?_) k
        simpa only [Fin.cons_zero, Fin.cons_succ] using
          hHm.trans_le (mul_le_mul_of_nonneg_left (hq k).1 hu.le)
      · refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun k hjk => ?_) k
        simpa only [Fin.cons_succ] using hs j k (Fin.succ_lt_succ_iff.mp hjk)

/-- An arbitrary number of fixed translates realize the prescribed height separation. -/
theorem separated_translates (F : Profile) (n : ℕ) :
    ∃ (q : Fin n → ℕ) (h : Fin n → ℝ),
      (∀ j, 0 < h j ∧ Tendsto (fun i => logHeight (F.f.value (q j) i) (F.f.C i).p)
        along (nhds (h j))) ∧
      ∀ j k, j < k → h j < height_ratio F n*h k := by
  obtain ⟨q, h, m, hm, hq, hs⟩ :=
    bounded_selection F _ (height_ratio_pos F n) (height_ratio_le_one F n) n
  exact ⟨q, h, fun j => ⟨hm.trans_le (hq j).1, (hq j).2⟩, hs⟩

end

end SyracuseRigidity

/-!
# A height-separated relation with independent lower states
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

/-- A pointwise positive natural sequence has a nonzero germ. -/
private theorem state_nonzero (x : ℕ → ℕ) (hx : ∀ i, 0 < x i) : state x ≠ 0 := by
  intro h
  have he : seq (fun i => (x i : ℚ)) = seq 0 := h.trans (map_zero seq).symm
  obtain ⟨i, hi⟩ := (seq_eq.mp he).exists
  exact (show 0 < (x i : ℚ) by exact_mod_cast hx i).ne' hi

/-- Among separated positive translates, least support gives the required relation. -/
theorem relation_exists (F : Profile) : Nonempty (Relation F) := by
  classical
  obtain ⟨r, hr⟩ := translates_dependent F
  obtain ⟨q, h, hh, hsep⟩ := separated_translates F (r+1)
  let X (j : Fin (r+1)) : ℕ → ℕ := F.f.value (q j)
  let support (c : Fin (r+1) → F.coeffs) := Finset.univ.filter (fun j => c j ≠ 0)
  have hmem (c : Fin (r+1) → F.coeffs) (j : Fin (r+1)) :
      j ∈ support c ↔ c j ≠ 0 := by simp [support]
  let good (m : ℕ) := ∃ c : Fin (r+1) → F.coeffs,
    (support c).card = m ∧ (support c).Nonempty ∧ (∑ j, (c j : Value)*state (X j)) = 0
  have hex : ∃ m, good m := by
    obtain ⟨c, ⟨j, hj⟩, hc⟩ := hr q
    exact ⟨_, c, rfl, ⟨j, (hmem c j).mpr hj⟩, hc⟩
  obtain ⟨c, hc, hs, he⟩ := Nat.find_spec hex
  let S := support c
  let p := S.max' hs
  let T := S.erase p
  have hp : p ∈ S := Finset.max'_mem S hs
  have hsubset : T ⊆ S := Finset.erase_subset p S
  have hcpos (j : Fin (r+1)) (hj : j ∈ S) : c j ≠ 0 := (hmem c j).mp hj
  have hXpos (j : Fin (r+1)) (i : ℕ) : 0 < X j i :=
    (F.f.C i).hx (F.f.pos (q j) i)
  have hsum_support (d : Fin (r+1) → F.coeffs) (U : Finset (Fin (r+1)))
      (hU : support d ⊆ U) :
      (∑ j ∈ U, (d j : Value)*state (X j)) = ∑ j, (d j : Value)*state (X j) := by
    apply Finset.sum_subset (Finset.subset_univ U)
    intro j _ hj
    have hz : d j = 0 := by
      by_contra hn
      exact hj (hU ((hmem d j).mpr hn))
    simp [hz]
  have htop : (c p : Value)*state (X p) = -(∑ j ∈ T, (c j : Value)*state (X j)) := by
    have hsum := (hsum_support c S (fun _ hj => hj)).trans he
    have h := Finset.sum_erase_add S (fun j => (c j : Value)*state (X j)) hp
    change (∑ j ∈ T, (c j : Value)*state (X j)) + (c p : Value)*state (X p) = _ at h
    rw [hsum] at h
    linear_combination h
  have hT : T.Nonempty := by
    by_contra! hT
    rw [hT, Finset.sum_empty, neg_zero] at htop
    have hh : (c p : Value) ≠ 0 := by exact_mod_cast hcpos p hp
    exact (mul_ne_zero hh (state_nonzero _ (hXpos p))) htop
  have hbelow (j : T) : (j : Fin (r+1)) < p := by
    have hj := Finset.mem_erase.mp j.property
    exact lt_of_le_of_ne (Finset.le_max' S _ hj.2) hj.1
  have hindep (b : T → F.coeffs) (hb : (∑ j : T, (b j : Value)*state (X j)) = 0)
      (j : T) : b j = 0 := by
    by_contra hne
    let d (k : Fin (r+1)) : F.coeffs := if hk : k ∈ T then b ⟨k, hk⟩ else 0
    have hd (k : T) : d k = b k := by
      simp only [d, dif_pos k.property]
    have hds : support d ⊆ T := by
      intro k hk
      by_contra hk'
      exact (hmem d k).mp hk (dif_neg hk')
    have hdsne : (support d).Nonempty := ⟨j, (hmem d j).mpr (by rw [hd]; exact hne)⟩
    have hsum : (∑ k ∈ T, (d k : Value)*state (X k)) = 0 := by
      rw [← Finset.sum_attach T]
      change (∑ k : T, (d k : Value)*state (X k)) = 0
      simpa only [hd] using hb
    have hrel := (hsum_support d T hds).symm.trans hsum
    have hmin : Nat.find hex ≤ (support d).card := Nat.find_min' hex ⟨d, rfl, hdsne, hrel⟩
    have hstrict : (support d).card < S.card :=
      (Finset.card_le_card hds).trans_lt (Finset.card_erase_lt_of_mem hp)
    exact (not_lt_of_ge (hc.trans_le hmin)) hstrict
  let : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  have hcard : Fintype.card T ≤ r+1 := by
    simpa using Finset.card_le_card (Finset.subset_univ T)
  refine ⟨{
    J := T
    X := X p
    Y := fun j => X j
    hx := hXpos p
    hy := fun j => hXpos j
    H := h p
    h := fun j => h j
    limX := (hh p).2
    limY := fun j => (hh j).2
    pos := fun j => (hh j).1
    gap := height_gap F (r+1) hcard (hh p).1 _ (fun j => (hsep _ _ (hbelow j)).le)
    Q := c p
    P := fun j => -c j
    q_ne := hcpos p hp
    p_ne := fun j => neg_ne_zero.mpr (hcpos j (hsubset j.property))
    eqn := ?_
    indep := hindep }⟩
  rw [htop, ← Finset.sum_attach T, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Subring.coe_neg, neg_mul]

end

end SyracuseRigidity

/-!
# Finite expansions over distinct monomial classes

Multiplication of representatives introduces only rational factors.
Thus the coefficient ring lies in the rational span of the chosen
representatives. Each nonzero coefficient has finite nonempty support.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

noncomputable section

variable {F : Profile}

/-- A sum of germs represented by the pointwise finite sum. -/
theorem sum_seq {I : Type} (S : Finset I) (x : I → ℕ → ℚ) :
    seq (fun i => ∑ j ∈ S, x j i) = ∑ j ∈ S, seq (x j) := by
  rw [← map_sum]
  exact congrArg seq (funext fun i => (Finset.sum_apply _ _ _).symm)

/-- Constant rational multiplication is the ordinary scalar action on germs. -/
theorem scalar_mul (c : ℚ) (v : Value) : scalar c * v = c • v := by
  induction v using Germ.inductionOn with
  | _ v => rfl

/-- Choose a single generator for each proportionality class. -/
def Monomial.germ (m : Monomial F) : Value := seq m.rep.eval

/-- The rational span of these generators. -/
def Profile.space (F : Profile) : Submodule ℚ Value :=
  Submodule.span ℚ (Set.range (Monomial.germ (F := F)))

/-- Every representative belongs to the span. -/
theorem Monomial.in_space (m : Monomial F) : m.germ ∈ F.space :=
  Submodule.subset_span ⟨m, rfl⟩

/-- All rotation terms are rational multiples of the chosen generators. -/
theorem Term.in_space (x : Term F) : seq x.eval ∈ F.space := by
  obtain ⟨c, _, hc⟩ := (Monomial.rep_same x).symm
  have he : seq x.eval = scalar c * (Monomial.ofTerm x).germ := by
    rw [scalar, Monomial.germ, ← map_mul]
    exact seq_eq.mpr hc
  rw [he, scalar_mul]
  exact F.space.smul_mem _ (Monomial.in_space _)

/-- The span includes the empty product. -/
private theorem unit_in_space (F : Profile) : (1 : Value) ∈ F.space := by
  have he : (Term.unit F).eval = 1 := funext fun i => Term.eval_unit F i
  simpa only [he, map_one] using (Term.unit F).in_space

/-- Multiplication of two basis elements gives a term of the same kind. -/
private theorem generator_product (x y : Monomial F) : x.germ * y.germ ∈ F.space := by
  have he : (x.rep.prod y.rep).eval = x.rep.eval * y.rep.eval :=
    funext fun i => Term.eval_prod x.rep y.rep i
  simpa only [he, map_mul, Monomial.germ] using (x.rep.prod y.rep).in_space

/-- The rational span is closed under multiplication. -/
private theorem space_product {x y : Value} (hx : x ∈ F.space) (hy : y ∈ F.space) :
    x * y ∈ F.space := by
  refine Submodule.span_induction₂ (p := fun u v _ _ => u * v ∈ F.space)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact generator_product m n
  · intro v _
    rw [zero_mul]
    exact F.space.zero_mem
  · intro v _
    rw [mul_zero]
    exact F.space.zero_mem
  · intro u v w _ _ _ hu hv
    rw [add_mul]
    exact F.space.add_mem hu hv
  · intro u v w _ _ _ hv hw
    rw [mul_add]
    exact F.space.add_mem hv hw
  · intro c u v _ _ huv
    rw [← scalar_mul, mul_assoc, scalar_mul]
    exact F.space.smul_mem _ huv
  · intro c u v _ _ huv
    rw [← scalar_mul, mul_left_comm, scalar_mul]
    exact F.space.smul_mem _ huv

/-- Every element of the generated ring is a finite rational linear combination. -/
theorem in_space (z : F.coeffs) : (z : Value) ∈ F.space := by
  refine Subring.closure_induction (p := fun x _ => x ∈ F.space) ?_
    F.space.zero_mem (unit_in_space F) (fun _ _ _ _ => F.space.add_mem)
    (fun _ _ => F.space.neg_mem) (fun _ _ _ _ => space_product) z.property
  rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
  · rw [← mul_one (scalar c), scalar_mul]
    exact F.space.smul_mem _ (unit_in_space F)
  · exact x.in_space

/-- A grouped expansion, with distinct classes and no zero coefficients. -/
structure Poly (z : F.coeffs) where
  /-- Rational coefficients kept as a finitely supported function. -/
  c : Monomial F →₀ ℚ
  /-- The expression represents the given element. -/
  val : (∑ m ∈ c.support, scalar (c m) * m.germ) = (z : Value)

/-- Choose an expansion for any coefficient of a relation. -/
def expand (z : F.coeffs) : Poly z := by
  have h : ∃ c : Monomial F →₀ ℚ, (∑ m ∈ c.support, scalar (c m) * m.germ) = (z : Value) := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (in_space z)
    exact ⟨c, by simpa only [Finsupp.sum, scalar_mul] using hc⟩
  exact ⟨h.choose, h.choose_spec⟩

namespace Poly

variable {z : F.coeffs}

/-- A nonzero ring element requires at least one class. -/
theorem nonempty (P : Poly z) (hz : z ≠ 0) : P.c.support.Nonempty := by
  by_contra he
  apply hz
  apply Subtype.ext
  have h := P.val
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at h
  exact h.symm

/-- Value of an expansion at an individual index. -/
def eval (P : Poly z) (i : ℕ) : ℚ :=
  ∑ m ∈ P.c.support, P.c m * m.rep.eval i

/-- Evaluation represents the same rational germ as the initial coefficient. -/
theorem germ_eval (P : Poly z) : seq P.eval = z := by
  rw [← P.val]
  simp only [scalar, Monomial.germ, ← map_mul]
  exact sum_seq P.c.support (fun m i => P.c m * m.rep.eval i)

end Poly

/-- The expanded coefficients realize the exact pointwise relation on the comparison filter. -/
theorem Relation.at_indices (r : Relation F) :
    ∀ᶠ i in along, (expand r.Q).eval i * (r.X i : ℚ) =
      ∑ j, (expand (r.P j)).eval i * (r.Y j i : ℚ) := by
  apply seq_eq.mp
  have he (z : F.coeffs) (y : ℕ → ℕ) :
      seq (fun i => (expand z).eval i * (y i : ℚ)) = (z : Value) * state y := by
    rw [← (expand z).germ_eval, state, ← map_mul]
    rfl
  rw [sum_seq Finset.univ (fun j i => (expand (r.P j)).eval i * (r.Y j i : ℚ)), he]
  simp only [he]
  exact r.eqn

end

end SyracuseRigidity

/-!
# The leading term of a rational monomial sum

Ratios to the largest term detect its nonzero coefficient, even
when several classes have the same weight. This also gives linear
independence for a family of distinct representative sequences.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

variable {F : Profile}

/-- Pass a finite sum through a real limit on the comparison filter. -/
theorem limit_sum {I : Type} (S : Finset I) (v : I → ℕ → ℝ) (x : I → ℝ)
    (h : ∀ j ∈ S, Tendsto (v j) along (nhds (x j))) :
    Tendsto (fun i => ∑ j ∈ S, v j i) along (nhds (∑ j ∈ S, x j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Dividing by the top monomial gives the leading coefficient as ordinary limit. -/
theorem lead_limit {I : Type} (S : Finset I) (m : I → Monomial F) (c : I → ℚ)
    (j₀ : I) (hj : j₀ ∈ S)
    (hm : ∀ j ∈ S, j ≠ j₀ → c j ≠ 0 → m j < m j₀) :
    Tendsto (fun i => ((∑ j ∈ S, c j * (m j).rep.eval i : ℚ) : ℝ) /
      ((m j₀).rep.eval i : ℝ)) along (nhds (c j₀ : ℝ)) := by
  classical
  let v (j : I) (i : ℕ) := (c j : ℝ) * ((m j).rep.eval i : ℝ) / ((m j₀).rep.eval i : ℝ)
  let x (j : I) := if j = j₀ then (c j₀ : ℝ) else 0
  have hv (j : I) (h : j ∈ S) : Tendsto (v j) along (nhds (x j)) := by
    by_cases he : j = j₀
    · subst j
      simp only [v, x, if_true, mul_div_cancel_right₀ _ ((m j₀).rep.real_pos _).ne']
      exact tendsto_const_nhds
    rw [show x j = 0 from if_neg he]
    by_cases hz : c j = 0
    · simp [v, hz]
    have hd := Monomial.dominated (hm j h he hz)
    unfold Term.Smaller at hd
    simpa only [v, mul_div_assoc, mul_zero] using hd.const_mul (c j : ℝ)
  have ht := limit_sum S v x hv
  have hs : ∑ j ∈ S, x j = (c j₀ : ℝ) := by simp [x, hj]
  rw [hs] at ht
  simpa only [Rat.cast_sum, Rat.cast_mul, Finset.sum_div, v] using ht

/-- No nonzero constant rational relation exists on distinct monomial classes. -/
theorem classes_independent {C : Type} [Fintype C] (t : C → Monomial F)
    (ht : Function.Injective t) (c : C → ℚ)
    (hz : ∀ᶠ i in along, (∑ j, c j * (t j).rep.eval i) = 0) : ∀ j, c j = 0 := by
  classical
  intro j
  by_contra hj
  let S := Finset.univ.filter fun k => c k ≠ 0
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S t hS
  have hk₀ := (Finset.mem_filter.mp hk).2
  have hu := lead_limit Finset.univ t c k (Finset.mem_univ _) (fun i _ hne hi =>
    lt_of_le_of_ne (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)) (ht.ne hne))
  have ho : Tendsto (fun _ : ℕ => (0 : ℝ)) along (nhds (c k : ℝ)) := by
    apply hu.congr'
    filter_upwards [hz] with i hi
    simp [hi]
  have he := tendsto_nhds_unique ho tendsto_const_nhds
  exact hk₀ (by exact_mod_cast he)

/-- The largest term in a nonempty grouped expansion. -/
noncomputable def Poly.top {z : F.coeffs} (P : Poly z) (hz : z ≠ 0) : Monomial F :=
  P.c.support.max' (P.nonempty hz)

/-- The largest term occurs with nonzero coefficient. -/
theorem Poly.top_mem {z : F.coeffs} (P : Poly z) (hz : z ≠ 0) :
    P.top hz ∈ P.c.support := Finset.max'_mem _ _

/-- The leading coefficient of a nonzero expansion is its normalized limit. -/
theorem Poly.limit {z : F.coeffs} (P : Poly z) (hz : z ≠ 0) :
    Tendsto (fun i => (P.eval i : ℝ) / ((P.top hz).rep.eval i : ℝ))
      along (nhds (P.c (P.top hz) : ℝ)) :=
  lead_limit P.c.support id P.c (P.top hz) (P.top_mem hz)
    (fun _ hm hne _ => lt_of_le_of_ne (Finset.le_max' _ _ hm) hne)

end SyracuseRigidity

/-!
# A strict dyadic gain from separated numerator heights

Compare ordinary rates using the leading term of each coefficient.
The right block whose rate reaches the left rate is enough. It need
only supply a maximal monomial within its own block.
-/

set_option autoImplicit false

namespace SyracuseRigidity.Relation

open Filter SyracuseRotation

noncomputable section

variable {F : Profile} (r : Relation F)

/-- Top monomial of the left coefficient. -/
def left : Monomial F := (expand r.Q).top r.q_ne

/-- Top monomial of a right coefficient. -/
def right (j : r.J) : Monomial F := (expand (r.P j)).top (r.p_ne j)

/-- Divide contributions by the largest monomial on the left times the high state. -/
def ratio (j : r.J) (i : ℕ) : ℝ :=
  (((expand (r.P j)).eval i : ℝ) * (r.Y j i : ℝ)) /
    ((r.left.rep.eval i : ℝ) * r.X i)

/-- A block of smaller ordinary rate disappears under this division. -/
private theorem ratio_zero (j : r.J) (hl : F.a * (r.right j).w + r.h j <
    F.a * r.left.w + r.H) : Tendsto (r.ratio j) along (nhds 0) := by
  have hx (i : ℕ) : 0 < (r.X i : ℚ) := by exact_mod_cast r.hx i
  have hy (i : ℕ) : 0 < (r.Y j i : ℚ) := by exact_mod_cast r.hy j i
  have hL := r.left.rep.rate.mul (F.rate_nat r.limX) r.left.rep.pos hx
  have hR := (r.right j).rep.rate.mul (F.rate_nat (r.limY j)) (r.right j).rep.pos hy
  have ha := hR.negligible hL (fun i => mul_pos ((r.right j).rep.pos i) (hy i))
    (fun i => mul_pos (r.left.rep.pos i) (hx i)) hl
  have ht := ((expand (r.P j)).limit (r.p_ne j)).mul ha
  rw [mul_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [Rat.cast_mul, Rat.cast_natCast, ratio]
  change ((expand (r.P j)).eval i : ℝ) / ((r.right j).rep.eval i : ℝ) *
    (((r.right j).rep.eval i : ℝ) * (r.Y j i : ℝ) / _) = _
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ ((r.right j).rep.real_pos i).ne']

/-- The exact relation transfers to the sum of normalized block values. -/
private theorem ratio_sum :
    ∀ᶠ i in along, (∑ j, r.ratio j i) =
      ((expand r.Q).eval i : ℝ) / (r.left.rep.eval i : ℝ) := by
  filter_upwards [r.at_indices] with i hi
  have h := congrArg (fun x : ℚ => (x : ℝ)) hi
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] at h
  simp only [ratio, ← Finset.sum_div, ← h]
  exact mul_div_mul_right _ _ (by exact_mod_cast (r.hx i).ne')

/-- At least one right contribution has ordinary rate at least that of the left. -/
theorem rate_comparison : ∃ j, F.a * r.left.w + r.H ≤ F.a * (r.right j).w + r.h j := by
  by_contra! h
  have ht := limit_sum Finset.univ r.ratio (fun _ => 0) (fun j _ => r.ratio_zero j (h j))
  rw [Finset.sum_const_zero] at ht
  have he := tendsto_nhds_unique ((expand r.Q).limit r.q_ne) (ht.congr' r.ratio_sum)
  have hn := Finsupp.mem_support_iff.mp ((expand r.Q).top_mem r.q_ne)
  exact hn (by exact_mod_cast he)

/-- A fixed gain below the full weight difference pays for every lower height. -/
theorem gain : ∃ (j : r.J) (u : ℝ), 0 < u ∧ (∑ k, r.h k) < u ∧
    ∀ e ∈ (expand r.Q).c.support, u < F.b * ((r.right j).w - e.w) := by
  obtain ⟨j, hj⟩ := r.rate_comparison
  have hw : r.H - r.h j ≤ F.a * ((r.right j).w - r.left.w) := by
    rw [mul_sub]
    linarith only [hj]
  have hb : (∑ k, r.h k) < F.b * ((r.right j).w - r.left.w) := by
    apply lt_of_mul_lt_mul_left _ F.apos.le
    rw [mul_left_comm F.a F.b]
    exact (r.gap j).trans_le (mul_le_mul_of_nonneg_left hw F.h.hb.le)
  obtain ⟨u, hu, hlt⟩ := exists_between hb
  refine ⟨j, u, (Finset.sum_nonneg fun k _ => (r.pos k).le).trans_lt hu, hu, ?_⟩
  intro e he
  have hle : e ≤ r.left := Finset.le_max' _ _ he
  exact hlt.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left (Monomial.w_mono hle) _)
    F.h.hb.le)

end

end SyracuseRigidity.Relation

/-!
# Small expansion of finite product sets

A box of multiplicities in a commutative monoid has polynomially
many images. One enlargement of the box must have growth below
any given factor greater than one.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter

/-- Products of the generators, with each multiplicity at most the box radius. -/
private noncomputable def productBox {A : Type} [CommMonoid A] (G : Finset A) (n : ℕ) :
    Finset A := by
  classical
  exact Finset.univ.image (fun e : (↥G) → Fin (n+1) =>
    ∏ g : ↥G, (g : A) ^ (e g : ℕ))

/-- The empty product lies in every box. -/
private theorem one_box {A : Type} [CommMonoid A] (G : Finset A) (n : ℕ) :
    (1 : A) ∈ productBox G n := by
  classical
  unfold productBox
  exact Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, by simp⟩

/-- Enlarging the box preserves every product already represented. -/
private theorem box_subset {A : Type} [CommMonoid A] (G : Finset A) (n : ℕ) :
    productBox G n ⊆ productBox G (n+1) := by
  classical
  unfold productBox
  intro x hx
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨fun g => (e g).castSucc, Finset.mem_univ _, rfl⟩

/-- Multiplication by a generator increases only its own multiplicity. -/
private theorem box_mul {A : Type} [CommMonoid A] (G : Finset A) (n : ℕ)
    (x g : A) (hx : x ∈ productBox G n) (hg : g ∈ G) :
    x*g ∈ productBox G (n+1) := by
  classical
  unfold productBox at hx ⊢
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
  let a : ↥G := ⟨g,hg⟩
  let e' (j : ↥G) : Fin (n+1+1) := if j = a then (e j).succ else (e j).castSucc
  have he (j : ↥G) : (j : A)^(e' j : ℕ) =
      (j : A)^(e j : ℕ) * (if j = a then g else 1) := by
    by_cases hj : j = a
    · subst j
      simp [e', a, pow_succ]
    · simp [e', hj]
  refine Finset.mem_image.mpr ⟨e', Finset.mem_univ _, ?_⟩
  simp only [he, Finset.prod_mul_distrib]
  simp

/-- Counting multiplicity functions bounds the box size by a polynomial. -/
private theorem box_card {A : Type} [CommMonoid A] (G : Finset A) (n : ℕ) :
    (productBox G n).card ≤ (n+1)^G.card := by
  classical
  unfold productBox
  exact Finset.card_image_le.trans_eq (by simp)

/-- A finite set admits a finite product enlargement of arbitrarily small relative growth. -/
theorem small_expansion {A : Type} [CommMonoid A] (G : Finset A) {h u : ℝ}
    (hh : 0 ≤ h) (hu : h < u) :
    ∃ S T : Finset A, S.Nonempty ∧ S ⊆ T ∧ G ⊆ T ∧
      (∀ s ∈ S, ∀ g ∈ G, s * g ∈ T) ∧ (T.card : ℝ) * h < (S.card : ℝ) * u := by
  have hpos (n : ℕ) : (0 : ℝ) < (productBox G n).card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, one_box G n⟩)
  have hfind : ∃ n : ℕ, ((productBox G (n+1)).card : ℝ)*h < (productBox G n).card*u := by
    by_cases hz : h = 0
    · refine ⟨0, ?_⟩
      rw [hz, mul_zero]
      exact mul_pos (hpos 0) (hh.trans_lt hu)
    · have hh' : 0 < h := lt_of_le_of_ne hh (Ne.symm hz)
      let ρ := u/h
      have hρ : 1 < ρ := by
        apply (lt_div_iff₀ hh').mpr
        simpa only [one_mul] using hu
      have hρpos : 0 < ρ := zero_lt_one.trans hρ
      by_contra! hn
      have hstep (n : ℕ) : ρ*((productBox G n).card : ℝ) ≤ (productBox G (n+1)).card := by
        dsimp only [ρ]
        rw [div_mul_eq_mul_div, div_le_iff₀ hh', mul_comm u]
        exact hn n
      have hpow (n : ℕ) : ρ^n ≤ ((productBox G n).card : ℝ) := by
        induction n with
        | zero =>
          have hp : 1 ≤ (productBox G 0).card := Finset.card_pos.mpr ⟨1, one_box G 0⟩
          rw [pow_zero]
          exact_mod_cast hp
        | succ n ih =>
          rw [pow_succ']
          exact (mul_le_mul_of_nonneg_left ih hρpos.le).trans (hstep n)
      have hlim := tendsto_pow_const_div_const_pow_of_one_lt G.card hρ
      obtain ⟨n, hnear⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp hlim).2 (1/ρ) (div_pos one_pos hρpos))
      have hnear' := hnear (n+1) (Nat.le_succ n)
      have hsmall : ((n+1 : ℕ) : ℝ)^G.card < ρ^n := by
        calc
          _ < (1/ρ)*ρ^(n+1) := (div_lt_iff₀ (pow_pos hρpos _)).mp hnear'
          _ = ρ^n := by rw [pow_succ, mul_left_comm, one_div, inv_mul_cancel₀ hρpos.ne', mul_one]
      have hbound : ((productBox G n).card : ℝ) ≤ ((n+1 : ℕ) : ℝ)^G.card := by
        exact_mod_cast box_card G n
      exact (not_lt_of_ge ((hpow n).trans hbound)) hsmall
  obtain ⟨n, hn⟩ := hfind
  refine ⟨productBox G n, productBox G (n+1), ⟨1, one_box G n⟩, box_subset G n, ?_, ?_, hn⟩
  · intro g hg
    simpa only [one_mul] using box_mul G n 1 g (one_box G n) hg
  · exact fun s hs g hg => box_mul G n s g hs hg

end SyracuseRigidity

/-!
# Choosing the finite index sets for the amplified coordinates

The largest term in the chosen right block has weight strictly
above every term of the left coefficient. Small relative expansion
under multiplication pays the total height cost, with room for the
rounding of dyadic exponents.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

variable {F : Profile}

/-- A box of classes with its inner translates and the chosen block. -/
structure Box (r : Relation F) where
  /-- The distinguished right block. -/
  j : r.J
  /-- The chosen gain, strictly below the available dyadic difference. -/
  u : ℝ
  /-- Positive dyadic saving. -/
  hu : 0 < u
  /-- Strict weight difference for each participating term on the left. -/
  hgap : ∀ e ∈ (expand r.Q).c.support, u < F.b * ((r.right j).w - e.w)
  /-- The inner classes. -/
  S : Finset (Monomial F)
  /-- The outer classes. -/
  T : Finset (Monomial F)
  /-- At least two coordinates occur. -/
  dim : 2 ≤ Fintype.card (r.J × ↥T)
  /-- Closure under each coefficient monomial on the right. -/
  step : ∀ k ∈ S, ∀ i, ∀ x ∈ (expand (r.P i)).c.support, k * x ∈ T
  /-- The product deficit after all copies have been paid for. -/
  cost : (Fintype.card ↥T : ℝ) * (∑ i, r.h i) < (Fintype.card ↥S : ℝ) * u

/-- A finite box of small expansion exists for every separated relation. -/
theorem Relation.box (r : Relation F) : Nonempty (Box r) := by
  classical
  obtain ⟨j, u, hu, hs, hg⟩ := r.gain
  let A := Finset.univ.biUnion (fun i => (expand (r.P i)).c.support)
  let G := insert r.left A
  have hm (i : r.J) (x : Monomial F) (hx : x ∈ (expand (r.P i)).c.support) : x ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  obtain ⟨S, T, _, _, hG, hmul, hc⟩ := small_expansion G
    (Finset.sum_nonneg fun i _ => (r.pos i).le) hs
  have he : r.left ∈ (expand r.Q).c.support := (expand r.Q).top_mem r.q_ne
  have hp : r.right j ∈ (expand (r.P j)).c.support := (expand (r.P j)).top_mem (r.p_ne j)
  have hn : r.left ≠ r.right j := by
    intro h
    have hlt := hu.trans (hg _ he)
    rw [h, sub_self, mul_zero] at hlt
    exact lt_irrefl _ hlt
  have h₂ : 2 ≤ T.card := by
    have hsub : ({r.left, r.right j} : Finset (Monomial F)) ⊆ T := by
      intro x hx
      apply hG
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact hm _ _ hp
    simpa only [Finset.card_pair hn] using Finset.card_le_card hsub
  refine ⟨⟨j, u, hu, hg, S, T, ?_, ?_, ?_⟩⟩
  · rw [Fintype.card_prod, Fintype.card_coe]
    exact h₂.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  · exact fun k hk i x hx => hmul k hk x (hm i x hx)
  · simpa only [Fintype.card_coe] using hc

namespace Box

variable {r : Relation F} (b : Box r)

/-- Column chosen for each translated pivot. -/
noncomputable def col (k : ↥b.S) : ↥b.T :=
  ⟨k.val * r.right b.j, b.step _ k.property _ _ ((expand (r.P b.j)).top_mem (r.p_ne b.j))⟩

/-- The translated pivots occupy distinct columns. -/
theorem col_injective : Function.Injective b.col := by
  intro k l he
  apply Subtype.ext
  apply Monomial.mul_inj (r.right b.j)
  have hh : k.val * r.right b.j = l.val * r.right b.j :=
    congrArg Subtype.val he
  simpa only [mul_comm (r.right b.j)] using hh

end Box

end SyracuseRigidity

/-!
# Dyadic denominator clearing

A common power of two clears the outer monomials. At the paired
inner monomials the weight gap supplies an additional divisor that
grows at a prescribed rate.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- A finite sum of denominator exponents has the sum of their limiting rates. -/
private theorem clearing_sum {F : Profile} {C : Type} (t : C → Monomial F) (S : Finset C) :
    Tendsto (fun i => (F.f.C i).frac (∑ c ∈ S, (t c).rep.u i)) along
      (nhds (∑ c ∈ S, F.b*(t c).w)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Cycle.frac]
  | @insert c S hc ih =>
    rw [Finset.sum_insert hc]
    have ht : Tendsto (fun i => (F.f.C i).frac ((t c).rep.u i)) along
        (nhds (F.b*(t c).w)) := (t c).rep.hu
    refine (ht.add ih).congr' (Eventually.of_forall fun i => ?_)
    change _ = (F.f.C i).frac (∑ j ∈ insert c S, (t j).rep.u i)
    rw [Finset.sum_insert hc, Cycle.frac_add]

/-- Rounding a positive multiple of a growing period preserves its normalized limit. -/
private theorem clearing_floor (F : Profile) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun i => (F.f.C i).frac ⌊u * (F.f.C i).p⌋₊) along (nhds u) := by
  have hz : Tendsto (fun i => (F.f.C i).frac 1) along (nhds 0) := by
    have hinv : Tendsto (fun i => (((F.f.C i).p : ℝ))⁻¹) along (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp F.f.hp)
    simpa only [Cycle.frac, Nat.cast_one, one_div] using hinv
  have hlo : Tendsto (fun i => u - (F.f.C i).frac 1) along (nhds u) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro i
    have hp : (0 : ℝ) < (F.f.C i).p := by exact_mod_cast (F.f.C i).hp
    apply sub_le_iff_le_add.mpr
    rw [← Cycle.frac_add]
    unfold Cycle.frac
    rw [le_div_iff₀ hp, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · intro i
    have hp : (0 : ℝ) < (F.f.C i).p := by exact_mod_cast (F.f.C i).hp
    exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hu.le hp.le))

/-- Multiplying by the denominator and a residual dyadic power gives the integer coordinate. -/
private theorem clearing_eval (v u a : ℕ) :
    ((2^a*3^v : ℕ) : ℚ) = (2 : ℚ)^(a+u) * ((3 : ℚ)^v / (2 : ℚ)^u) := by
  push_cast
  rw [pow_add]
  field_simp

/-- A strict weight gap produces an eventual extra dyadic divisor in every inner coordinate. -/
theorem clearing {F : Profile} {C K E : Type} [Fintype C] [Fintype K] [Fintype E]
    (t : C → Monomial F) (s : K → Monomial F) (q : E → Monomial F)
    (p : Monomial F) (τ : K → C) (ht : ∀ k, t (τ k) = s k * p)
    (u : ℝ) (hu : 0 < u) (hg : ∀ e, u < F.b * (p.w - (q e).w)) :
    ∃ (D w : ℕ → ℕ) (a : C → ℕ → ℕ),
      (∀ c, ∃ x : ℝ, Tendsto (fun i => (F.f.C i).frac (a c i)) along (nhds x)) ∧
      Tendsto (fun i => (F.f.C i).frac (w i)) along (nhds u) ∧
      (∀ c i, ((2^(a c i) * 3^((t c).rep.v i) : ℕ) : ℚ) = (2 : ℚ)^D i * (t c).rep.eval i) ∧
      ∀ᶠ i in along, ∀ k e, ∃ z : ℤ,
        (2:ℤ)^(a (τ k) i + w i) ∣ z ∧
        (z : ℚ) = (2:ℚ)^D i * (s k).rep.eval i * (q e).rep.eval i := by
  classical
  let D (i : ℕ) := ∑ c : C, (t c).rep.u i
  let a (c : C) (i : ℕ) := ∑ j ∈ Finset.univ.erase c, (t j).rep.u i
  let w (i : ℕ) := ⌊u * (F.f.C i).p⌋₊
  have hw : Tendsto (fun i => (F.f.C i).frac (w i)) along (nhds u) := clearing_floor F u hu
  have hD (c : C) (i : ℕ) : D i = a c i+(t c).rep.u i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ c)).symm
  refine ⟨D, w, a, fun c => ⟨_, clearing_sum t (Finset.univ.erase c)⟩, hw, ?_, ?_⟩
  · intro c i
    rw [hD]
    exact clearing_eval _ _ _
  have hgap (k : K) (e : E) :
      ∀ᶠ i in along, w i + (s k).rep.u i + (q e).rep.u i ≤ (t (τ k)).rep.u i := by
    let x := u+F.b*(s k).w+F.b*(q e).w
    let y := F.b*(t (τ k)).w
    have hx : Tendsto (fun i => (F.f.C i).frac (w i+(s k).rep.u i+(q e).rep.u i))
        along (nhds x) := by
      simp only [Cycle.frac_add]
      exact (hw.add (s k).rep.hu).add (q e).rep.hu
    have hy : Tendsto (fun i => (F.f.C i).frac ((t (τ k)).rep.u i)) along (nhds y) :=
      (t (τ k)).rep.hu
    have hxy : x < y := by
      dsimp only [x, y]
      rw [ht, Monomial.w_mul, mul_add]
      have h := hg e
      rw [mul_sub] at h
      linarith only [h]
    filter_upwards [(tendsto_order.mp hx).2 ((x+y)/2) (by linarith only [hxy]),
      (tendsto_order.mp hy).1 ((x+y)/2) (by linarith only [hxy])] with i h₁ h₂
    exact ((F.f.C i).frac_lt.mp (h₁.trans h₂)).le
  have hall : ∀ᶠ i in along, ∀ k e, w i+(s k).rep.u i+(q e).rep.u i ≤ (t (τ k)).rep.u i :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr (hgap k)
  filter_upwards [hall] with i hi
  intro k e
  let n := (s k).rep.u i + (q e).rep.u i
  let r := (t (τ k)).rep.u i - n
  let v := (s k).rep.v i + (q e).rep.v i
  let A := a (τ k) i
  have hrow := hi k e
  have hclear := hD (τ k) i
  have hr : w i ≤ r := by dsimp only [r, n]; omega
  have he : D i = (A+r)+n := by dsimp only [A, r, n]; omega
  let z : ℤ := 2^(A+r)*3^v
  refine ⟨z, ?_, ?_⟩
  · change (2 : ℤ)^(A+w i) ∣ (2 : ℤ)^(A+r)*3^v
    exact (pow_dvd_pow _ (Nat.add_le_add_left hr _)).trans (dvd_mul_right _ _)
  · have hz : (z : ℚ) = ((2^(A+r)*3^v : ℕ) : ℚ) := by simp [z]
    rw [hz, clearing_eval, ← he]
    dsimp only [v, n, Term.eval]
    rw [mul_assoc, div_mul_div_comm, pow_add, pow_add]

end SyracuseRigidity

/-!
# The integral product deficit and a persistent relation

The normalized logarithms of the baseline factors occur on both
sides of the subspace estimate. The gain at the replaced rows
exceeds the remaining contribution of the state heights.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation
open scoped BigOperators Classical

/-- Positive factors add their normalized logarithms. -/
private theorem deficit_log_mul {x y p : ℕ} (hx : 0 < x) (hy : 0 < y) :
    logHeight (x*y) p = logHeight x p + logHeight y p := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [logHeight, Nat.cast_mul, Real.log_mul hx' hy', add_div]

/-- A fixed natural power multiplies the normalized logarithm by its exponent. -/
private theorem deficit_log_pow (x r p : ℕ) :
    logHeight (x^r) p = (r : ℝ)*logHeight x p := by
  simp only [logHeight, Nat.cast_pow, Real.log_pow, mul_div_assoc]

/-- A finite product has the sum of the limiting logarithmic heights. -/
private theorem deficit_prod_limit {ι : Type} (s : Finset ι) (x : ι → ℕ → ℕ)
    (p : ℕ → ℕ) (h : ι → ℝ) (hx : ∀ e i, 0 < x e i)
    (hl : ∀ e, Tendsto (fun i => logHeight (x e i) (p i)) along (nhds (h e))) :
    Tendsto (fun i => logHeight (∏ e ∈ s, x e i) (p i)) along (nhds (∑ e ∈ s, h e)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHeight]
  | @insert e s he ih =>
      rw [Finset.sum_insert he]
      refine ((hl e).add ih).congr' (Eventually.of_forall fun i => ?_)
      dsimp only
      rw [Finset.prod_insert he, deficit_log_mul (hx e i) (Finset.prod_pos fun j _ => hx j i)]

/-- The limiting height of a prime power is its exponent rate times the prime's binary logarithm. -/
private theorem deficit_power_limit (F : Profile) (q : ℕ) (n : ℕ → ℕ) (x : ℝ)
    (hn : Tendsto (fun i => (F.f.C i).frac (n i)) along (nhds x)) :
    Tendsto (fun i => logHeight (q^(n i)) (F.f.C i).p) along (nhds (logHeight q 1*x)) := by
  refine (tendsto_const_nhds.mul hn).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [deficit_log_pow]
  simp only [Cycle.frac, logHeight, Nat.cast_one, div_one]
  ring

/-- Strictly ordered logarithmic heights of positive natural numbers imply strict order. -/
private theorem deficit_of_log_lt {x y p : ℕ} (hy : 0 < y) (hp : 0 < p)
    (h : logHeight x p < logHeight y p) : x < y := by
  by_contra! hn
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hn' : (y : ℝ) ≤ x := by exact_mod_cast hn
  apply (not_lt_of_ge ?_) h
  unfold logHeight
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.log_le_log hy' hn') (Real.log_nonneg (by norm_num)))
    (by exact_mod_cast hp.le)

/-- A positive limiting gap absorbs one additional coordinate product at a fixed power. -/
private theorem deficit_power (P V p : ℕ → ℕ) (x y : ℝ) (hp : ∀ i, 0 < p i)
    (hV : ∀ i, 0 < V i)
    (hx : Tendsto (fun i => logHeight (P i) (p i)) along (nhds x))
    (hy : Tendsto (fun i => logHeight (V i) (p i)) along (nhds y)) (hxy : x < y) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ i in along, P i ^ r * P i < V i ^ r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (x/(y-x))
  let r := n+1
  have hr : x/(y-x) < (r : ℝ) := hn.trans_le (by exact_mod_cast Nat.le_succ n)
  have hm := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hr
  have hgap : ((r+1 : ℕ) : ℝ)*x < (r : ℝ)*y := by
    push_cast
    nlinarith [hm]
  obtain ⟨z, hz₁, hz₂⟩ := exists_between hgap
  have hleft := (tendsto_order.mp
    ((tendsto_const_nhds (x := ((r+1 : ℕ) : ℝ))).mul hx)).2 z hz₁
  have hright := (tendsto_order.mp
    ((tendsto_const_nhds (x := (r : ℝ))).mul hy)).1 z hz₂
  refine ⟨r, by omega, ?_⟩
  filter_upwards [hleft, hright] with i hl hu
  rw [← pow_succ]
  apply deficit_of_log_lt (pow_pos (hV i) _) (hp i)
  rw [deficit_log_pow, deficit_log_pow]
  exact hl.trans hu

/-- Counting the marked coordinates gives one gain for each distinct replacement row. -/
private theorem deficit_mark_sum {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K]
    (τ : K → ι) (ht : Function.Injective τ) (u : ℝ) :
    (∑ e : ι, if e ∈ Set.range τ then u else 0) = (Fintype.card K : ℝ)*u := by
  have hfin : (Finset.univ.filter fun e => e ∈ Set.range τ) = Finset.univ.image τ := by
    ext e
    simp [Set.mem_range]
  rw [← Finset.sum_filter, hfin, Finset.sum_const, nsmul_eq_mul,
    Finset.card_image_of_injective _ ht, Finset.card_univ]

/-- A gain exceeding the total state-height contribution forces one fixed integer relation. -/
theorem deficit_relation (hc : SyracuseAmp.integer_cover) (F : Profile) {J C K : Type}
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype K]
    (hdim : 2 ≤ Fintype.card (J × C)) (τ : K → J × C) (ht : Function.Injective τ)
    (L : Matrix (J × C) (J × C) ℤ) (hL : L.det ≠ 0) (Y : J → ℕ → ℕ)
    (hY : ∀ j i, 0 < Y j i) (h : J → ℝ)
    (hy : ∀ j, Tendsto (fun i => logHeight (Y j i) (F.f.C i).p) along (nhds (h j)))
    (a v : C → ℕ → ℕ)
    (ha : ∀ c, ∃ x : ℝ, Tendsto (fun i => (F.f.C i).frac (a c i)) along (nhds x))
    (hv : ∀ c, ∃ x : ℝ, Tendsto (fun i => (F.f.C i).frac (v c i)) along (nhds x))
    (w : ℕ → ℕ) (u : ℝ) (hw : Tendsto (fun i => (F.f.C i).frac (w i)) along (nhds u))
    (hg : (Fintype.card C : ℝ) * (∑ j, h j) < (Fintype.card K : ℝ) * u)
    (hrad : ∀ᶠ i in along, ∀ e : J × C,
      (2:ℤ)^(a e.2 i + if e ∈ Set.range τ then w i else 0) ∣
        L.mulVec (fun z => ((2^(a z.2 i) * 3^(v z.2 i) * Y z.1 i : ℕ) : ℤ)) e) :
    ∃ d : J × C → ℤ, d ≠ 0 ∧ ∀ᶠ i in along,
      (∑ e : J × C, d e * ((2^(a e.2 i) * 3^(v e.2 i) * Y e.1 i : ℕ) : ℤ)) = 0 := by
  classical
  let B (e : J × C) (i : ℕ) : ℕ := 2^(a e.2 i) * 3^(v e.2 i)
  let X (e : J × C) (i : ℕ) : ℕ := B e i * Y e.1 i
  let A (e : J × C) (i : ℕ) := a e.2 i + if e ∈ Set.range τ then w i else 0
  let N (e : J × C) (i : ℕ) : ℕ := 2^(A e i) * 3^(v e.2 i)
  let P (i : ℕ) := ∏ e, X e i
  let V (i : ℕ) := ∏ e, N e i
  have hXp (e i) : 0 < X e i := mul_pos (by dsimp [B]; positivity) (hY e.1 i)
  have hNp (e i) : 0 < N e i := by dsimp [N]; positivity
  have hVp (i) : 0 < V i := Finset.prod_pos fun e _ => hNp e i
  choose ax hax using ha
  choose vx hvx using hv
  let b (e : J × C) := logHeight 2 1*ax e.2 + logHeight 3 1*vx e.2
  have hb (e : J × C) : Tendsto (fun i => logHeight (B e i) (F.f.C i).p) along (nhds (b e)) := by
    refine ((deficit_power_limit F 2 (a e.2) _ (hax e.2)).add
      (deficit_power_limit F 3 (v e.2) _ (hvx e.2))).congr' (Eventually.of_forall fun i => ?_)
    exact (deficit_log_mul (pow_pos (by decide) _) (pow_pos (by decide) _)).symm
  have hX (e : J × C) : Tendsto (fun i => logHeight (X e i) (F.f.C i).p)
      along (nhds (b e+h e.1)) := by
    refine ((hb e).add (hy e.1)).congr' (Eventually.of_forall fun i => ?_)
    exact (deficit_log_mul (by dsimp [B]; positivity) (hY e.1 i)).symm
  have hP := deficit_prod_limit Finset.univ X (fun i => (F.f.C i).p) _ hXp hX
  have hpow2 : logHeight 2 1 = 1 := by
    simp [logHeight, ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have htend (e : J × C) :
      Tendsto (fun i => (F.f.C i).frac (if e ∈ Set.range τ then w i else 0)) along
        (nhds (if e ∈ Set.range τ then u else 0)) := by
    by_cases he : e ∈ Set.range τ
    · simpa only [if_pos he] using hw
    · simp [he, Cycle.frac]
  have hN (e : J × C) : Tendsto (fun i => logHeight (N e i) (F.f.C i).p) along
      (nhds (b e + if e ∈ Set.range τ then u else 0)) := by
    have hA : Tendsto (fun i => (F.f.C i).frac (A e i)) along
        (nhds (ax e.2 + if e ∈ Set.range τ then u else 0)) := by
      simpa only [A, Cycle.frac_add] using (hax e.2).add (htend e)
    have ht' := ((deficit_power_limit F 2 (A e) _ hA).add
      (deficit_power_limit F 3 (v e.2) _ (hvx e.2))).congr'
      (Eventually.of_forall fun i =>
        (deficit_log_mul (p := (F.f.C i).p) (pow_pos (by decide : 0 < (2 : ℕ)) (A e i))
          (pow_pos (by decide : 0 < (3 : ℕ)) (v e.2 i))).symm)
    simpa only [N, b, hpow2, one_mul, add_right_comm (ax e.2)] using ht'
  have hV := deficit_prod_limit Finset.univ N (fun i => (F.f.C i).p) _ hNp hN
  have hsumY : (∑ e : J × C, h e.1) = (Fintype.card C : ℝ) * (∑ j, h j) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.mul_sum]
  have hgap : (∑ e : J × C, (b e + h e.1)) <
      (∑ e : J × C, (b e + if e ∈ Set.range τ then u else 0)) := by
    calc
      _ = (∑ e, b e) + (∑ e : J × C, h e.1) := Finset.sum_add_distrib
      _ < (∑ e, b e) + (∑ e, if e ∈ Set.range τ then u else 0) := by
        rw [hsumY, deficit_mark_sum τ ht]
        exact add_lt_add_right hg _
      _ = _ := Finset.sum_add_distrib.symm
  obtain ⟨r, hr, hpower⟩ := deficit_power P V (fun i => (F.f.C i).p) _ _
    (fun i => (F.f.C i).hp) hVp hP hV hgap
  obtain ⟨T, hT, hcover⟩ := hc (J × C) hdim L 1 hL (by simp) r hr
  have hmax (i) (e : J × C) : X e i ≤ P i := by
    have hop : 0 < ∏ j ∈ Finset.univ.erase e, X j i := Finset.prod_pos fun j _ => hXp j i
    calc
      X e i = 1*X e i := (one_mul _).symm
      _ ≤ (∏ j ∈ Finset.univ.erase e, X j i)*X e i := Nat.mul_le_mul_right _ hop
      _ = P i := Finset.prod_erase_mul _ _ (Finset.mem_univ e)
  have h3 (i) (e : J × C) : (3:ℤ)^(v e.2 i) ∣
      (1 : Matrix (J × C) (J × C) ℤ).mulVec (fun j => (X j i : ℤ)) e := by
    rw [Matrix.one_mulVec]
    dsimp [X, B]
    refine ⟨(2:ℤ)^(a e.2 i) * Y e.1 i, ?_⟩
    ring
  have hchoice : ∀ᶠ i in along, ∃ d : {d // d ∈ T},
      (∑ e : J × C, d.val e * (X e i : ℤ)) = 0 := by
    filter_upwards [hpower, hrad] with i hpow hd
    obtain ⟨d, hdT, hd₀⟩ := hcover (fun e => X e i) (fun e => A e i)
      (fun e => v e.2 i) (P i) (fun e => hXp e i) (hmax i) hd (h3 i) hpow
    exact ⟨⟨d, hdT⟩, hd₀⟩
  obtain ⟨d, hd⟩ := stable_choice _ hchoice
  exact ⟨d.val, hT d.val d.property, hd⟩

end SyracuseRigidity

/-!
# Divisibility of the cleared replacement rows

The common dyadic factor converts the coordinates and the products
on the left side of the relation into integers. The fixed multiplier
clears the rational coefficients of the same left side.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation
open scoped BigOperators Classical

/-- Summing cleared polynomial terms preserves their common integer divisor. -/
private theorem divisor_of_polynomial {F : Profile} {z : F.coeffs} (Q : Poly z)
    (i M D X : ℕ) (s : Monomial F) (m : ℤ)
    (hcoeff : ∀ e ∈ Q.c.support, ∃ c : ℤ, (c : ℚ) = (M : ℚ)*Q.c e)
    (hterm : ∀ e ∈ Q.c.support, ∃ a : ℤ, m ∣ a ∧
      (a : ℚ) = (2 : ℚ)^D * s.rep.eval i * e.rep.eval i) :
    ∃ n : ℤ, m ∣ n ∧ (n : ℚ) =
      (2 : ℚ)^D * (M : ℚ) * s.rep.eval i * Q.eval i * (X : ℚ) := by
  classical
  let S := Q.c.support
  have hscaled (e : S) : ∃ n : ℤ, m ∣ n ∧ (n : ℚ) =
      (2 : ℚ)^D * (M : ℚ) * s.rep.eval i * (Q.c e * e.val.rep.eval i) * (X : ℚ) := by
    obtain ⟨c, hc⟩ := hcoeff e e.property
    obtain ⟨a, hd, ha⟩ := hterm e e.property
    refine ⟨c*a*X, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd c) _, ?_⟩
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hc, ha]
    ring
  choose n hn he using hscaled
  refine ⟨∑ e : S, n e, Finset.dvd_sum (fun e _ => hn e), ?_⟩
  simp only [Int.cast_sum, he, Poly.eval, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_attach S]
  rfl

/-- The integer row evaluates to its cleared rational left side. -/
private theorem divisor_row_value {F : Profile} (r : Relation F) {C : Type} [Fintype C]
    (t : C → Monomial F) (i M D : ℕ) (s : Monomial F) (a : C → ℕ)
    (L : Matrix (r.J × C) (r.J × C) ℤ) (row : r.J × C)
    (hclear : ∀ c, ((2^(a c) * 3^((t c).rep.v i) : ℕ) : ℚ) =
      (2 : ℚ)^D * (t c).rep.eval i)
    (hrow : ∀ j, (∑ c, (L row (j,c) : ℚ) * (t c).rep.eval i) =
      (M : ℚ) * s.rep.eval i * (expand (r.P j)).eval i)
    (hr : (expand r.Q).eval i * (r.X i : ℚ) =
      ∑ j, (expand (r.P j)).eval i * (r.Y j i : ℚ)) :
    ((L.mulVec (fun e => ((2^(a e.2) * 3^((t e.2).rep.v i) * r.Y e.1 i : ℕ) : ℤ)) row : ℤ) : ℚ) =
      (2 : ℚ)^D * (M : ℚ) * s.rep.eval i * (expand r.Q).eval i * (r.X i : ℚ) := by
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [Fintype.sum_prod_type]
  have hcoord (j : r.J) (c : C) : ((2^(a c) * 3^((t c).rep.v i) * r.Y j i : ℕ) : ℚ) =
      (2 : ℚ)^D * (t c).rep.eval i * (r.Y j i : ℚ) := by
    rw [Nat.cast_mul, hclear]
  simp_rw [hcoord]
  calc
    _ = (2 : ℚ)^D * ∑ j, (∑ c, (L row (j,c) : ℚ) * (t c).rep.eval i) * (r.Y j i : ℚ) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun c _ => ?_))
      ring
    _ = (2 : ℚ)^D * ((M : ℚ) * s.rep.eval i) *
        ∑ j, (expand (r.P j)).eval i * (r.Y j i : ℚ) := by
      simp_rw [hrow]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    _ = _ := by rw [← hr]; ring

/-- Cleared selected and unchanged rows give the divisibility and rate hypotheses for the cover. -/
theorem divisors_of_rows (hc : SyracuseAmp.integer_cover) {F : Profile} (r : Relation F)
    {C K : Type} [Fintype C] [DecidableEq C] [Fintype K]
    (hdim : 2 ≤ Fintype.card (r.J × C))
    (t : C → Monomial F) (s : K → Monomial F)
    (j₀ : r.J) (p : Monomial F) (τ : K → C) (hi : Function.Injective τ)
    (hp : ∀ k, t (τ k) = s k * p)
    (u : ℝ) (hu : 0 < u) (hgap : ∀ e ∈ (expand r.Q).c.support, u < F.b * (p.w - e.w))
    (hcost : (Fintype.card C : ℝ) * (∑ j, r.h j) < (Fintype.card K : ℝ) * u)
    (M : ℕ) (L : Matrix (r.J × C) (r.J × C) ℤ) (hL : L.det ≠ 0)
    (hcoeff : ∀ e ∈ (expand r.Q).c.support, ∃ z : ℤ, (z : ℚ) = M * (expand r.Q).c e)
    (hid : ∀ e, (∀ k, e ≠ (j₀,τ k)) → ∀ x : r.J × C → ℤ, L.mulVec x e = x e)
    (hrows : ∀ᶠ i in along, ∀ k j, (∑ c, (L (j₀, τ k) (j,c) : ℚ) * (t c).rep.eval i) =
      (M : ℚ) * (s k).rep.eval i * (expand (r.P j)).eval i) :
    ∃ d : r.J × C → ℤ, d ≠ 0 ∧ ∀ᶠ i in along,
      (∑ e : r.J × C, (d e : ℚ) * (t e.2).rep.eval i * (r.Y e.1 i : ℚ)) = 0 := by
  classical
  let E := (expand r.Q).c.support
  let q (e : E) : Monomial F := e.val
  obtain ⟨D, w, a, ha, hw, hclear, hinner⟩ :=
    clearing t s q p τ hp u hu (fun e => hgap e e.property)
  let v (c : C) (i : ℕ) := (t c).rep.v i
  have hv (c : C) : ∃ x, Tendsto (fun i => (F.f.C i).frac (v c i)) along (nhds x) :=
    ⟨_, (t c).rep.ternary⟩
  let row (k : K) : r.J × C := (j₀,τ k)
  have hrow : Function.Injective row := fun _ _ h => hi (congrArg Prod.snd h)
  let A (i : ℕ) (e : r.J × C) : ℕ := 2^(a e.2 i) * 3^(v e.2 i) * r.Y e.1 i
  have hrad : ∀ᶠ i in along, ∀ e : r.J × C,
      (2:ℤ)^(a e.2 i + if e ∈ Set.range row then w i else 0) ∣
        L.mulVec (fun j => (A i j : ℤ)) e := by
    filter_upwards [hrows, hinner, r.at_indices] with i hrowi hinneri hri
    intro e
    by_cases he : e ∈ Set.range row
    · obtain ⟨k, rfl⟩ := he
      rw [if_pos (Set.mem_range_self k)]
      change (2:ℤ)^(a (τ k) i + w i) ∣ L.mulVec (fun j => (A i j : ℤ)) (row k)
      obtain ⟨n, hn, hval⟩ := divisor_of_polynomial (expand r.Q) i M (D i) (r.X i)
        (s k) ((2:ℤ)^(a (τ k) i + w i)) hcoeff
        (fun j hj => hinneri k ⟨j,hj⟩)
      have hv' := divisor_row_value r t i M (D i) (s k) (fun c => a c i) L (row k)
        (fun c => hclear c i) (hrowi k) hri
      have hEq : L.mulVec (fun j => (A i j : ℤ)) (row k) = n := by
        exact_mod_cast hv'.trans hval.symm
      rwa [hEq]
    · rw [if_neg he, add_zero, hid e (fun k hk => he ⟨k,hk.symm⟩)]
      simp only [A, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨d, hd, hrel⟩ :=
    deficit_relation hc F hdim row hrow L hL r.Y r.hy r.h r.limY a v ha hv w u hw hcost hrad
  refine ⟨d, hd, ?_⟩
  filter_upwards [hrel] with i hri
  have hcast : (∑ e : r.J × C, (d e : ℚ) * (A i e : ℚ)) = 0 := by exact_mod_cast hri
  have hscale : (2 : ℚ)^D i *
      (∑ e : r.J × C, (d e : ℚ) * (t e.2).rep.eval i * (r.Y e.1 i : ℚ)) = 0 := by
    rw [← hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [show (A i e : ℚ) =
      (2 : ℚ)^D i * (t e.2).rep.eval i * (r.Y e.1 i : ℚ) from by
        dsimp only [A, v]
        rw [Nat.cast_mul, hclear]]
    ring
  exact (mul_eq_zero.mp hscale).resolve_left (by positivity)

end SyracuseRigidity

/-!
# Integer pivot rows with a shared denominator

The unreplaced rows are identity rows. The first nonzero coordinate
in the remaining block rules out a kernel vector.
-/

set_option autoImplicit false

namespace SyracuseRigidity

/-- A lower-triangular pivot block with nonzero diagonal has no kernel. -/
private theorem pivot_det {J C K : Type} [Fintype J] [DecidableEq J] [Fintype C]
    [LinearOrder C] (j₀ : J) (τ : K → C) (L : Matrix (J × C) (J × C) ℤ)
    (hd : ∀ k, L (j₀, τ k) (j₀, τ k) ≠ 0)
    (hl : ∀ k c, τ k < c → L (j₀, τ k) (j₀,c) = 0)
    (hi : ∀ i, (∀ k, i ≠ (j₀,τ k)) → ∀ x : J × C → ℤ, L.mulVec x i = x i) :
    L.det ≠ 0 := by
  classical
  intro hz
  obtain ⟨x, hx, hker⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := L)).mpr hz
  have hker' (i : J × C) : L.mulVec x i = 0 := congrFun hker i
  have hvanish (i : J × C) (hn : ∀ k, i ≠ (j₀,τ k)) : x i = 0 :=
    (hi i hn x).symm.trans (hker' i)
  have hother (j : J) (hj : j ≠ j₀) (c : C) : x (j,c) = 0 :=
    hvanish (j,c) (fun _ h => hj (congrArg Prod.fst h))
  let S := Finset.univ.filter (fun c : C => x (j₀,c) ≠ 0)
  have hS : S.Nonempty := by
    by_contra hn
    apply hx
    funext i
    obtain ⟨j,c⟩ := i
    by_cases hj : j = j₀
    · subst j
      by_contra hne
      exact hn ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    · exact hother j hj c
  let c₀ := S.min' hS
  have hc₀ : x (j₀,c₀) ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hbefore (c : C) (hc : c < c₀) : x (j₀,c) = 0 := by
    by_contra hne
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact (not_le_of_gt hc) (S.min'_le c hcS)
  obtain ⟨k, hk⟩ : ∃ k, (j₀,c₀) = (j₀,τ k) := by
    by_contra! hn
    exact hc₀ (hvanish (j₀,c₀) hn)
  have hsum : L.mulVec x (j₀,c₀) = L (j₀,c₀) (j₀,c₀) * x (j₀,c₀) := by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_eq_single (j₀,c₀)
    · intro i _ hne
      obtain ⟨j,c⟩ := i
      by_cases hj : j = j₀
      · subst j
        have hcc : c ≠ c₀ := fun he => hne (congrArg (Prod.mk j₀) he)
        rcases lt_or_gt_of_ne hcc with hlt | hgt
        · rw [hbefore c hlt, mul_zero]
        · have hcoord : c₀ = τ k := congrArg Prod.snd hk
          have hlt' : τ k < c := hcoord ▸ hgt
          change L (j₀,c₀) (j₀,c) * x (j₀,c) = 0
          rw [hk, hl k c hlt', zero_mul]
      · rw [hother j hj c, mul_zero]
    · simp
  have hdiag : L (j₀,c₀) (j₀,c₀) ≠ 0 := by rw [hk]; exact hd k
  exact (mul_ne_zero hdiag hc₀) (hsum.symm.trans (hker' (j₀,c₀)))

/-- Clear the pivot rows and the extra coefficients by the same positive integer. -/
theorem pivot_matrix {J C K E : Type} [Fintype J] [DecidableEq J] [Fintype C]
    [LinearOrder C] [Fintype K] [Fintype E] (j₀ : J) (τ : K → C)
    (ht : Function.Injective τ) (R : K → J → C → ℚ) (Q : E → ℚ)
    (hd : ∀ k, R k j₀ (τ k) ≠ 0) (hl : ∀ k c, τ k < c → R k j₀ c = 0) :
    ∃ (m : ℕ) (L : Matrix (J × C) (J × C) ℤ), 0 < m ∧ L.det ≠ 0 ∧
      (∀ e, ∃ z : ℤ, (z : ℚ) = m * Q e) ∧
      (∀ k j c, (L (j₀, τ k) (j,c) : ℚ) = m * R k j c) ∧
      (∀ i, (∀ k, i ≠ (j₀,τ k)) → ∀ x : J × C → ℤ, L.mulVec x i = x i) := by
  classical
  let values : (K × J × C) ⊕ E → ℚ := Sum.elim (fun p => R p.1 p.2.1 p.2.2) Q
  obtain ⟨m, hm, entries, hentries⟩ := SyracuseAmp.clear_vector values
  let L : Matrix (J × C) (J × C) ℤ := fun i j =>
    if h : ∃ k, i = (j₀,τ k) then entries (Sum.inl (Classical.choose h,j.1,j.2))
    else (1 : Matrix (J × C) (J × C) ℤ) i j
  have hpivot (k : K) (j : J) (c : C) : (L (j₀,τ k) (j,c) : ℚ) = m*R k j c := by
    have he : ∃ k', (j₀,τ k) = (j₀,τ k') := ⟨k,rfl⟩
    have hk : k = Classical.choose he := ht (congrArg Prod.snd (Classical.choose_spec he))
    dsimp only [L]
    rw [dif_pos he, ← hk]
    exact hentries (Sum.inl (k,j,c))
  have hidentity (i : J × C) (hi : ∀ k, i ≠ (j₀,τ k)) (x : J × C → ℤ) :
      L.mulVec x i = x i := by
    have hn : ¬ ∃ k, i = (j₀,τ k) := by
      rintro ⟨k,hk⟩
      exact hi k hk
    calc
      _ = (1 : Matrix (J × C) (J × C) ℤ).mulVec x i := by
        unfold Matrix.mulVec dotProduct
        apply Finset.sum_congr rfl
        intro j _
        simp only [L, dif_neg hn]
      _ = _ := by rw [Matrix.one_mulVec]
  have hdiag (k : K) : L (j₀,τ k) (j₀,τ k) ≠ 0 := by
    intro h
    have he := hpivot k j₀ (τ k)
    rw [h, Int.cast_zero] at he
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (hd k)) he.symm
  have habove (k : K) (c : C) (hk : τ k < c) : L (j₀,τ k) (j₀,c) = 0 := by
    have he : (L (j₀,τ k) (j₀,c) : ℚ) = 0 := by rw [hpivot, hl k c hk, mul_zero]
    exact_mod_cast he
  refine ⟨m, L, hm, pivot_det j₀ τ L hdiag habove hidentity, ?_, hpivot, hidentity⟩
  intro e
  exact ⟨entries (Sum.inr e), hentries (Sum.inr e)⟩

end SyracuseRigidity

/-!
# Rows from monomial products

Multiplying a coefficient by an inner monomial places each term in
its unique outer column. The largest term in the distinguished
block gives a triangular pivot block. One integer clears all row
coefficients and the coefficients on the other side of the relation.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- Construct the integral replacement rows and identify their rational evaluations. -/
theorem rows {F : Profile} (r : Relation F) {C K : Type} [Fintype C] [LinearOrder C] [Fintype K]
    (t : C → Monomial F) (s : K → Monomial F) (ht : StrictMono t)
    (j₀ : r.J) (p : Monomial F) (τ : K → C) (hi : Function.Injective τ)
    (hp : ∀ k, t (τ k) = s k * p) (hp₀ : p ∈ (expand (r.P j₀)).c.support)
    (hm : ∀ m ∈ (expand (r.P j₀)).c.support, m ≤ p)
    (hprod : ∀ k j, ∀ x ∈ (expand (r.P j)).c.support, ∃ c, t c = s k * x) :
    ∃ (M : ℕ) (L : Matrix (r.J × C) (r.J × C) ℤ), 0 < M ∧ L.det ≠ 0 ∧
      (∀ e ∈ (expand r.Q).c.support, ∃ z : ℤ, (z : ℚ) = M * (expand r.Q).c e) ∧
      (∀ i, (∀ k, i ≠ (j₀,τ k)) → ∀ x : r.J × C → ℤ, L.mulVec x i = x i) ∧
      ∀ᶠ i in along, ∀ k j, (∑ c, (L (j₀, τ k) (j,c) : ℚ) * (t c).rep.eval i) =
        (M : ℚ) * (s k).rep.eval i * (expand (r.P j)).eval i := by
  classical
  choose a ha hae using fun (k : K) (x : Monomial F) => Monomial.product_factor (s k) x
  let P (j : r.J) := expand (r.P j)
  let R (k : K) (j : r.J) (c : C) : ℚ :=
    ∑ x ∈ (P j).c.support, if t c = s k*x then (P j).c x*a k x else 0
  have hdiag (k : K) : R k j₀ (τ k) ≠ 0 := by
    change (∑ x ∈ (P j₀).c.support,
      if t (τ k) = s k*x then (P j₀).c x*a k x else 0) ≠ 0
    rw [Finset.sum_eq_single p]
    · rw [if_pos (hp k)]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₀) (ha k p).ne'
    · intro x _ hne
      rw [if_neg]
      intro h
      exact hne (Monomial.mul_inj (s k) (h.symm.trans (hp k)))
    · exact fun h => (h hp₀).elim
  have habove (k : K) (c : C) (hc : τ k < c) : R k j₀ c = 0 := by
    unfold R
    apply Finset.sum_eq_zero
    intro x hx
    have hmono : Monotone (fun y : Monomial F => s k*y) :=
      (show StrictMono (fun y : Monomial F => s k*y) from fun _ _ h => Monomial.mul_lt (s k) h).monotone
    rw [if_neg]
    intro he
    have hle := hmono (hm x hx)
    change s k*x ≤ s k*p at hle
    rw [← he, ← hp k] at hle
    exact (not_le_of_gt (ht hc)) hle
  let Q (e : ↥(expand r.Q).c.support) := (expand r.Q).c (e : Monomial F)
  obtain ⟨M, L, hM, hdet, hQ, hL, hid⟩ := pivot_matrix j₀ τ hi R Q hdiag habove
  refine ⟨M, L, hM, hdet, fun e he => hQ ⟨e, he⟩, hid, ?_⟩
  have hproduct : ∀ᶠ i in along, ∀ (k : K) (j : r.J) (x : ↥(P j).c.support),
      (s k).rep.eval i * (x : Monomial F).rep.eval i =
        a k x * (s k*(x : Monomial F)).rep.eval i := by
    apply Filter.eventually_all.mpr
    intro k
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro x
    exact hae k x
  filter_upwards [hproduct] with i hpi
  intro k j
  have hcolumn (x : Monomial F) (hx : x ∈ (P j).c.support) :
      (∑ c : C, (if t c = s k*x then (P j).c x*a k x else 0)*(t c).rep.eval i) =
        (P j).c x * ((s k).rep.eval i * x.rep.eval i) := by
    obtain ⟨c, hc⟩ := hprod k j x hx
    rw [Finset.sum_eq_single c]
    · rw [if_pos hc, hc, mul_assoc, hpi k j ⟨x,hx⟩]
    · intro d _ hne
      have hn : ¬ t d = s k*x := fun hd => hne (ht.injective (hd.trans hc.symm))
      rw [if_neg hn, zero_mul]
    · simp
  change (∑ c : C, (L (j₀, τ k) (j,c) : ℚ) * (t c).rep.eval i) =
    (M : ℚ) * (s k).rep.eval i * (P j).eval i
  calc
    _ = (M : ℚ) * ∑ c : C, R k j c * (t c).rep.eval i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [hL, mul_assoc]
    _ = (M : ℚ) * ∑ x ∈ (P j).c.support,
        ∑ c : C, (if t c = s k*x then (P j).c x*a k x else 0)*(t c).rep.eval i := by
      congr 1
      unfold R
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      rw [mul_assoc]
      apply congrArg (fun z : ℚ => (M : ℚ)*z)
      rw [Poly.eval, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [hcolumn x hx]
      ring

end SyracuseRigidity

/-!
# The fixed integer relation from the dyadic gain

The row construction supplies a nonsingular integer matrix and
a multiplier that clears all coefficients at the selected rows.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- An excess dyadic gain forces a persistent relation on the outer monomial coordinates. -/
theorem divisors (hc : SyracuseAmp.integer_cover) {F : Profile} (r : Relation F)
    {C K : Type} [Fintype C] [LinearOrder C] [Fintype K]
    (hdim : 2 ≤ Fintype.card (r.J × C))
    (t : C → Monomial F) (s : K → Monomial F) (ht : StrictMono t)
    (j₀ : r.J) (p : Monomial F) (τ : K → C) (hi : Function.Injective τ)
    (hp : ∀ k, t (τ k) = s k * p) (hp₀ : p ∈ (expand (r.P j₀)).c.support)
    (hm : ∀ m ∈ (expand (r.P j₀)).c.support, m ≤ p)
    (hprod : ∀ k j, ∀ x ∈ (expand (r.P j)).c.support, ∃ c, t c = s k * x)
    (u : ℝ) (hu : 0 < u) (hgap : ∀ e ∈ (expand r.Q).c.support, u < F.b * (p.w - e.w))
    (hcost : (Fintype.card C : ℝ) * (∑ j, r.h j) < (Fintype.card K : ℝ) * u) :
    ∃ d : r.J × C → ℤ, d ≠ 0 ∧ ∀ᶠ i in along,
      (∑ e : r.J × C, (d e : ℚ) * (t e.2).rep.eval i * (r.Y e.1 i : ℚ)) = 0 := by
  obtain ⟨M, L, _, hL, hcoeff, hid, hrows⟩ :=
    rows r t s ht j₀ p τ hi hp hp₀ hm hprod
  exact divisors_of_rows hc r hdim t s j₀ p τ hi hp u hu hgap hcost M L hL hcoeff hid hrows

end SyracuseRigidity

/-!
# Excluding exceptional relations on the lower states
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- Distinct monomial classes and independent lower states preclude an integer relation. -/
theorem Relation.no_exception {F : Profile} (r : Relation F) {C : Type} [Fintype C]
    (t : C → Monomial F) (ht : Function.Injective t) (d : r.J × C → ℤ) (hd : d ≠ 0)
    (he : ∀ᶠ i in along, (∑ e : r.J × C, (d e : ℚ) * (t e.2).rep.eval i *
      (r.Y e.1 i : ℚ)) = 0) : False := by
  classical
  let row (j : r.J) (i : ℕ) : ℚ := ∑ k, (d (j,k) : ℚ) * (t k).rep.eval i
  let c (j : r.J) : F.coeffs := ⟨seq (row j), by
    unfold row
    rw [sum_seq]
    apply Subring.sum_mem
    intro k _
    change seq ((fun _ => (d (j,k) : ℚ)) * (t k).rep.eval) ∈ F.coeffs
    rw [map_mul]
    exact F.coeffs.mul_mem (scalar_mem F _) (t k).rep.mem⟩
  have hsum : (∑ j, (c j : Value) * state (r.Y j)) = 0 := by
    calc
      (∑ j, (c j : Value) * state (r.Y j)) =
          ∑ j, seq (fun i => row j i * (r.Y j i : ℚ)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (map_mul seq (row j) (fun i => (r.Y j i : ℚ))).symm
      _ = seq (fun i => ∑ j, row j i * (r.Y j i : ℚ)) := (sum_seq _ _).symm
      _ = 0 := by
        rw [← map_zero seq]
        apply seq_eq.mpr
        filter_upwards [he] with i hi
        rw [Fintype.sum_prod_type] at hi
        simp only [row, Finset.sum_mul]
        exact hi
  apply hd
  funext e
  have hz : seq (row e.1) = 0 :=
    congrArg F.coeffs.subtype (r.indep c hsum e.1)
  have hr : ∀ᶠ i in along, row e.1 i = 0 :=
    seq_eq.mp (hz.trans (map_zero seq).symm)
  exact_mod_cast classes_independent t ht (fun k => (d (e.1,k) : ℚ)) hr e.2

end SyracuseRigidity

/-!
# A coarse comparison bound at arbitrary disagreement count

A common stretch gives a ternary divisor at its end. Forward height
growth then bounds the length of the stretch in terms of its start.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation

/-- The initial height budget bounds every subsequent height at dyadic rate. -/
private theorem dyadic_state (C : Cycle) (i : ℕ) : C.X i ≤ 2^(C.B+i) := by
  calc
    _ ≤ C.X i+C.K := Nat.le_add_right _ _
    _ ≤ 2^i*(C.X 0+C.K) := by simpa only [zero_add] using C.state_growth 0 i
    _ ≤ 2^i*2^C.B := Nat.mul_le_mul_left _ C.hlow
    _ = _ := by rw [← pow_add, Nat.add_comm i C.B]

/-- A matched stretch has length at most twice its starting dyadic height budget. -/
private theorem matched_length (C : Cycle) (s i L : ℕ) (hs : 0 < s) (hlt : s < C.p)
    (hmatch : ∀ j < L, C.e (i+j) = C.e (i+j+s)) :
    L ≤ 2*(C.B+i+s) := by
  have hd := C.matching_past_dvd i s L hmatch
  have hdist := Nat.le_of_dvd (Nat.dist_pos_of_ne (C.hneq (i+L) s hs hlt)) hd
  have hfirst : C.X (i+L) ≤ 2^(C.B+i+s+L) :=
    (dyadic_state C (i+L)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsecond : C.X (i+L+s) ≤ 2^(C.B+i+s+L) := by
    simpa only [Nat.add_assoc, Nat.add_comm L s] using dyadic_state C (i+L+s)
  have hbound : (3 : ℕ)^L ≤ 2^(C.B+i+s+L) := by
    rcases le_total (C.X (i+L)) (C.X (i+L+s)) with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hdist
      exact hdist.trans ((Nat.sub_le _ _).trans hsecond)
    · rw [Nat.dist_eq_sub_of_le_right h] at hdist
      exact hdist.trans ((Nat.sub_le _ _).trans hfirst)
  have hpow : (2 : ℕ)^(3*L) ≤ 2^((C.B+i+s+L)*2) := by
    calc
      _ = (2^3)^L := pow_mul _ _ _
      _ ≤ (3^2)^L := Nat.pow_le_pow_left (by decide) _
      _ = (3^L)^2 := pow_right_comm _ _ _
      _ ≤ (2^(C.B+i+s+L))^2 := Nat.pow_le_pow_left hbound _
      _ = _ := (pow_mul _ _ _).symm
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  omega

/-- Counting disagreements on a prefix bounds its length by repeated stretch estimates. -/
private theorem prefix_charge (C : Cycle) (s : ℕ) (hs : 0 < s) (hlt : s < C.p)
    (n : ℕ) : n+(C.B+s) ≤
      4^(((Finset.range n).filter (fun j => C.e j ≠ C.e (j+s))).card+1)*(C.B+s) := by
  let F (n : ℕ) := (Finset.range n).filter (fun j => C.e j ≠ C.e (j+s))
  change n+(C.B+s) ≤ 4^((F n).card+1)*(C.B+s)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hne : (F n).Nonempty
    · let j := (F n).max' hne
      have hjM : j ∈ F n := (F n).max'_mem hne
      have hj : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hjM).1
      have hsplit : F n = insert j (F j) := by
        ext k
        constructor
        · intro hk
          rcases lt_or_eq_of_le ((F n).le_max' k hk) with hlt' | heq
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hlt', (Finset.mem_filter.mp hk).2⟩)
          · exact Finset.mem_insert.mpr (Or.inl heq)
        · intro hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hjM
          · obtain ⟨hkj, hdiff⟩ := Finset.mem_filter.mp hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hkj).trans hj), hdiff⟩
      have hcard : (F n).card = (F j).card+1 := by
        rw [hsplit, Finset.card_insert_of_notMem]
        exact fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
      have htail : n-(j+1) ≤ 2*(C.B+(j+1)+s) := by
        apply matched_length C s (j+1) (n-(j+1)) hs hlt
        intro k hk
        by_contra hdiff
        have hmem : j+1+k ∈ F n := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hdiff⟩
        have hmax := (F n).le_max' _ hmem
        omega
      have hprev := ih j hj
      have hfour : 4 ≤ 4^((F j).card+1)*(C.B+s) := by
        have hpow : (4 : ℕ)^1 ≤ 4^((F j).card+1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hs' : 1 ≤ C.B+s := by omega
        simpa only [pow_one, mul_one] using Nat.mul_le_mul hpow hs'
      rw [hcard, pow_succ]
      have hlast : (4:ℕ)^((F j).card+1)*4*(C.B+s) =
          4*(4^((F j).card+1)*(C.B+s)) := by ring
      rw [hlast]
      omega
    · have hempty : F n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hfirst : n ≤ 2*(C.B+0+s) := by
        apply matched_length C s 0 n hs hlt
        intro j hj
        by_contra hdiff
        have hm : j ∈ F n := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj, by simpa only [zero_add] using hdiff⟩
        exact hne ⟨j, hm⟩
      rw [hempty, Finset.card_empty, zero_add, pow_one]
      omega

/-- The shorter circular direction gives a coarse lag bound for every cycle. -/
theorem coarse_lag (C : Cycle) (s : ℕ) (hs : 0 < s) (hlt : s < C.p) :
    C.p ≤ 4^(C.d s+1)*(C.B+min s (C.p-s)) := by
  have hlimit (u : ℕ) (hu : 0 < u) (hup : u < C.p) :
      C.p ≤ 4^(C.d u+1)*(C.B+u) := by
    have h := prefix_charge C u hu hup C.p
    exact (Nat.le_add_right _ _).trans h
  rcases le_total s (C.p-s) with h | h
  · rw [min_eq_left h]
    exact hlimit s hs hlt
  · rw [min_eq_right h, ← C.distance_reverse s hlt.le]
    exact hlimit (C.p-s) (by omega) (by omega)

end SyracuseRigidity

/-!
# Irrationality of the limiting shift

Every fixed multiple is eventually proper. Its disagreement count
stays bounded, so a return arbitrarily close to an integer would
contradict the cyclic growth estimate.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- Distance to the nearest endpoint of the period bounds the error
from every integer. -/
theorem Cycle.short_arc (C : Cycle) (i : ℕ) (l : ℤ) :
    C.frac (min (i%C.p) (C.p-i%C.p)) ≤ |C.frac i-l| := by
  let r := i % C.p
  let a := i / C.p
  have h : C.frac i = C.frac r + a := by
    have he : r + a*C.p = i := by
      dsimp only [r, a]
      rw [Nat.mul_comm, Nat.mod_add_div]
    have hh := congrArg C.frac he
    rw [C.frac_add, C.frac_mul, C.frac_period, mul_one] at hh
    exact hh.symm
  by_cases ha : l ≤ (a : ℤ)
  · have h' : (l : ℝ) ≤ a := by exact_mod_cast ha
    apply le_trans (C.frac_le.mpr (min_le_left _ _))
    apply le_trans _ (le_abs_self _)
    rw [h]
    change C.frac r ≤ _
    linarith only [h']
  · have h' : (a : ℝ)+1 ≤ l := by exact_mod_cast (show (a : ℤ)+1 ≤ l by omega)
    apply le_trans (C.frac_le.mpr (min_le_right _ _))
    apply le_trans _ (neg_le_abs _)
    have he : C.frac (C.p-r)+C.frac r = 1 := by
      rw [← C.frac_add, Nat.sub_add_cancel (Nat.mod_lt i C.hp).le, C.frac_period]
    rw [h]
    change C.frac (C.p-r) ≤ _
    linarith only [he, h']

namespace Family

variable {d : ℕ}

/-- A fixed positive multiple cannot converge to an integer. -/
private theorem positive_aperiodic (f : Family d) (k : ℕ) (hk : 0 < k) (l : ℤ) :
    (k : ℝ) * f.α ≠ l := by
  intro he
  let A : ℕ := 2^(k*d)
  have ht : Tendsto (fun i => (A : ℝ) * ((f.C i).frac (f.C i).B +
      |(k : ℝ) * (f.C i).frac (f.t i) - (l : ℝ)|)) along (nhds 0) := by
    have ht := tendsto_const_nhds (x := (A : ℝ)) |>.mul
      (f.hB.add (((tendsto_const_nhds (x := (k : ℝ))).mul f.htend).sub
        (tendsto_const_nhds (x := (l : ℝ)))).abs)
    simpa only [he, sub_self, abs_zero, zero_add, mul_zero] using ht
  have hs := (tendsto_order.mp ht).2 1 zero_lt_one
  have ho := f.horder.eventually (eventually_gt_atTop k)
  obtain ⟨i, hsmall, horder⟩ := (hs.and ho).exists
  let C := f.C i
  let t := f.t i
  let s := (k*t)%C.p
  have hpos : 0 < s := C.short_multiple t k hk horder
  have hbound := f.hlag i s hpos (Nat.mod_lt _ C.hp)
  have hdist : C.d s ≤ k*d := (C.distance_mul t k).trans (Nat.mul_le_mul_left k (f.hcount i))
  have hr : C.p ≤ A*(C.B + min s (C.p-s)) :=
    hbound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hdist))
  have hc := C.frac_le.mpr hr
  rw [C.frac_period, C.frac_mul, C.frac_add] at hc
  have hmin := C.short_arc (k*t) l
  rw [C.frac_mul] at hmin
  apply (not_le_of_gt hsmall)
  exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right hmin _) (by positivity))

/-- Every nonzero integer multiple of the limiting phase avoids the integers. -/
theorem irrational_shift (f : Family d) : aperiodic f.α := by
  intro m l hm he
  rcases lt_or_gt_of_ne hm with h | h
  · apply f.positive_aperiodic (-m).toNat (by omega) (-l)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -m), Int.cast_neg,
      Int.cast_neg, neg_mul, he]
  · apply f.positive_aperiodic m.toNat (by omega) l
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg h.le]

/-- The limit is in the open unit interval. -/
theorem interior (f : Family d) : 0 < f.α ∧ f.α < 1 := by
  have hlo : 0 ≤ f.α := ge_of_tendsto f.htend
    (Eventually.of_forall fun i => (f.C i).frac_nonneg _)
  have hhi : f.α ≤ 1 := le_of_tendsto f.htend (Eventually.of_forall fun i => by
    exact ((f.C i).frac_le.mpr (f.ht i).2.le).trans_eq (f.C i).frac_period)
  have ha := f.irrational_shift 1 0 one_ne_zero
  have hb := f.irrational_shift 1 1 one_ne_zero
  norm_num at ha hb
  exact ⟨lt_of_le_of_ne hlo (Ne.symm ha), lt_of_le_of_ne hhi hb⟩

end Family
end SyracuseRotation

/-!
# A sequence from failure of the growing-order bound

A hypothetical sequence violating every order-versus-height bound
has an irrational limiting direction and therefore supplies a series.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open Filter SyracuseRotation

/-- A family with growing orders and a small height ratio has no integral limiting multiple. -/
private theorem irrational_direction {D : ℕ} (C : ℕ → Cycle) (t : ℕ → ℕ) (α : ℝ)
    (hB : Tendsto (fun i => (C i).frac (C i).B) along (nhds 0))
    (hα : Tendsto (fun i => (C i).frac (t i)) along (nhds α))
    (hd : ∀ i, (C i).d (t i) ≤ D) (ho : ∀ i, i < (C i).order (t i)) :
    aperiodic α := by
  have hpos (k : ℕ) (hk : 0 < k) (l : ℤ) : (k : ℝ)*α ≠ l := by
    intro he
    let A : ℕ := 4^(k*D+1)
    have hlim : Tendsto (fun i => (A : ℝ) * ((C i).frac (C i).B +
        |(k : ℝ)*(C i).frac (t i)-(l : ℝ)|)) along (nhds 0) := by
      have hh := (tendsto_const_nhds (x := (A : ℝ))).mul
        (hB.add (((tendsto_const_nhds (x := (k : ℝ))).mul hα).sub
          (tendsto_const_nhds (x := (l : ℝ)))).abs)
      simpa only [he, sub_self, abs_zero, zero_add, mul_zero] using hh
    have hsmall := (tendsto_order.mp hlim).2 1 zero_lt_one
    have hlarge : ∀ᶠ i in along, k < (C i).order (t i) := by
      have htail : ∀ᶠ i in along, k ≤ i := along_le (eventually_ge_atTop k)
      exact htail.mono (fun i hi => hi.trans_lt (ho i))
    obtain ⟨i, hi, horder⟩ := (hsmall.and hlarge).exists
    let s := (k*t i)%(C i).p
    have hs : 0 < s := (C i).short_multiple (t i) k hk horder
    have hdist : (C i).d s ≤ k*D :=
      ((C i).distance_mul (t i) k).trans (Nat.mul_le_mul_left k (hd i))
    have hbound : (C i).p ≤ A*((C i).B + min s ((C i).p-s)) :=
      (coarse_lag (C i) s hs (Nat.mod_lt _ (C i).hp)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    have hn := (C i).frac_le.mpr hbound
    rw [(C i).frac_period, (C i).frac_mul, (C i).frac_add] at hn
    have hmin := (C i).short_arc (k*t i) l
    rw [(C i).frac_mul] at hmin
    exact (not_le_of_gt hi) (hn.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hmin _) (by positivity)))
  intro m l hm he
  rcases lt_or_gt_of_ne hm with h | h
  · apply hpos (-m).toNat (by omega) (-l)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -m), Int.cast_neg,
      Int.cast_neg, neg_mul, he]
  · apply hpos m.toNat (by omega) l
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg h.le]

/-- If the period dominates growing multiples of height, normalized height tends to zero. -/
private theorem small_height {C : ℕ → Cycle} (hc : ∀ i, (i+1)*(C i).B ≤ (C i).p) :
    Tendsto (fun i => (C i).frac (C i).B) along (nhds 0) := by
  have hratio (i : ℕ) : (C i).frac (C i).B ≤ (1 : ℝ)/((i+1 : ℕ) : ℝ) := by
    unfold Cycle.frac
    apply (div_le_div_iff₀ (by exact_mod_cast (C i).hp)
      (by positivity : (0 : ℝ) < ((i+1 : ℕ) : ℝ))).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast hc i
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro u hu
    exact Eventually.of_forall (fun i => hu.trans_le ((C i).frac_nonneg _))
  · intro u hu
    obtain ⟨N, hN⟩ := exists_nat_gt (1/u)
    have htail : ∀ᶠ i in along, N ≤ i := along_le (eventually_ge_atTop N)
    filter_upwards [htail] with i hi
    have hi' : (N : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast hi.trans (Nat.le_succ i)
    have hmul := (div_lt_iff₀ hu).mp (hN.trans_le hi')
    exact (hratio i).trans_lt ((div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm]))

/-- Emptiness of the series implies a uniform bound on order versus relative height. -/
theorem order_of_empty (D : ℕ) (h : ∀ _ : Series D, False) :
    ∃ R : ℕ, 0 < R ∧ ∀ (C : Cycle) (t : ℕ), 0 < t → t < C.p →
      C.d t ≤ D → R < C.order t → C.p < R*C.B := by
  classical
  by_contra! hnone
  have hchoice (i : ℕ) : ∃ (C : Cycle) (t : ℕ), 0 < t ∧ t < C.p ∧
      C.d t ≤ D ∧ i+1 < C.order t ∧ (i+1)*C.B ≤ C.p :=
    hnone (i+1) (by omega)
  choose C t ht htp hd ho hc using hchoice
  have horder (i : ℕ) : i < (C i).order (t i) := (Nat.lt_succ_self i).trans (ho i)
  have hperiod : Tendsto (fun i => (C i).p) along atTop := by
    apply tendsto_atTop.mpr
    intro n
    have hn : ∀ᶠ i in along, n ≤ i := along_le (eventually_ge_atTop n)
    exact hn.mono (fun i hi =>
      (hi.trans (horder i).le).trans (Nat.div_le_self _ _))
  have hB := small_height hc
  obtain ⟨α, _, hα⟩ := along_limit (fun i => (C i).frac (t i)) 0 1
    (Eventually.of_forall fun i => ⟨(C i).frac_nonneg _,
      (((C i).frac_le).mpr (htp i).le).trans_eq (C i).frac_period⟩)
  exact h ⟨C, t, α, hperiod, hB, fun i => ⟨ht i, htp i⟩, hd, horder, hα,
    irrational_direction C t α hB hα hd horder⟩

end SyracuseRigidity

/-!
# Growing-order exclusion for any fixed number of changed letters

The independent lower states cannot satisfy the integer relation
forced by the dyadic gain. Consequently no vanishing-height family
with growing translation order can exist.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation

/-- A box supplies an integer relation inconsistent with lower independence. -/
theorem Box.impossible (hc : SyracuseAmp.integer_cover) {F : Profile}
    {r : Relation F} (b : Box r) : False := by
  let t (c : ↥b.T) := c.val
  let s (k : ↥b.S) := k.val
  have ht : StrictMono t := fun _ _ h => h
  have hp₀ : r.right b.j ∈ (expand (r.P b.j)).c.support :=
    (expand (r.P b.j)).top_mem (r.p_ne b.j)
  have hm (m : Monomial F) (h : m ∈ (expand (r.P b.j)).c.support) : m ≤ r.right b.j :=
    Finset.le_max' _ _ h
  have hprod (k : ↥b.S) (j : r.J) (x : Monomial F)
      (hx : x ∈ (expand (r.P j)).c.support) : ∃ c, t c = s k * x :=
    ⟨⟨s k * x, b.step _ k.property j x hx⟩, rfl⟩
  obtain ⟨d, hd, he⟩ := divisors hc r b.dim t s ht b.j (r.right b.j) b.col b.col_injective
    (fun _ => rfl) hp₀ hm hprod b.u b.hu b.hgap b.cost
  exact r.no_exception t ht.injective d hd he

/-- The finite-cover consequence of the subspace theorem rules out every profile. -/
theorem no_profile (hc : SyracuseAmp.integer_cover) (F : Profile) : False := by
  obtain ⟨r⟩ := relation_exists F
  obtain ⟨b⟩ := r.box
  exact b.impossible hc

/-- The corrected clock would turn any limiting family into a forbidden profile. -/
theorem no_series (hc : SyracuseAmp.integer_cover) {D : ℕ} (f : Series D) : False := by
  obtain ⟨η, b, h⟩ := regular_exists f
  exact no_profile hc ⟨D, f, η, b, h⟩

/-- For a fixed change budget, sufficiently large order forces a linear initial charge. -/
theorem growing_order (hs : SyracuseSparse.subspace) (D : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (C : Cycle) (t : ℕ), 0 < t → t < C.p →
      C.d t ≤ D → R < C.order t → C.p < R*C.B :=
  order_of_empty D (no_series (SyracuseAmp.integer_of_subspace hs))

end SyracuseRigidity

/-!
# A common subgroup for lags of bounded order

Every shift with order at most a fixed bound lies in the kernel
of multiplication by the factorial of that bound. There are at
most as many residues in the kernel as the multiplier.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation

/-- A positive multiple of the order gives a full number of laps. -/
theorem order_annihilates (C : Cycle) (t N : ℕ) (h : C.order t ∣ N) : C.p ∣ N*t := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left t C.p
  have he : C.order t * Nat.gcd t C.p = C.p :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right t C.p)
  refine ⟨a*b, ?_⟩
  calc
    N*t = (C.order t*a)*(Nat.gcd t C.p*b) := congrArg₂ (· * ·) ha hb
    _ = (C.order t*Nat.gcd t C.p)*(a*b) := by ac_rfl
    _ = C.p*(a*b) := by rw [he]

/-- The order cannot exceed a positive multiplier annihilating a lag. -/
theorem order_le (C : Cycle) (t N : ℕ) (hn : 0 < N) (h : C.p ∣ N*t) :
    C.order t ≤ N := by
  by_contra! hlt
  have hh := C.short_multiple t N hn hlt
  rw [Nat.mod_eq_zero_of_dvd h] at hh
  exact Nat.lt_irrefl _ hh

/-- One multiplier works for every lag below the order threshold. -/
theorem common_multiple (C : Cycle) (t H : ℕ) (h : C.order t ≤ H) :
    C.p ∣ H.factorial*t := by
  have hpos : 0 < C.order t := Nat.div_pos
    (Nat.le_of_dvd C.hp (Nat.gcd_dvd_right t C.p)) (Nat.gcd_pos_of_pos_right t C.hp)
  exact order_annihilates C t _ (Nat.dvd_factorial hpos h)

/-- A set of residues in the kernel of a positive multiplier has bounded cardinality. -/
theorem kernel_card (p N : ℕ) (hp : 0 < p) (hn : 0 < N) (s : Finset ℕ)
    (hl : ∀ t ∈ s, t < p) (hd : ∀ t ∈ s, p ∣ N*t) : s.card ≤ N := by
  let f : ℕ → ℕ := fun t => N*t/p
  have he (t : ℕ) (ht : t ∈ s) : f t * p = N*t := Nat.div_mul_cancel (hd t ht)
  have hi : Set.InjOn f s := by
    intro a ha b hb hab
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [← he _ ha, ← he _ hb, hab]
  have hs : s.image f ⊆ Finset.range N := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
      (Nat.mul_lt_mul_of_pos_left (hl _ ht) hn))
  simpa only [Finset.card_image_of_injOn hi, Finset.card_range] using Finset.card_le_card hs

end SyracuseRigidity

/-!
# Simultaneous restrictions on proper shifts

A single integer annihilates every shift of small distance.
Conversely every nonidentity shift it annihilates must have at
least four exceptional columns. Both conclusions hold below one
common linear charge threshold.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation

/-- Annihilation and the column count together give eight changes at every proper lag. -/
private theorem changes_eight (C : Cycle) (t N : ℕ)
    (ha : C.d t ≤ 7 → C.p ∣ N*t)
    (hc : C.p ∣ N*t → 4 ≤ (C.exceptions t (Nat.gcd t C.p)).card) : 8 ≤ C.d t := by
  by_contra! h
  have hh := hc (ha (by omega))
  have hm := (C.columns_spec t _ (Nat.gcd_pos_of_pos_right t C.hp) rfl).2.1
  omega

/-- One finite subgroup contains all shifts at any prescribed bounded distance. -/
theorem common_kernel (hs : SyracuseSparse.subspace) (A : ℕ) :
    ∃ N R : ℕ, 0 < N ∧ A.factorial ∣ N ∧ 0 < R ∧
      ∀ C : Cycle, R*C.B ≤ C.p → ∀ t : ℕ, 0 < t → t < C.p →
        8 ≤ C.d t ∧ (C.d t ≤ A → C.p ∣ N*t) ∧
        (C.p ∣ N*t → 4 ≤ (C.exceptions t (Nat.gcd t C.p)).card) := by
  obtain ⟨H, hH, hu⟩ := growing_order hs (max A 7)
  let N := (max A H).factorial
  have hn : 0 < N := Nat.factorial_pos _
  obtain ⟨M, _, hb⟩ := SyracuseAmp.bounded_columns hs N
  refine ⟨N, max H M, hn, Nat.factorial_dvd_factorial (le_max_left _ _),
    hH.trans_le (le_max_left _ _), ?_⟩
  intro C h t ht hl
  have ha (hd : C.d t ≤ max A 7) : C.p ∣ N*t := by
    apply common_multiple C t (max A H)
    apply le_trans _ (le_max_right A H)
    by_contra! ho
    exact (hu C t ht hl hd ho).not_ge
      ((Nat.mul_le_mul_right C.B (le_max_left _ _)).trans h)
  have hc (hp : C.p ∣ N*t) : 4 ≤ (C.exceptions t (Nat.gcd t C.p)).card := by
    by_contra! he
    exact (hb C t ht hl (by omega) (order_le C t N hn hp)).not_ge
      ((Nat.mul_le_mul_right C.B (le_max_right _ _)).trans h)
  exact ⟨changes_eight C t N (fun hd => ha (hd.trans (le_max_right _ _))) hc,
    fun hd => ha (hd.trans (le_max_left _ _)), hc⟩

end SyracuseRigidity

/-!
# Integer numerators for an affine orbit

The gcd of the initial affine constant and the power gap divides every
rotated constant. Dividing by that gcd gives odd integer states with a
common additive term equal to the reduced denominator.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The affine constant of two successive words is obtained by composing their rows. -/
private theorem append_affine_constant (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
    rw [ih, pow_add, pow_add]
    ring

/-- Moving the first letter to the end gives the exact row for the affine constants. -/
private theorem rotate_one_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hg : 3 ^ u.length < 2 ^ u.sum) :
    2 ^ u.head! * syracuseAffineConstant (u.rotate 1) =
      3 * syracuseAffineConstant u + (2 ^ u.sum - 3 ^ u.length) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have hbalance :
        2 ^ a * syracuseAffineConstant ((a :: v).rotate 1) + 3 ^ (a :: v).length =
          3 * syracuseAffineConstant (a :: v) + 2 ^ (a :: v).sum := by
      simp only [List.rotate_cons_succ, List.rotate_zero, append_affine_constant,
        List.sum_cons, List.length_cons, syracuseAffineConstant,
        List.length_nil, pow_zero, mul_zero, add_zero]
      rw [pow_add, pow_succ]
      ring
    simp only [List.head!_cons]
    omega

/-- The letter at any cyclic cut is the head of its rotation. -/
private theorem head_cyclic_letter (w : List ℕ) (hp : 0 < w.length) (i : ℕ) :
    (w.rotate i).head! = letter w i := by
  have hi := Nat.mod_lt i hp
  rw [← List.rotate_mod w i, List.head!_eq_head?_getD, List.head?_rotate hi,
    List.getElem?_eq_getElem hi, letter, List.getD_eq_getElem w 0 hi]
  rfl

/-- The first affine term is odd and the later terms are even. -/
private theorem odd_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hpos : ∀ a ∈ u, 0 < a) : Odd (syracuseAffineConstant u) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have ha := hpos a List.mem_cons_self
    change Odd (3 ^ v.length + 2 ^ a * syracuseAffineConstant v)
    exact ((by decide : Odd (3 : ℕ)).pow).add_even
      ((even_two.pow_of_ne_zero ha.ne').mul_right _)

/-- The positive power gap is odd. -/
private theorem odd_affine_gap (w : List ℕ) (hg : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : w.sum ≠ 0 := by
    intro h
    rw [h, pow_zero] at hg
    have hthree : 0 < (3 : ℕ) ^ w.length := by positivity
    omega
  rw [Nat.odd_sub' hg.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero hsum)

/-- An odd cofactor uniquely determines the exponent in a power-of-two factorization. -/
private theorem odd_cofactor_unique {a b x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (he : (2 : ℕ) ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ dvd_zero 2)
  have hy0 : y ≠ 0 := fun hz => hy (hz ▸ dvd_zero 2)
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  beta_reduce at hf
  rw [Nat.factorization_mul (by positivity) hx0, Nat.factorization_mul (by positivity) hy0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hx,
    Nat.factorization_eq_zero_of_not_dvd hy] at hf
  have hab : a = b := by simpa only [Nat.add_zero] using hf
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ a by positivity) ?_⟩
  simpa only [hab] using he

/-- The reduced numerators of a primitive affine word are distinct odd periodic
states with a common additive term in the exact rows. -/
theorem scaled_orbit (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let g := Nat.gcd D (syracuseAffineConstant w)
    let K := D / g
    ∃ X : ℕ → ℕ, 0 < g ∧ 0 < K ∧ g * K = D ∧
      (∀ i, g * X i = syracuseAffineConstant (w.rotate i)) ∧
      (∀ i, X (i+w.length) = X i) ∧
      (∀ i, X i % 2 ≠ 0) ∧
      (∀ i, 2 ^ (letter w i) * X (i+1) = 3 * X i + K) ∧
      (∀ i t, 0 < t → t < w.length → X i ≠ X (i+t)) := by
  intro D g K
  have hw : w ≠ [] := by
    rintro rfl
    simp at hg
  have hp := List.length_pos_iff.mpr hw
  have hD : 0 < D := Nat.sub_pos_of_lt hg
  have hgd : g ∣ D := Nat.gcd_dvd_left _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hfactorD : g * K = D := Nat.mul_div_cancel' hgd
  have hKpos : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hfactorD
    omega
  have hgodd : Odd g :=
    (Nat.odd_mul.mp (show Odd (g * K) by rw [hfactorD]; exact odd_affine_gap w hg)).1
  have hconst (i : ℕ) :
      2 ^ letter w i * syracuseAffineConstant (w.rotate (i+1)) =
        3 * syracuseAffineConstant (w.rotate i) + D := by
    have hsum := (List.rotate_perm w i).sum_eq
    have hr := rotate_one_affine_constant (w.rotate i) (by simpa using hw)
      (by simpa only [List.length_rotate, hsum] using hg)
    simpa only [head_cyclic_letter w hp i, List.rotate_rotate, List.length_rotate, hsum] using hr
  have hdvd (i : ℕ) : g ∣ syracuseAffineConstant (w.rotate i) := by
    induction i with
    | zero => simpa only [List.rotate_zero] using Nat.gcd_dvd_right D (syracuseAffineConstant w)
    | succ i ih =>
      have h := dvd_add (dvd_mul_of_dvd_right ih 3) hgd
      rw [← hconst i] at h
      exact (hgodd.coprime_two_right.pow_right _).dvd_of_dvd_mul_left h
  let X (i : ℕ) := syracuseAffineConstant (w.rotate i) / g
  have hfactor (i : ℕ) : g * X i = syracuseAffineConstant (w.rotate i) :=
    Nat.mul_div_cancel' (hdvd i)
  have hperiod (i : ℕ) : X (i+w.length) = X i := by
    unfold X
    rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]
  have hodd (i : ℕ) : X i % 2 ≠ 0 := by
    have h := odd_affine_constant (w.rotate i) (by simpa using hw)
      (fun a ha => hpos a (List.mem_rotate.mp ha))
    rw [← hfactor i] at h
    rw [Nat.odd_iff.mp (Nat.odd_mul.mp h).2]
    decide
  have hstep (i : ℕ) : 2 ^ letter w i * X (i+1) = 3 * X i + K := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      _ = 2 ^ letter w i * (g * X (i+1)) := by ring
      _ = 3 * (g * X i) + g * K := by rw [hfactor, hfactor, hfactorD]; exact hconst i
      _ = _ := by ring
  have hnext {i j : ℕ} (he : X i = X j) :
      letter w i = letter w j ∧ X (i+1) = X (j+1) := by
    apply odd_cofactor_unique
      (fun h => hodd (i+1) (Nat.mod_eq_zero_of_dvd h))
      (fun h => hodd (j+1) (Nat.mod_eq_zero_of_dvd h))
    rw [hstep i, hstep j, he]
  refine ⟨X, hgpos, hKpos, hfactorD, hfactor, hperiod, hodd, hstep, ?_⟩
  intro i t ht hlt he
  have hstates (k : ℕ) : X (i+k) = X (i+t+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih => simpa only [Nat.add_assoc] using (hnext ih).2
  have hrot : w.rotate i = w.rotate (i+t) := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro k _ _
    have h := (hnext (hstates k)).1
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k (i+t)] using h
  apply hprim t ht hlt
  apply List.rotate_injective i
  change (w.rotate t).rotate i = w.rotate i
  rw [List.rotate_rotate, Nat.add_comm t i]
  exact hrot.symm

end SyracuseLag

/-!
# One-sided bounds for the period of a Syracuse word

The logarithms are enclosed by Taylor sums with a proved remainder. For two
neighboring rationals the determinant identity controls every integer pair
between the prescribed period bounds, including nonprimitive multiples.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the natural logarithm of two. -/
lemma log_two_bounds :
    (0.69314718055994530941 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.69314718055994530942 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 3 : ℝ)) (by norm_num) 24
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The corresponding enclosure of the natural logarithm of three. -/
lemma log_three_bounds :
    (1.09861228866810969139 : ℝ) < Real.log 3 ∧
    Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 2 : ℝ)) (by norm_num) 36
  have ha : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Logarithmic excess of the dyadic denominator over the ternary numerator. -/
noncomputable def excess (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Two adjacent fractions of determinant one bound all positive excesses below
the sum of their denominators. -/
lemma excess_lower_of_neighbors (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : excess a b < 0) (hd : 0 < excess c d)
    (hp : p < b + d) (hpos : 0 < excess H p) :
    excess c d ≤ excess H p := by
  let A : ℤ := (H : ℤ) * b - (a : ℤ) * p
  let B : ℤ := (c : ℤ) * p - (d : ℤ) * H
  have hdetZ : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hc
  have hu : (c : ℤ) * b - (a : ℤ) * d = 1 := by linarith only [hdetZ]
  have hj : (p : ℤ) = B * b + A * d := by
    calc
      (p : ℤ) = (p : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hi : (H : ℤ) = B * a + A * c := by
    calc
      (H : ℤ) = (H : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hAR : (A : ℝ) = (H : ℝ) * b - (a : ℝ) * p := by
    dsimp [A]
    push_cast
    rfl
  have hArewrite : (A : ℝ) * Real.log 2 =
      (b : ℝ) * excess H p + (p : ℝ) * (-excess a b) := by
    rw [hAR]
    unfold excess
    ring
  have habR : (0 : ℝ) < b := by exact_mod_cast hb
  have hppR : (0 : ℝ) ≤ p := by positivity
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAr_pos : (0 : ℝ) < A := by
    by_contra hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlg.le
    rw [hArewrite] at hz
    exact (not_lt_of_ge hz)
      (add_pos_of_pos_of_nonneg (mul_pos habR hpos) (mul_nonneg hppR (neg_pos.mpr ha).le))
  have hApos : (0 : ℤ) < A := by exact_mod_cast hAr_pos
  have hAone : (1 : ℤ) ≤ A := by omega
  have hAd : (d : ℤ) ≤ A * d := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hAone (show (0 : ℤ) ≤ d by positivity)
  have hBnonpos : B ≤ 0 := by
    by_contra hn
    have hBpos : 0 < B := lt_of_not_ge hn
    have hBone : (1 : ℤ) ≤ B := by omega
    have hBb : (b : ℤ) ≤ B * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hBone (show (0 : ℤ) ≤ b by positivity)
    have hq := add_le_add hBb hAd
    rw [← hj] at hq
    have hpr : (p : ℤ) < (b : ℤ) + d := by exact_mod_cast hp
    exact (not_lt_of_ge hq) hpr
  have hjR : (p : ℝ) = (B : ℝ) * b + (A : ℝ) * d := by exact_mod_cast hj
  have hiR : (H : ℝ) = (B : ℝ) * a + (A : ℝ) * c := by exact_mod_cast hi
  have hform : excess H p =
      (A : ℝ) * excess c d + (B : ℝ) * excess a b := by
    unfold excess
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : excess c d ≤ (A : ℝ) * excess c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  rw [hform]
  exact hfirst.trans (le_add_of_nonneg_right hBterm)

/-- A period below the stated threshold has an explicit lower bound on its excess.
The two integer vectors need only straddle the logarithmic slope. -/
lemma excess_above {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hc : c * b = a * d + 1)
    (hp : p < b + d) (t : ℝ) (ht : 0 < t)
    (ha : (a : ℝ) * 0.69314718055994530942 < (b : ℝ) * 1.09861228866810969139)
    (hd : t < (c : ℝ) * 0.69314718055994530941 - (d : ℝ) * 1.09861228866810969140) :
    t < excess H p := by
  obtain ⟨l, u⟩ := log_two_bounds
  obtain ⟨m, v⟩ := log_three_bounds
  have ha' : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))))
  have hd' : t < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg _)))
  exact hd'.trans_le (excess_lower_of_neighbors a b c d H p hb hc ha' (ht.trans hd') hp hpos)

/-- After the first refinement, even the smallest possible excess forces a low entry. -/
lemma excess_second {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 10590737) :
    1 / 16000000 < excess H p := by
  exact excess_above hpos 16785921 10590737 301994 190537 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below period 190537 the accumulated reciprocals must support several low entries. -/
lemma excess_short {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 190537) :
    1 / 280000 < excess H p := by
  exact excess_above hpos 176251 111202 125743 79335 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Even 25 entries at the baseline cannot supply this much excess. -/
lemma excess_small {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 79335) :
    25 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 75235 47468 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below the previous convergent even thirty baseline reciprocals are insufficient. -/
lemma excess_tiny {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 47468) :
    30 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 24727 15601 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Logarithmic excess at larger period scales

Two ratios close to one give short Taylor enclosures with narrow error bounds.
The enclosing pairs of rational slopes then bound positive excess at each scale.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the logarithm of `256/243`. -/
private theorem log_ratio_two_three :
    (0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689 : ℝ) <
      Real.log (256 / 243) ∧
    Real.log (256 / 243) < 0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902690 := by
  have h := Real.sum_range_sub_log_div_le (x := (13 / 499 : ℝ)) (by norm_num) 31
  have harg : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 499)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A rational enclosure of the logarithm of `531441/524288`. -/
private theorem log_ratio_three_two :
    (0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832830 : ℝ) <
      Real.log (531441 / 524288) ∧
    Real.log (531441 / 524288) < 0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832831 := by
  have h := Real.sum_range_sub_log_div_le (x := (7153 / 1055729 : ℝ)) (by norm_num) 23
  have harg : (1 + (7153 / 1055729 : ℝ)) / (1 - 7153 / 1055729) = 531441 / 524288 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 7153 / 1055729)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Combine two logarithms of ratios to enclose the logarithms of two and three. -/
private theorem log_bounds_refined :
    ((0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997) ∧
    ((1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) := by
  have hB : Real.log (256 / 243) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (256 : ℝ) / 243 = (2 : ℝ)^8 / 3^5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hC : Real.log (531441 / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ)^12 / 2^19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨hBlo, hBhi⟩ := log_ratio_two_three
  obtain ⟨hClo, hChi⟩ := log_ratio_three_two
  constructor
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩

/-- An adjacent pair of slopes gives a uniform lower bound using the refined logarithm intervals. -/
private theorem excess_above_refined {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hdet : c * b = a * d + 1)
    (hp : p < b + d) (bound : ℝ) (hbound : 0 < bound)
    (ha : (a : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997 <
      (b : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813)
    (hd : bound < (c : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 -
      (d : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) :
    bound < excess H p := by
  obtain ⟨⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := log_bounds_refined
  have hneg : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u₂.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left l₃.le (Nat.cast_nonneg _))))
  have hlarge : bound < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l₂.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left u₃.le (Nat.cast_nonneg _)))
  exact hlarge.trans_le (excess_lower_of_neighbors a b c d H p hb hdet hneg
    (hbound.trans hlarge) hp hpos)

/-- Positive excess for periods below `2^147` is greater than `2⁻¹⁵⁰`. -/
theorem excess_wide {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 147) :
    (1 : ℝ) / 2 ^ 150 < excess H p := by
  exact excess_above_refined hpos 400150092122719341414742538102872703744992097
    252466599014583305866715048411999465710443694 49640751450516424688384944890954638315952916
    31319827079776296150692564373472726097745399 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^69` is greater than `2⁻⁷⁵`. -/
theorem excess_medium {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 69) :
    (1 : ℝ) / 2 ^ 75 < excess H p := by
  exact excess_above_refined hpos 12261796429850908150604 7736332199829210068325
    325919355854421968365 205632218873398596256 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^39` is greater than `2⁻⁴¹`. -/
theorem excess_close {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 39) :
    (1 : ℝ) / 2 ^ 41 < excess H p := by
  exact excess_above_refined hpos 1193652440098 753110839881 217976794617 137528045312
    (by decide) (by decide) (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Bounds on the dyadic gap

A lower bound on the logarithmic excess bounds the ratio of the dyadic
denominator to the gap between the dyadic and ternary powers.
-/

namespace SyracuseFactors

/-- An excess above `1 / M` bounds the dyadic power by `M + 1` times the gap. -/
private theorem power_le_of_excess (H p M : ℕ) (hg : 3 ^ p < 2 ^ H) (hM : 0 < M)
    (hsep : (1 : ℝ) / (M : ℝ) < SyracuseCapacity.excess H p) :
    2 ^ H ≤ (M + 1) * (2 ^ H - 3 ^ p) := by
  have htwo : (0 : ℝ) < 2 ^ H := by positivity
  have hthree : (0 : ℝ) < 3 ^ p := by positivity
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : Real.log ((2 : ℝ) ^ H / 3 ^ p) = SyracuseCapacity.excess H p := by
    rw [SyracuseCapacity.excess, Real.log_div htwo.ne' hthree.ne', Real.log_pow, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (div_pos htwo hthree)
  rw [hlog] at hle
  have hratio : (1 : ℝ) / M < ((2 : ℝ) ^ H - 3 ^ p) / 3 ^ p := by
    rw [sub_div, div_self hthree.ne']
    exact hsep.trans_le hle
  have hreal : (3 : ℝ) ^ p < ((2 : ℝ) ^ H - 3 ^ p) * (M : ℝ) := by
    simpa only [one_mul] using (div_lt_div_iff₀ hMReal hthree).mp hratio
  have hcast : ((3 ^ p : ℕ) : ℝ) ≤ ((M * (2 ^ H - 3 ^ p) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hg.le, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      hreal.le
  have hnat : 3 ^ p ≤ M * (2 ^ H - 3 ^ p) := by exact_mod_cast hcast
  calc
    2 ^ H = (2 ^ H - 3 ^ p) + 3 ^ p := (Nat.sub_add_cancel hg.le).symm
    _ ≤ (2 ^ H - 3 ^ p) + M * (2 ^ H - 3 ^ p) := Nat.add_le_add_left hnat _
    _ = (M + 1) * (2 ^ H - 3 ^ p) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Bound the dyadic power in terms of the gap, using sharper bounds at small periods. -/
theorem dyadic_gap (H p : ℕ) (hp : 0 < p) (hg : 3 ^ p < 2 ^ H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    (p < 2 ^ 23 → 2 ^ H ≤ 2 ^ 24 * (2 ^ H - 3 ^ p)) ∧
    (p < 2 ^ 39 → 2 ^ H ≤ 2 ^ 42 * (2 ^ H - 3 ^ p)) ∧
    2 ^ H ≤ (2 ^ 101 * p ^ 75) * (2 ^ H - 3 ^ p) := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < SyracuseCapacity.excess H p :=
    (by positivity : 0 < 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75)).trans hsep
  refine ⟨?_, ?_, ?_⟩
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_second hpos (hsmall.trans_le (by decide))
    have h := power_le_of_excess H p 16000000 hg (by decide)
      (by simpa only [Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 16000000 + 1 ≤ 2 ^ 24))
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_close hpos hsmall
    have h := power_le_of_excess H p (2 ^ 41) hg (by positivity)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 41 + 1 ≤ 2 ^ 42))
  · have hM : 0 < (2 : ℕ) ^ 100 * p ^ 75 := by positivity
    have h := power_le_of_excess H p (2 ^ 100 * p ^ 75) hg hM
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsep)
    have hfactor : 2 ^ 100 * p ^ 75 + 1 ≤ 2 ^ 101 * p ^ 75 := by
      calc
        _ ≤ (2 : ℕ) ^ 100 * p ^ 75 + 2 ^ 100 * p ^ 75 := Nat.add_le_add_left hM _
        _ = _ := by rw [show (2 : ℕ) ^ 101 = 2 ^ 100 + 2 ^ 100 by rw [pow_succ, mul_two],
          Nat.add_mul]
    exact h.trans (Nat.mul_le_mul_right _ hfactor)

end SyracuseFactors

/-!
# Binary scale at a low cut of the affine word

The scale is logarithmic in the period. At small periods the two sharper
approximations avoid paying the general logarithm bound.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The number of bits charged for the period and the normalized power gap. -/
def origin_bits (p : ℕ) : ℕ :=
  let q := Nat.log 2 p
  if p < 2^23 then q + 25 else if p < 2^39 then q + 43 else 177 + 76*q

/-- A linear function of the binary logarithm stays below the stated fraction of the period. -/
private lemma wide_bits (q : ℕ) (hq : 39 ≤ q) :
    100 * (177 + 76*q) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- The base charge is small as soon as the period reaches the first candidate. -/
theorem origin_small (p : ℕ) (hp : 190537 ≤ p) : 100 * origin_bits p ≤ p := by
  have hp0 : p ≠ 0 := by omega
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    have hq := Nat.log_lt_of_lt_pow hp0 h
    omega
  · split
    · rename_i h
      have hq := Nat.log_lt_of_lt_pow hp0 h
      omega
    · rename_i h
      have hq := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt h)
      exact (wide_bits _ hq).trans (Nat.pow_log_le_self _ hp0)

/-- At all scales the base charge alone exceeds two. -/
theorem origin_three (p : ℕ) : 3 ≤ origin_bits p := by
  unfold origin_bits
  dsimp only
  split_ifs <;> omega

/-- The power ratio and the period together fit into the base charge. -/
theorem power_cap (H p : ℕ) (hp : 0 < p) (hg : 3^p < 2^H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    ∃ T : ℕ, 2 ^ H ≤ T * (2 ^ H - 3 ^ p) ∧ p * T < 2 ^ origin_bits p := by
  obtain ⟨h₁, h₂, h₃⟩ := SyracuseFactors.dyadic_gap H p hp hg hsep
  let q := Nat.log 2 p
  have hq : p < 2 ^ (q+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    refine ⟨2^24, h₁ h, ?_⟩
    have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^24)
    rw [← pow_add] at hh
    exact hh
  · split
    · rename_i h
      refine ⟨2^42, h₂ h, ?_⟩
      have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^42)
      rw [← pow_add] at hh
      exact hh
    · refine ⟨2^101 * p^75, h₃, ?_⟩
      calc
        p * (2^101 * p^75) = 2^101 * p^76 := by
          rw [show (76:ℕ) = 75+1 by rfl, pow_succ p 75]
          rw [← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc, Nat.mul_comm p]
        _ < 2^101 * (2^(q+1))^76 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left hq (by decide : (76:ℕ) ≠ 0)) (by positivity)
        _ = 2^(177+76*q) := by
          rw [← pow_mul, ← pow_add, show 101+(q+1)*76 = 177+76*q by omega]

end SyracuseLag

/-!
# A height bound from the discrepancy of a cyclic word

Scale each term in the affine constant by three. The upper prefix
discrepancy then controls every scaled term by the same power of two.
All exponent comparisons use only natural numbers.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Raising to the period converts a bound on prefix sums into a bound on powers. -/
lemma prefix_powers {p H k s L : ℕ} (hp : 0 < p) (hg : 3^p < 2^H)
    (hk : k ≤ p) (hs : p*s ≤ k*H + p*L) :
    2^s * 3^(p-k) ≤ 2^(H+L) := by
  have hcancel : H * (p-k) + k * H = H*p := by
    rw [mul_comm k H, ← mul_add, Nat.sub_add_cancel hk]
  have he : s*p + H*(p-k) ≤ (H+L)*p := by
    rw [mul_comm s p, add_mul, mul_comm L p]
    omega
  have hpow : (2^s * 3^(p-k))^p ≤ (2^(H+L))^p := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (p-k) p, pow_mul 3]
    calc
      _ ≤ 2^(s*p) * (2^H)^(p-k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.le _)
      _ = 2^(s*p + H*(p-k)) := by rw [pow_add, pow_mul 2 H]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  by_contra! h
  exact (Nat.pow_lt_pow_left h hp.ne').not_ge hpow

/-- Multiply by an arbitrary initial dyadic scale to run the induction on suffixes. -/
private lemma scaled_constant (u : List ℕ) (z B : ℕ)
    (h : ∀ k < u.length, z * 2^(u.take k).sum * 3^(u.length-k) ≤ B) :
    3*z*syracuseAffineConstant u ≤ u.length * B := by
  induction u generalizing z with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    have hh := h 0 (by simp)
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.sub_zero,
      List.length_cons, pow_succ] at hh
    have htail := ih (z * 2^a) (by
      intro k hk
      have hk' := h (k+1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)
      simpa only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.add_sub_add_right, pow_add, mul_assoc] using hk')
    rw [syracuseAffineConstant, List.length_cons]
    calc
      _ = z*(3^u.length*3) + 3*(z*2^a)*syracuseAffineConstant u := by ring
      _ ≤ B + u.length*B := Nat.add_le_add hh htail
      _ = _ := by ring

/-- Every prefix controlled by the same discrepancy gives a uniform affine bound. -/
theorem affine_cap (u : List ℕ) (L : ℕ)
    (hg : 3^u.length < 2^u.sum)
    (h : ∀ k < u.length, u.length * (u.take k).sum ≤ k * u.sum + u.length * L) :
    3 * syracuseAffineConstant u ≤ u.length * 2^(u.sum + L) := by
  have hp : 0 < u.length := List.length_pos_iff.mpr (by
    intro he
    simp [he] at hg)
  have hb := scaled_constant u 1 (2^(u.sum+L)) (by
    intro k hk
    rw [one_mul]
    exact prefix_powers hp hg hk.le (h k hk))
  rwa [mul_one] at hb

end SyracuseFactors

/-!
# Scores for factors of a mechanical word

Prefix sums in a factor differ from the zero-phase prefix sums by binary
carries. Each carry is monotone in the phase, so their sum distinguishes
the carry vectors and hence the factors.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The lower mechanical word of slope `H / p`, indexed from zero. -/
def mechanicalLetter (p H i : ℕ) : ℕ := (i + 1) * H / p - i * H / p

/-- The extra unit in the prefix quotient at the given phase. -/
private def prefixCarry (p H phase s : ℕ) : ℕ := (phase + (s * H) % p) / p

/-- The number of prefixes of length at most `t` that carry at the start `i`. -/
def mechanicalScore (p H t i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range t, prefixCarry p H ((i * H) % p) (k + 1)

/-- At a phase strictly below the denominator a prefix can carry at most once. -/
private theorem prefixCarry_le_one {p H phase s : ℕ} (hp : 0 < p) (hr : phase < p) :
    prefixCarry p H phase s ≤ 1 := by
  unfold prefixCarry
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have hs := Nat.mod_lt (s * H) hp
  omega

/-- There are at most `t + 1` possible scores for length-`t` factors. -/
theorem mechanicalScore_le (p H t i : ℕ) (hp : 0 < p) : mechanicalScore p H t i ≤ t := by
  calc
    _ ≤ ∑ _k ∈ Finset.range t, (1 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => prefixCarry_le_one hp (Nat.mod_lt _ hp))
    _ = _ := by simp

/-- The floor of a sum splits into the two floors and their carry. -/
private theorem prefix_quotient {p : ℕ} (hp : 0 < p) (H i s : ℕ) :
    (i + s) * H / p = i * H / p + s * H / p + prefixCarry p H ((i * H) % p) s := by
  have hsplit : (i + s) * H =
      (i * H % p + s * H % p) + p * (i * H / p + s * H / p) := by
    calc
      (i + s) * H = i * H + s * H := by ring
      _ = (i * H % p + p * (i * H / p)) + (s * H % p + p * (s * H / p)) :=
        congrArg₂ (· + ·) (Nat.mod_add_div (i * H) p).symm (Nat.mod_add_div (s * H) p).symm
      _ = _ := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hp]
  unfold prefixCarry
  ac_rfl

/-- Equal sums of pointwise ordered carries imply equality at every coordinate. -/
private theorem prefixCarry_eq_of_order {p H t r u : ℕ} (hphase : r ≤ u)
    (hscore : (∑ k ∈ Finset.range t, prefixCarry p H r (k + 1)) =
      ∑ k ∈ Finset.range t, prefixCarry p H u (k + 1)) {k : ℕ} (hk : k < t) :
    prefixCarry p H r (k + 1) = prefixCarry p H u (k + 1) := by
  have hle (a : ℕ) : prefixCarry p H r (a + 1) ≤ prefixCarry p H u (a + 1) :=
    Nat.div_le_div_right (Nat.add_le_add_right hphase _)
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun a _ => hle a)
    ⟨k, Finset.mem_range.mpr hk, lt_of_le_of_ne (hle k) hne⟩
  exact (ne_of_lt hlt) hscore

/-- Equal scores identify every mechanical letter in the two factors. -/
theorem mechanicalLetter_eq_of_score {p H t i j : ℕ} (hp : 0 < p)
    (hscore : mechanicalScore p H t i = mechanicalScore p H t j) {k : ℕ} (hk : k < t) :
    mechanicalLetter p H (i + k) = mechanicalLetter p H (j + k) := by
  let r := (i * H) % p
  let u := (j * H) % p
  have heq (s : ℕ) (hs : s ≤ t) : prefixCarry p H r s = prefixCarry p H u s := by
    cases s with
    | zero =>
      have hr : r < p := Nat.mod_lt _ hp
      have hu : u < p := Nat.mod_lt _ hp
      simp only [prefixCarry, zero_mul, Nat.zero_mod, Nat.add_zero,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hu]
    | succ s =>
      rcases le_total r u with hru | hur
      · exact prefixCarry_eq_of_order hru hscore (by omega)
      · exact (prefixCarry_eq_of_order hur hscore.symm (by omega)).symm
  have hkcarry := heq k hk.le
  have hscarry := heq (k + 1) (Nat.succ_le_of_lt hk)
  unfold mechanicalLetter
  rw [Nat.add_assoc, Nat.add_assoc, prefix_quotient hp H i (k + 1), prefix_quotient hp H i k,
    prefix_quotient hp H j (k + 1), prefix_quotient hp H j k]
  change i * H / p + (k + 1) * H / p + prefixCarry p H r (k + 1) -
      (i * H / p + k * H / p + prefixCarry p H r k) =
    j * H / p + (k + 1) * H / p + prefixCarry p H u (k + 1) -
      (j * H / p + k * H / p + prefixCarry p H u k)
  rw [hkcarry, hscarry]
  omega

end SyracuseFactors

/-!
# Prefix discrepancy of an edited mechanical word

The shortfall on the complementary arc is bounded by the number of edited
letters because the reference letters are at most two and the actual letters
are positive. Subtracting the complementary bound controls the prefix.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The number of positions different from the mechanical word of the same mean. -/
def edits (w : List ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i =>
    w.getD i 0 ≠ (i + 1) * w.sum / w.length - i * w.sum / w.length)).card

/-- A letter of the word, extended periodically over the natural cut indices. -/
private def cyclicLetter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- The sum of `k` consecutive actual letters starting at cut `i`. -/
private def arcSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, cyclicLetter w (i + j)

/-- Indexing every position gives the sum of a list. -/
private theorem list_sum_eq_index_sum (w : List ℕ) :
    w.sum = ∑ j ∈ Finset.range w.length, w.getD j 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- The periodic sum agrees with the corresponding prefix of the rotated word. -/
private theorem arcSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : arcSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  unfold arcSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [cyclicLetter, List.getElem_rotate, Nat.add_comm j i,
    List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Reducing a mechanical index modulo its denominator leaves the letter unchanged. -/
private theorem mechanicalLetter_mod {p : ℕ} (hp : 0 < p) (H i : ℕ) :
    mechanicalLetter p H i = mechanicalLetter p H (i % p) := by
  let r := i % p
  let q := i / p
  have hsplit : i = r + p * q := (Nat.mod_add_div i p).symm
  have hquot (s : ℕ) : (s + p * q) * H / p = s * H / p + q * H := by
    rw [show (s + p * q) * H = s * H + p * (q * H) by ring, Nat.add_mul_div_left _ _ hp]
  unfold mechanicalLetter
  conv_lhs => rw [hsplit]
  rw [show r + p * q + 1 = (r + 1) + p * q by omega, hquot, hquot]
  change (r + 1) * H / p + q * H - (r * H / p + q * H) = (r + 1) * H / p - r * H / p
  omega

/-- A mechanical letter is at most two when the mean is less than two. -/
private theorem mechanicalLetter_le_two {p H : ℕ} (hp : 0 < p) (hmean : H < 2 * p) (i : ℕ) :
    mechanicalLetter p H i ≤ 2 := by
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i * H / p))
  have hbound : (i + 1) * H < (i * H / p + 3) * p := by
    calc
      _ = i * H + H := by ring
      _ < (i * H / p + 1) * p + 2 * p := Nat.add_lt_add hi hmean
      _ = _ := by ring
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hbound
  unfold mechanicalLetter
  omega

/-- Mechanical letters telescope to the increment of the cumulative quotient. -/
private theorem sum_mechanicalLetter (p H i k : ℕ) :
    (∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) = (i + k) * H / p - i * H / p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold mechanicalLetter
    rw [Nat.add_assoc]
    have h₁ : i * H / p ≤ (i + k) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    have h₂ : (i + k) * H / p ≤ (i + (k + 1)) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    omega

/-- A mechanical arc, increased by one, dominates its length times the mean. -/
private theorem mul_length_le_mechanical {p : ℕ} (hp : 0 < p) (H i k : ℕ) :
    k * H ≤ p * ((∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) + 1) := by
  rw [sum_mechanicalLetter]
  have h₁ : i * H / p + k * H / p ≤ (i + k) * H / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [add_mul, add_mul i k H]
    exact add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h₂ : k * H < (k * H / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (k * H / p))
  calc
    _ ≤ (k * H / p + 1) * p := h₂.le
    _ ≤ ((i + k) * H / p - i * H / p + 1) * p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_comm _ _

/-- The indicator that an original index is an edited position. -/
private def editIndicator (w : List ℕ) (r : ℕ) : ℕ :=
  if w.getD r 0 ≠ mechanicalLetter w.length w.sum r then 1 else 0

/-- A cyclic arc of length at most one lap encounters at most `edits w` edits. -/
private theorem sum_editIndicator_le {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) :
    (∑ j ∈ Finset.range k, editIndicator w ((i + j) % w.length)) ≤ edits w := by
  unfold editIndicator edits
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (i + j) % w.length)
  · intro j hj
    have hbad := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), hbad⟩
  · intro a ha b hb he
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).trans_le hk
    have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).trans_le hk
    have hmod : Nat.ModEq w.length (a + i) (b + i) := by
      change (a + i) % w.length = (b + i) % w.length
      rwa [add_comm a i, add_comm b i]
    have hc := Nat.ModEq.add_right_cancel' i hmod
    change a % w.length = b % w.length at hc
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hc

/-- An actual positive letter falls short of its reference by at most one edit. -/
private theorem mechanicalLetter_le_with_edit {w : List ℕ} (hp : 0 < w.length)
    (hpositive : ∀ a ∈ w, 0 < a) (hmean : w.sum < 2 * w.length) (i : ℕ) :
    mechanicalLetter w.length w.sum i ≤ cyclicLetter w i + editIndicator w (i % w.length) := by
  let r := i % w.length
  rw [mechanicalLetter_mod hp w.sum i]
  change mechanicalLetter w.length w.sum r ≤ w.getD r 0 + editIndicator w r
  have hr : r < w.length := Nat.mod_lt _ hp
  have ha : 0 < w.getD r 0 := hpositive _ (by
    rw [List.getD_eq_getElem w 0 hr]
    exact List.getElem_mem hr)
  unfold editIndicator
  by_cases he : w.getD r 0 = mechanicalLetter w.length w.sum r
  · rw [if_neg (not_not_intro he), add_zero, he]
  · rw [if_pos he]
    exact (mechanicalLetter_le_two hp hmean r).trans (by omega)

/-- The complementary arc controls the excess of an edited prefix over the mean. -/
theorem edit_prefix_bound (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hmean : w.sum < 2 * w.length) (i k : ℕ) (hk : k ≤ w.length) :
    w.length * ((w.rotate i).take k).sum ≤ k * w.sum + w.length * (edits w + 1) := by
  have hp : 0 < w.length := by omega
  let m := w.length - k
  have hm : m ≤ w.length := Nat.sub_le _ _
  have hlen : k + m = w.length := Nat.add_sub_of_le hk
  have hwhole : arcSum w i w.length = w.sum := by
    rw [arcSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
    exact (List.rotate_perm w i).sum_eq
  have harcs : arcSum w i k + arcSum w (i + k) m = w.sum := by
    rw [← hwhole, ← hlen]
    unfold arcSum
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hmech : (∑ j ∈ Finset.range m, mechanicalLetter w.length w.sum (i + k + j)) ≤
      arcSum w (i + k) m + edits w := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (cyclicLetter w (i + k + j) +
          editIndicator w ((i + k + j) % w.length)) :=
        Finset.sum_le_sum (fun j _ => mechanicalLetter_le_with_edit hp hpositive hmean (i + k + j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (sum_editIndicator_le hp (i + k) hm) _
  have hlower : m * w.sum ≤ w.length * (arcSum w (i + k) m + edits w + 1) :=
    (mul_length_le_mechanical hp w.sum (i + k) m).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hmech))
  have hbound : w.length * arcSum w i k + w.length * arcSum w (i + k) m ≤
      (k * w.sum + w.length * (edits w + 1)) + w.length * arcSum w (i + k) m := by
    calc
      _ = w.length * w.sum := by rw [← mul_add, harcs]
      _ = k * w.sum + m * w.sum := by rw [← add_mul, hlen]
      _ ≤ k * w.sum + w.length * (arcSum w (i + k) m + edits w + 1) := Nat.add_le_add_left hlower _
      _ = _ := by ring
  rw [← arcSum_eq_take hp i hk]
  exact Nat.add_le_add_iff_right.mp hbound

end SyracuseFactors

/-!
# Balance and the mechanical rotation

A maximum of the centered prefix walk gives a rotation whose prefixes lie
below the mean. If equal-length factors differ by at most one, conservation
of their sums identifies these prefixes with the lower mechanical word.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The sum of a window read in the periodic extension of the word. -/
private def windowSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, w.getD ((i + j) % w.length) 0

/-- The sum of a list agrees with the sum over its valid positions. -/
private theorem sum_indexed_letters (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- A window no longer than a period is the corresponding rotated prefix. -/
private theorem windowSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : windowSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [sum_indexed_letters, hlen]
  unfold windowSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [List.getElem_rotate, Nat.add_comm j i, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Every full-period window has the original letter sum. -/
private theorem windowSum_full {w : List ℕ} (hp : 0 < w.length) (i : ℕ) :
    windowSum w i w.length = w.sum := by
  rw [windowSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
  exact (List.rotate_perm w i).sum_eq

/-- Each letter contributes once at each offset when all starting cuts are summed. -/
private theorem sum_window_starts {w : List ℕ} (hp : 0 < w.length) (k : ℕ) :
    (∑ i ∈ Finset.range w.length, windowSum w i k) = k * w.sum := by
  unfold windowSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ Finset.range k, w.sum := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [windowSum, Nat.add_comm j] using windowSum_full hp j
    _ = _ := by simp

/-- At a maximum of the centered prefix walk every following prefix lies below the mean. -/
private theorem exists_start_le_mean {w : List ℕ} (hp : 0 < w.length) :
    ∃ i < w.length, ∀ k ≤ w.length, windowSum w i k * w.length ≤ k * w.sum := by
  let center (i : ℕ) : ℤ := (w.length : ℤ) * (windowSum w 0 i : ℤ) - (i : ℤ) * w.sum
  have hsplit (i k : ℕ) : windowSum w 0 (i + k) = windowSum w 0 i + windowSum w i k := by
    simp only [windowSum, Nat.zero_add, Finset.sum_range_add]
  have hcenter (i k : ℕ) : center (i + k) =
      center i + (w.length : ℤ) * (windowSum w i k : ℤ) - (k : ℤ) * w.sum := by
    dsimp only [center]
    rw [hsplit]
    push_cast
    ring
  have hperiod (i : ℕ) : center (i + w.length) = center i := by
    rw [hcenter, windowSum_full hp]
    ring
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range w.length) center hne
  have hil := Finset.mem_range.mp hi
  refine ⟨i, hil, ?_⟩
  intro k hk
  have hend : center (i + k) ≤ center i := by
    by_cases hlt : i + k < w.length
    · exact hmax _ (Finset.mem_range.mpr hlt)
    · rw [show i + k = (i + k - w.length) + w.length by omega, hperiod]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hbound : (windowSum w i k : ℤ) * (w.length : ℤ) ≤ (k : ℤ) * w.sum := by
    linarith only [hcenter i k, hend]
  exact_mod_cast hbound

/-- A word whose prefixes are the lower mechanical quotients has no edited letters. -/
private theorem edits_eq_zero_of_prefix (v : List ℕ)
    (hprefix : ∀ k ≤ v.length, (v.take k).sum = k * v.sum / v.length) : edits v = 0 := by
  unfold edits
  rw [Finset.card_filter]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hstep := List.sum_take_succ v j hj'
  rw [hprefix (j + 1) (Nat.succ_le_of_lt hj'), hprefix j hj'.le] at hstep
  apply if_neg
  apply not_not_intro
  rw [List.getD_eq_getElem v 0 hj']
  omega

/-- If every rotation has many mechanical edits, some two equal-length factors differ by at least two. -/
theorem unbalanced_of_edits (w : List ℕ) (hp : 0 < w.length)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 * (edits (w.rotate d)) ^ 2) :
    ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum := by
  by_contra hbalanced
  obtain ⟨i, hi, hlow⟩ := exists_start_le_mean hp
  have hprefix (k : ℕ) (hk : k ≤ w.length) : windowSum w i k = k * w.sum / w.length := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [windowSum]
    rcases Nat.eq_or_lt_of_le hk with rfl | hklt
    · rw [windowSum_full hp, Nat.mul_div_cancel_left _ hp]
    have hle : windowSum w i k ≤ k * w.sum / w.length :=
      (Nat.le_div_iff_mul_le hp).mpr (hlow k hk)
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hall (j : ℕ) (hj : j ∈ Finset.range w.length) : windowSum w j k ≤ k * w.sum / w.length := by
      by_contra! hbig
      have hgap : windowSum w i k + 2 ≤ windowSum w j k := by omega
      rw [windowSum_eq_take hp i hk, windowSum_eq_take hp j hk] at hgap
      exact hbalanced ⟨i, j, k, hi, Finset.mem_range.mp hj, hkpos, hklt, hgap⟩
    have hstrict := Finset.sum_lt_sum hall ⟨i, Finset.mem_range.mpr hi, hlt⟩
    rw [sum_window_starts hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
    change k * w.sum < w.length * (k * w.sum / w.length) at hstrict
    rw [mul_comm w.length] at hstrict
    exact (not_lt_of_ge (Nat.div_mul_le_self _ _)) hstrict
  have hz : edits (w.rotate i) = 0 := by
    apply edits_eq_zero_of_prefix
    intro k hk
    rw [List.length_rotate] at hk
    rw [List.length_rotate, (List.rotate_perm w i).sum_eq, ← windowSum_eq_take hp i hk]
    exact hprefix k hk
  have h := hedits i
  rw [hz] at h
  omega

/-- At a maximum of the centered walk, every prefix of the rotation is below its mean. -/
theorem centered_prefix {w : List ℕ} (hp : 0 < w.length) :
    ∃ a < w.length, ∀ k ≤ w.length,
      w.length * ((w.rotate a).take k).sum ≤ k * w.sum := by
  obtain ⟨a, ha, h⟩ := exists_start_le_mean hp
  refine ⟨a, ha, fun k hk => ?_⟩
  rw [Nat.mul_comm, ← windowSum_eq_take hp a hk]
  exact h k hk

end SyracuseFactors

/-!
# A common origin for all rotation comparisons

At a maximizing cut for the centered prefix sums the affine constant is
small. Each translated cut pays at most the positive mass of the shift.
The estimate works with the numerator and the reduced denominator added.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (excess)

/-- Select the positive sign in the uniform two-logarithm separation bound. -/
private lemma signed_separation {p H : ℕ} (hp : 0 < p) (hg : 3^p < 2^H) :
    1 / ((2:ℝ)^100 * (p:ℝ)^75) < excess H p := by
  have hH : 0 < H := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hg
    exact (not_lt_of_ge (show 1 ≤ (3:ℕ)^p from Nat.succ_le_of_lt (by positivity))) hg
  have hpos : 0 < excess H p := by
    have hpow : (3:ℝ)^p < 2^H := by exact_mod_cast hg
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    exact sub_pos.mpr hlog
  have h := CollatzPade.log_two_log_three_separation H p hH hp
  change 1 / ((2:ℝ)^100 * (p:ℝ)^75) < |excess H p| at h
  rwa [abs_of_pos hpos] at h

/-- Absorb the additive denominator using the strict estimate on the multiplier. -/
private lemma lifted_bound {g K X p H T M E : ℕ} (hg : 0 < g)
    (hD : g * K = 2^H - 3^p) (hX : 3 * (g * X) ≤ p * 2^(H+E))
    (hT : 2^H ≤ T * (2^H - 3^p)) (hM : p * T < 2^M) :
    X + K ≤ 2 ^ (Nat.clog 2 K + M + E) := by
  have h : X ≤ K * (p*T) * 2^E := by
    apply Nat.le_of_mul_le_mul_left _ hg
    calc
      g * X ≤ p * 2^(H+E) :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hX
      _ = p * (2^H * 2^E) := by rw [pow_add]
      _ ≤ p * (T * (2^H - 3^p) * 2^E) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ hT)
      _ = g * (K * (p*T) * 2^E) := by rw [← hD]; ac_rfl
  have hk : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by decide : 1 < 2) K
  calc
    X + K ≤ K * (p*T) * 2^E + K * 2^E :=
      Nat.add_le_add h (Nat.le_mul_of_pos_right _ (by positivity))
    _ = K * (p*T+1) * 2^E := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    _ ≤ (2 ^ Nat.clog 2 K * 2^M) * 2^E := Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hM)
    _ = 2^(Nat.clog 2 K + M + E) := by rw [pow_add, pow_add]

/-- At one cut all the shifted numerators obey their positive-mass bounds. -/
theorem exists_origin (w : List ℕ) (hp : 0 < w.length) (hg : 3^w.length < 2^w.sum)
    (g K : ℕ) (X : ℕ → ℕ) (hg₀ : 0 < g) (hD : g * K = 2^w.sum - 3^w.length)
    (hX : ∀ i, g * X i = syracuseAffineConstant (w.rotate i)) :
    ∃ a : ℕ, X a + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length) ∧
      ∀ t : ℕ, X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
  obtain ⟨a, _, ha⟩ := SyracuseFactors.centered_prefix hp
  obtain ⟨T, hT, hM⟩ := power_cap w.sum w.length hp hg (signed_separation hp hg)
  have ht (t : ℕ) : X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
    apply lifted_bound hg₀ hD _ hT hM
    rw [hX]
    have hsum := (List.rotate_perm w (a+t)).sum_eq
    have hrot : 3^(w.rotate (a+t)).length < 2^(w.rotate (a+t)).sum := by
      rwa [List.length_rotate, hsum]
    have hcap := SyracuseFactors.affine_cap _ (mass w t) hrot (by
      intro k hk
      rw [List.length_rotate] at hk
      rw [List.length_rotate, hsum]
      have h := Nat.mul_le_mul_left w.length (shifted_prefix w a t k hk.le)
      rw [Nat.mul_add] at h
      exact h.trans (Nat.add_le_add_right (ha k hk.le) _))
    rwa [List.length_rotate, hsum] at hcap
  refine ⟨a, ?_, ht⟩
  simpa [mass] using ht 0

end SyracuseLag

/-!
# A short-height lap for a primitive word
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation SyracuseLag SyracuseCapacity

/-- Changing the reference cut injects its exceptional columns into the word's columns. -/
private theorem exception_count (w : List ℕ) (C : Cycle) (a t : ℕ)
    (hperiod : C.p = w.length) (hletter : ∀ i, C.e i = letter w (a+i)) :
    (C.exceptions t (Nat.gcd t C.p)).card ≤
      (((Finset.range w.length).filter fun i =>
        w.getD (i%w.length) 0 ≠ w.getD ((i+t)%w.length) 0).image
        (fun i => i % Nat.gcd t w.length)).card := by
  classical
  rw [hperiod]
  let g := Nat.gcd t w.length
  let S := ((Finset.range w.length).filter fun i =>
    w.getD (i%w.length) 0 ≠ w.getD ((i+t)%w.length) 0).image (fun i => i % g)
  change (C.exceptions t g).card ≤ S.card
  have hdiv : g ∣ w.length := Nat.gcd_dvd_right t w.length
  have hp : 0 < w.length := hperiod ▸ C.hp
  apply Finset.card_le_card_of_injOn (fun j => (a+j)%g)
  · intro j hj
    change j ∈ (C.changes t).image (fun i => i%g) at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    let x := (a+i)%w.length
    have hxp : x < w.length := Nat.mod_lt _ hp
    change (a+i%g)%g ∈ S
    dsimp only [S]
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxp, ?_⟩, ?_⟩
    · have hxt : (x+t)%w.length = (a+i+t)%w.length := by
        dsimp [x]
        rw [Nat.add_mod ((a+i)%w.length) t, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.mod_eq_of_lt hxp, hxt]
      change i ∈ (Finset.range C.p).filter (fun j => C.e j ≠ C.e (j+t)) at hi
      simpa only [hletter, letter, Nat.add_assoc] using (Finset.mem_filter.mp hi).2
    · have hmod : Nat.ModEq g (i%g) i := Nat.mod_mod _ _
      exact (Nat.mod_mod_of_dvd _ hdiv).trans (hmod.add_left a).symm
  · intro j hj k hk he
    change j ∈ (C.changes t).image (fun i => i%g) at hj
    change k ∈ (C.changes t).image (fun i => i%g) at hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hk
    have hm : Nat.ModEq g (a+i%g) (a+u%g) := he
    simpa only [Nat.ModEq, Nat.mod_mod] using Nat.ModEq.add_left_cancel' a hm

/-- Realize the primitive word as a lap with its reduced denominator at a low cut. -/
theorem word_lap (w : List ℕ) (hp : 0 < w.length) (hpos : ∀ e ∈ w, 0 < e)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2^w.sum - 3^w.length
    let K := D / Nat.gcd D (syracuseAffineConstant w)
    ∃ C : Cycle, C.p = w.length ∧ C.K = K ∧ C.B = Nat.clog 2 K + origin_bits w.length ∧
      (∀ t, C.d t = distance w t) ∧
      ∀ t, (C.exceptions t (Nat.gcd t C.p)).card ≤
        (((Finset.range w.length).filter fun i =>
          w.getD (i%w.length) 0 ≠ w.getD ((i+t)%w.length) 0).image
          (fun i => i % Nat.gcd t w.length)).card := by
  classical
  intro D K
  let g := Nat.gcd D (syracuseAffineConstant w)
  let B := Nat.clog 2 K + origin_bits w.length
  obtain ⟨X, hg₀, hK, hgK, hx, hxper, hodd, hrow, hneq⟩ := scaled_orbit w hpos hprim hg
  obtain ⟨a, ha, _⟩ := exists_origin w hp hg g K X hg₀ hgK hx
  let C : Cycle := {
    p := w.length
    K := K
    B := B
    e := fun i => letter w (a+i)
    X := fun i => X (a+i)
    hp := hp
    hK := hK
    he := fun i => by
      rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
      exact hpos _ (List.getElem_mem _)
    hx := fun i => by have h := hodd (a+i); omega
    hodd := fun i => hodd (a+i)
    ep := fun i => by simp only [letter, ← Nat.add_assoc, Nat.add_mod_right]
    xp := fun i => by rw [← Nat.add_assoc, hxper]
    hlow := by simpa only [Nat.add_zero] using ha
    row := fun i => by rw [← Nat.add_assoc, hrow]
    hneq := fun i t ht hl => by rw [← Nat.add_assoc]; exact hneq _ t ht hl
  }
  have hcount (t : ℕ) : C.d t = distance w t := by
    rw [← distance_translate w t a]
    simp only [Cycle.d, Cycle.changes, C, differs, decide_eq_true_eq, Nat.add_assoc]
  exact ⟨C, rfl, rfl, rfl, hcount, fun t => exception_count w C a t rfl (fun _ => rfl)⟩

end SyracuseRigidity

/-!
# Absorbing a logarithmic period charge

A uniform linear lower bound on the combined bit budget implies an
exponential denominator bound beyond a uniform period threshold.
-/

set_option autoImplicit false

namespace SyracuseRotation

open SyracuseLag

/-- The binary exponential dominates the square from four on. -/
private theorem square_le_binary (n : ℕ) (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith only [ih, Nat.mul_le_mul_right n hn, hn]

/-- Any fixed multiple of the period charge and one extra bit fits in a long lap. -/
theorem charge_sublinear (m : ℕ) :
    ∃ p₀ : ℕ, 0 < p₀ ∧ ∀ p : ℕ, p₀ ≤ p → m*(origin_bits p+1) ≤ p := by
  let z := 4 + 254*m
  refine ⟨2^z, by positivity, ?_⟩
  intro p hp
  let q := Nat.log 2 p
  have hq : z ≤ q := Nat.le_log_of_pow_le (by decide : 1 < 2) hp
  have h₄ : 4 ≤ q := (Nat.le_add_right _ _).trans hq
  have hx : 254*m ≤ q := (Nat.le_add_left _ _).trans hq
  have hb : origin_bits p+1 ≤ 254*q := by
    unfold origin_bits
    dsimp only
    change 4 ≤ Nat.log 2 p at h₄
    unfold q
    split_ifs <;> omega
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by positivity) hp).ne'
  calc
    m*(origin_bits p+1) ≤ m*(254*q) := Nat.mul_le_mul_left _ hb
    _ = 254*m*q := by ring
    _ ≤ q*q := Nat.mul_le_mul_right _ hx
    _ ≤ 2^q := square_le_binary q h₄
    _ ≤ p := Nat.pow_log_le_self _ hp0

/-- Recover an exponential lower bound for the denominator from a combined bit charge. -/
theorem charge_power (R : ℕ) (hR : 0 < R) :
    ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧ ∀ p K : ℕ, p₀ ≤ p → 0 < K →
      p < R*(Nat.clog 2 K + origin_bits p) → 2^p < K^m := by
  obtain ⟨p₀, h₀, hp⟩ := charge_sublinear (2*R)
  refine ⟨2*R, p₀, by positivity, h₀, ?_⟩
  intro p K h₁ hk hl
  have hc : Nat.clog 2 K ≤ Nat.log 2 K + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
  have hr := hl.trans_le (Nat.mul_le_mul_left R (Nat.add_le_add_right hc (origin_bits p)))
  have h : p < Nat.log 2 K * (2*R) := by
    nlinarith only [hr, hp p h₁]
  calc
    2^p < (2 : ℕ)^(Nat.log 2 K * (2*R)) :=
      Nat.pow_lt_pow_right (by decide) h
    _ = (2^Nat.log 2 K)^(2*R) := pow_mul _ _ _
    _ ≤ K^(2*R) := Nat.pow_le_pow_left (Nat.pow_log_le_self _ hk.ne') _

end SyracuseRotation

/-!
# A common finite subgroup for sparse rotations of a primitive word

The power gap and the affine constant determine the reduced
denominator. A sufficiently small denominator restricts all proper
rotations at once. Integral words are included explicitly.
-/

set_option autoImplicit false

namespace SyracuseRigidity

open SyracuseRotation SyracuseLag

/-- Divisibility by the positive power gap gives reduced denominator one. -/
private theorem integral_gap (D X : ℕ) (hD : 0 < D) (hd : D ∣ X) :
    D / Nat.gcd D X = 1 := by
  have he : Nat.gcd D X = D :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) hd)
  rw [he, Nat.div_self hD]

/-- One multiplier controls every sparse rotation and forces at least eight changes. -/
theorem sparse_rotations (hs : SyracuseSparse.subspace) :
    ∀ A : ℕ, ∃ N m p₀ : ℕ, 0 < N ∧ A.factorial ∣ N ∧ 0 < m ∧ 0 < p₀ ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        p₀ ≤ w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        let U := fun t : ℕ => (Finset.range p).filter fun i =>
          w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0
        (K^m ≤ 2^p ∨ D ∣ syracuseAffineConstant w) →
          ((Finset.range p).filter fun t => (U t).card ≤ A).card ≤ N ∧
          ∀ t : ℕ, 0 < t → t < p →
            8 ≤ (U t).card ∧ ((U t).card ≤ A → p ∣ N*t) ∧
            (p ∣ N*t → 4 ≤ ((U t).image fun i => i % Nat.gcd t p).card) := by
  intro A
  obtain ⟨N, R, hN, hd, hR, hc⟩ := common_kernel hs A
  obtain ⟨m, p₀, hm, h₀, hu⟩ := charge_power R hR
  refine ⟨N, m, p₀, hN, hd, hm, h₀, ?_⟩
  intro w hpos hprim hg hl p D K U hsmall
  have hp : 0 < p := h₀.trans_le hl
  obtain ⟨C, hper, hK, hB, hdist, hcol⟩ := word_lap w hp hpos hprim hg
  have hcn : 0 < K := by rw [← show C.K = K from hK]; exact C.hK
  have hk : K^m ≤ 2^p := by
    rcases hsmall with h | h
    · exact h
    · have hone : K = 1 := integral_gap _ _ (Nat.sub_pos_of_lt hg) h
      rw [hone, one_pow]
      exact Nat.one_le_pow _ _ (by decide)
  have hlarge : R*C.B ≤ C.p := by
    rw [hper, hB]
    exact not_lt.mp (fun h => hk.not_gt (hu p K hl hcn h))
  have hcount (t : ℕ) : C.d t = (U t).card := by
    rw [hdist]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  have hshift (t : ℕ) (ht : 0 < t) (hlt : t < p) :
      8 ≤ (U t).card ∧ ((U t).card ≤ A → p ∣ N*t) ∧
        (p ∣ N*t → 4 ≤ ((U t).image fun i => i % Nat.gcd t p).card) := by
    have h := hc C hlarge t ht (hper.symm ▸ hlt)
    have hcols := hcol t
    rw [hcount, hper] at h
    rw [hper] at hcols
    exact ⟨h.1, h.2.1, fun hn => (h.2.2 hn).trans hcols⟩
  refine ⟨kernel_card p N hp hN _ ?_ ?_, hshift⟩
  · intro t ht
    exact Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  · intro t ht
    obtain ⟨hs, hle⟩ := Finset.mem_filter.mp ht
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp
    exact (hshift t h (Finset.mem_range.mp hs)).2.1 hle

end SyracuseRigidity

theorem solution :
    ∀ A : ℕ, ∃ N m p₀ : ℕ, 0 < N ∧ A.factorial ∣ N ∧ 0 < m ∧ 0 < p₀ ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        p₀ ≤ w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        let U := fun t : ℕ => (Finset.range p).filter fun i =>
          w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0
        (K^m ≤ 2^p ∨ D ∣ syracuseAffineConstant w) →
          ((Finset.range p).filter fun t => (U t).card ≤ A).card ≤ N ∧
          ∀ t : ℕ, 0 < t → t < p →
            8 ≤ (U t).card ∧ ((U t).card ≤ A → p ∣ N*t) ∧
            (p ∣ N*t → 4 ≤ ((U t).image fun i => i % Nat.gcd t p).card) :=
  SyracuseRigidity.sparse_rotations SubspaceTheorem.p_adic_subspace_theorem
