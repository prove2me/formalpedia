-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:35:25.23082+00:00
-- url     : https://prove2.me/submissions/f9d6de46-81b3-4b0e-9892-86d619716cba

import Definitions.hex_76.hex_db.Def_DetSupportRank_DeterminantSupport_TestIdeal

noncomputable section
open scoped BigOperators

open DetSupportRank.DeterminantSupport

namespace P2M_6933f7e6

open MvPolynomial

/-- `E a = e^{a t}` as a formal power series in `t`. -/
def E (a : ℂ) : PowerSeries ℂ := PowerSeries.rescale a (PowerSeries.exp ℂ)

lemma E_add (a b : ℂ) : E a * E b = E (a + b) := PowerSeries.exp_mul_exp_eq_exp_add a b

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_pow (a : ℂ) (k : ℕ) : E a ^ k = E (k * a) := by
  induction k with
  | zero => simp [E_zero]
  | succ k ih =>
    rw [pow_succ, ih, E_add]
    congr 1
    push_cast
    ring

lemma E_prod {ι : Type*} (s : Finset ι) (a : ι → ℂ) : ∏ i ∈ s, E (a i) = E (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E_zero]
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, E_add]

lemma coeff_E (a : ℂ) (k : ℕ) : PowerSeries.coeff k (E a) = a ^ k * (k.factorial : ℂ)⁻¹ := by
  simp [E, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

variable {V : Type*} [Fintype V]

/-- The exponential evaluation `X_v ↦ e^{x_v t}`. -/
def Φ (x : V → ℂ) : MvPolynomial V ℤ →+* PowerSeries ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun v => E (x v))

/-- The linear form `m ↦ ∑ m_v x_v`. -/
def ell (x : V → ℂ) (m : V →₀ ℕ) : ℂ := ∑ v, (m v : ℂ) * x v

lemma Φ_apply (x : V → ℂ) (P : MvPolynomial V ℤ) :
    Φ x P = ∑ m ∈ P.support, PowerSeries.C ((P.coeff m : ℤ) : ℂ) * E (ell x m) := by
  rw [Φ, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  · simp
  · simp_rw [E_pow, E_prod]
    rfl

lemma coeff_Φ (x : V → ℂ) (P : MvPolynomial V ℤ) (k : ℕ) :
    PowerSeries.coeff k (Φ x P) =
      (∑ m ∈ P.support, ((P.coeff m : ℤ) : ℂ) * ell x m ^ k) * (k.factorial : ℂ)⁻¹ := by
  rw [Φ_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PowerSeries.coeff_C_mul, coeff_E, mul_assoc]

lemma esv_smul {n : ℕ} (k : ℕ) (t : ℂ) (y : Fin n → ℂ) :
    elementarySymmetricValue k (t • y) = t ^ k * elementarySymmetricValue k y := by
  unfold elementarySymmetricValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hS.2]

lemma eval_esymm {n : ℕ} (k : ℕ) (y : Fin n → ℂ) :
    MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℂ k) = elementarySymmetricValue k y := by
  simp [MvPolynomial.esymm, elementarySymmetricValue, map_sum, map_prod]

lemma eval_aeval' {σ τ : Type*} (f : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    eval z (aeval f P) = eval (fun i => eval z (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

lemma peval_aeval {σ : Type*} (g : σ → Polynomial ℂ) (t : ℂ) (P : MvPolynomial σ ℂ) :
    Polynomial.eval t (aeval g P) = eval (fun i => Polynomial.eval t (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]

/-- Symmetrized powers of a linear form vanish on the elementary zero set. -/
lemma key {n r : ℕ} (u : Fin n → ℂ) (y : Fin n → ℂ) (hy : y ∈ elementaryZeroSet n r)
    (b : ℕ) (hb1 : 1 ≤ b) (hbr : b ≤ r) :
    ∑ σ : Equiv.Perm (Fin n), (∑ j, u j * y (σ j)) ^ b = 0 := by
  classical
  set S : MvPolynomial (Fin n) ℂ :=
    ∑ σ : Equiv.Perm (Fin n), (∑ j, C (u j) * X (σ j)) ^ b with hS
  have hSsym : S.IsSymmetric := by
    intro e
    simp only [hS, map_sum, map_pow, map_mul, rename_C, rename_X]
    exact Equiv.sum_comp (Equiv.mulLeft e)
      (fun σ : Equiv.Perm (Fin n) => (∑ j, C (u j) * X (σ j)) ^ b)
  obtain ⟨P, hP⟩ := MvPolynomial.esymmAlgHom_surjective ℂ (σ := Fin n) (n := n)
    (le_of_eq (Fintype.card_fin n)) ⟨S, hSsym⟩
  have hP' : aeval (fun i : Fin n => esymm (Fin n) ℂ (i + 1)) P = S := by
    have := congrArg Subtype.val hP
    rw [esymmAlgHom_apply] at this
    exact this
  have hevalS : ∀ z : Fin n → ℂ,
      eval z S = ∑ σ : Equiv.Perm (Fin n), (∑ j, u j * z (σ j)) ^ b := by
    intro z
    simp [hS, map_sum, map_pow]
  have hevalP : ∀ z : Fin n → ℂ,
      eval z S = eval (fun i : Fin n => elementarySymmetricValue (i + 1) z) P := by
    intro z
    rw [← hP', eval_aeval']
    have : (fun i : Fin n => eval z (esymm (Fin n) ℂ (i + 1))) =
        fun i : Fin n => elementarySymmetricValue (i + 1) z := funext fun i => eval_esymm _ _
    rw [this]
  set c : Fin n → ℂ := fun i => elementarySymmetricValue (i + 1) y with hc
  set g : Fin n → Polynomial ℂ := fun i => Polynomial.C (c i) * Polynomial.X ^ (i.val + 1)
    with hg
  set Pi' : Polynomial ℂ := MvPolynomial.aeval g P with hPi
  have hPieval : ∀ t : ℂ, Pi'.eval t = t ^ b * eval y S := by
    intro t
    rw [hPi, peval_aeval]
    have h1 : (fun i : Fin n => Polynomial.eval t (g i)) =
        (fun i : Fin n => elementarySymmetricValue (i + 1) (t • y)) := by
      funext i
      rw [esv_smul]
      simp only [hg, hc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring
    rw [h1, ← hevalP, hevalS, hevalS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_pow, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hPi' : Pi' = Polynomial.C (eval y S) * Polynomial.X ^ b := by
    apply Polynomial.funext
    intro t
    rw [hPieval]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hdvd : ∀ p : MvPolynomial (Fin n) ℂ,
      Polynomial.X ^ (r + 1) ∣ MvPolynomial.aeval g p - Polynomial.C (constantCoeff p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have : MvPolynomial.aeval g (p + q) - Polynomial.C (constantCoeff (p + q)) =
          (MvPolynomial.aeval g p - Polynomial.C (constantCoeff p)) +
            (MvPolynomial.aeval g q - Polynomial.C (constantCoeff q)) := by
        simp only [map_add]
        ring
      rw [this]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hgi : Polynomial.X ^ (r + 1) ∣ g i := by
        by_cases hi : i.val + 1 ≤ r
        · have : c i = 0 := hy (i.val + 1) (by omega) hi
          simp [hg, this]
        · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
      have : MvPolynomial.aeval g (p * X i) - Polynomial.C (constantCoeff (p * X i)) =
          MvPolynomial.aeval g p * g i := by
        simp
      rw [this]
      exact dvd_mul_of_dvd_right hgi _
  have hcoeff : Pi'.coeff b = 0 := by
    have := (Polynomial.X_pow_dvd_iff.mp (hdvd P)) b (by omega)
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by omega), sub_zero] at this
    exact this
  rw [hPi', Polynomial.coeff_C_mul_X_pow, if_pos rfl] at hcoeff
  rw [← hevalS]
  exact hcoeff

end P2M_6933f7e6

open P2M_6933f7e6

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (q : MvPolynomial (Fin n) ℤ) (hq : HasTestLift q)
    (y : Fin n → ℂ) (hy : y ∈ elementaryZeroSet n r) : powerTest q r y = 0 := by
  obtain ⟨Q, hQJ, hQq⟩ := hq
  -- for each permutation, the exponential evaluation kills `Q`
  have hσ : ∀ σ : Equiv.Perm (Fin n), Φ (Sum.elim y (fun j => -y (σ j))) Q = 0 := by
    intro σ
    have hmem : Q ∈ permutationIdeal σ := by
      unfold testIdeal at hQJ
      exact (Submodule.mem_iInf _).mp hQJ σ
    have hle : permutationIdeal σ ≤ RingHom.ker (Φ (Sum.elim y (fun j => -y (σ j)))) := by
      unfold permutationIdeal
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, map_mul]
      simp only [Φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr, Sum.elim_inl,
        E_add, neg_add_cancel, E_zero, sub_self]
    exact hle hmem
  have hfac : ∀ k : ℕ, (k.factorial : ℂ)⁻¹ ≠ 0 := fun k =>
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hσr : ∀ σ : Equiv.Perm (Fin n),
      ∑ m ∈ Q.support, ((Q.coeff m : ℤ) : ℂ) * ell (Sum.elim y (fun j => -y (σ j))) m ^ r = 0 := by
    intro σ
    have := coeff_Φ (Sum.elim y (fun j => -y (σ j))) Q r
    rw [hσ σ, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (hfac r)
  -- averaging over permutations
  have hsum : ∀ m : (Fin n ⊕ Fin n) →₀ ℕ,
      ∑ σ : Equiv.Perm (Fin n), ell (Sum.elim y (fun j => -y (σ j))) m ^ r =
        (n.factorial : ℂ) * ell (Sum.elim y 0) m ^ r := by
    intro m
    set A : ℂ := ∑ i, (m (Sum.inl i) : ℂ) * y i with hA
    have hell0 : ell (Sum.elim y 0) m = A := by
      simp [ell, Fintype.sum_sum_type, hA]
    have hellσ : ∀ σ : Equiv.Perm (Fin n), ell (Sum.elim y (fun j => -y (σ j))) m =
        A + ∑ j, (-(m (Sum.inr j) : ℂ)) * y (σ j) := by
      intro σ
      simp [ell, Fintype.sum_sum_type, hA]
    simp_rw [hellσ, add_pow]
    rw [Finset.sum_comm, Finset.sum_range_succ]
    have hzero : ∀ a ∈ Finset.range r, ∑ σ : Equiv.Perm (Fin n),
        A ^ a * (∑ j, (-(m (Sum.inr j) : ℂ)) * y (σ j)) ^ (r - a) * (r.choose a : ℂ) = 0 := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [key (fun j => -(m (Sum.inr j) : ℂ)) y hy (r - a) (by omega) (by omega)]
      simp
    rw [Finset.sum_eq_zero hzero, zero_add, hell0]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_comm]
  have htot : ∑ m ∈ Q.support, ((Q.coeff m : ℤ) : ℂ) * ell (Sum.elim y 0) m ^ r = 0 := by
    have h1 : ∑ σ : Equiv.Perm (Fin n), ∑ m ∈ Q.support,
        ((Q.coeff m : ℤ) : ℂ) * ell (Sum.elim y (fun j => -y (σ j))) m ^ r = 0 :=
      Finset.sum_eq_zero fun σ _ => hσr σ
    rw [Finset.sum_comm] at h1
    simp_rw [← Finset.mul_sum, hsum] at h1
    have h2 : (n.factorial : ℂ) *
        ∑ m ∈ Q.support, ((Q.coeff m : ℤ) : ℂ) * ell (Sum.elim y 0) m ^ r = 0 := by
      rw [Finset.mul_sum]
      rw [← h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  -- relate to `q`
  have hcomp : Φ (Sum.elim y (0 : Fin n → ℂ)) = (Φ y).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun _ : Fin n => (1 : MvPolynomial (Fin n) ℤ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Φ]
    · intro v
      cases v with
      | inl i => simp [Φ]
      | inr j => simp [Φ, E_zero]
  have hQ : Φ (Sum.elim y 0) Q = Φ y q := by
    rw [hcomp, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, hQq]
  have h3 := coeff_Φ (Sum.elim y 0) Q r
  rw [htot, zero_mul, hQ, coeff_Φ] at h3
  have h4 := (mul_eq_zero.mp h3).resolve_right (hfac r)
  unfold powerTest
  exact h4
