-- Prove2me | solution 1 for OptCorrEqEFG.poly_ball_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:09:30.889512+00:00
-- url     : https://prove2.me/submissions/ed9ddf28-4d47-4803-a66a-c1e6ee90a4c9

import Mathlib
section PK_SolB_SG
open Filter Topology
namespace OptCorrEqEFG.BR.SG
noncomputable def l1 (p : Polynomial ℤ) : ℤ := ∑ a ∈ p.support, |p.coeff a|
lemma l1_eq_of_subset (p : Polynomial ℤ) (S : Finset ℕ) (h : p.support ⊆ S) :
    l1 p = ∑ a ∈ S, |p.coeff a| := by
  unfold l1
  apply Finset.sum_subset h
  intro x _ hx
  simp only [Polynomial.mem_support_iff, not_not] at hx
  simp [hx]
lemma l1_nonneg (p : Polynomial ℤ) : 0 ≤ l1 p := Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma l1_add (p q : Polynomial ℤ) : l1 (p + q) ≤ l1 p + l1 q := by
  classical
  have h1 : (p + q).support ⊆ p.support ∪ q.support := Polynomial.support_add
  rw [l1_eq_of_subset _ _ h1, l1_eq_of_subset p (p.support ∪ q.support) Finset.subset_union_left,
    l1_eq_of_subset q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _
lemma l1_zero : l1 0 = 0 := by simp [l1]
lemma l1_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (by linarith)
lemma l1_monomial (n : ℕ) (c : ℤ) : l1 (Polynomial.monomial n c) = |c| := by
  by_cases hc : c = 0
  · simp [hc, l1]
  · unfold l1; rw [Polynomial.support_monomial n hc]; simp
lemma l1_mul (p q : Polynomial ℤ) : l1 (p * q) ≤ l1 p * l1 q := by
  have hp := p.as_sum_support
  have hq := q.as_sum_support
  calc l1 (p * q) = l1 (∑ a ∈ p.support, ∑ b ∈ q.support,
        Polynomial.monomial (a + b) (p.coeff a * q.coeff b)) := by
          congr 1
          conv_lhs => rw [hp, hq, Finset.sum_mul_sum]
          simp [Polynomial.monomial_mul_monomial]
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, |p.coeff a * q.coeff b| := by
          refine (l1_sum _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          exact (l1_sum _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => l1_monomial _ _))
    _ = l1 p * l1 q := by
          unfold l1; rw [Finset.sum_mul_sum]; simp [abs_mul]
lemma l1_X_pow (e : ℕ) : l1 (Polynomial.X ^ e : Polynomial ℤ) = 1 := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, l1_monomial]; simp
lemma l1_one : l1 (1 : Polynomial ℤ) = 1 := by
  simpa using l1_X_pow 0
variable {n : ℕ}
def mon (z : ℝ) (x : Fin n → ℝ) (β : Fin n → ℕ) : ℝ := z ^ (∑ i, β i) * ∏ i, x i ^ β i
noncomputable def evZ (p : Polynomial ℤ) (z : ℝ) : ℝ := p.eval₂ (Int.castRingHom ℝ) z
theorem main (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (q : Fin n → MvPolynomial (Fin n) (Polynomial ℤ))
    (hq : ∀ i, ∀ γ ∈ (q i).support, ∑ j, γ j < d i)
    (H : ℕ) (hH : 1 ≤ H)
    (hqH : ∀ i, ∑ γ ∈ (q i).support, l1 ((q i).coeff γ) ≤ (H : ℤ)) :
    ∀ N (β : Fin n → ℕ), ∑ i, β i = N →
    ∃ c : ((i : Fin n) → Fin (d i)) → Polynomial ℤ,
      (∀ (z : ℝ) (x : Fin n → ℝ),
        (∀ i, z * x i ^ d i =
          MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) x (q i)) →
        mon z x β = ∑ α, evZ (c α) z * mon z x (fun i => (α i : ℕ))) ∧
      ∑ α, l1 (c α) ≤ (H : ℤ) ^ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro β hβ
  have hH' : (1 : ℤ) ≤ H := by exact_mod_cast hH
  by_cases hall : ∀ i, β i < d i
  · let α0 : (i : Fin n) → Fin (d i) := fun i => ⟨β i, hall i⟩
    refine ⟨fun α => if α = α0 then 1 else 0, ?_, ?_⟩
    · intro z x _
      rw [Finset.sum_eq_single α0]
      · simp [evZ, α0]
      · intro b _ hb; simp [hb, evZ]
      · simp
    · rw [Finset.sum_eq_single α0]
      · simp only [if_true, l1_one]
        exact one_le_pow₀ hH'
      · intro b _ hb; simp [hb, l1_zero]
      · simp
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    set β' : Fin n → ℕ := Function.update β i (β i - d i) with hβ'def
    have hβj : ∀ j, β j = β' j + if j = i then d i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [β']; omega
      · simp [β', hj]
    have hsum' : ∑ j, β j = ∑ j, β' j + d i := by
      rw [Finset.sum_congr rfl fun j _ => hβj j, Finset.sum_add_distrib]
      simp
    have hdi := hd i
    let bg : (Fin n →₀ ℕ) → Fin n → ℕ := fun γ j => β' j + γ j
    have key : ∀ γ : Fin n →₀ ℕ, ∃ c : ((i : Fin n) → Fin (d i)) → Polynomial ℤ,
        γ ∈ (q i).support →
        ((∀ (z : ℝ) (x : Fin n → ℝ),
          (∀ i, z * x i ^ d i =
            MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) x (q i)) →
          mon z x (bg γ) = ∑ α, evZ (c α) z * mon z x (fun i => (α i : ℕ))) ∧
        ∑ α, l1 (c α) ≤ (H : ℤ) ^ (N - d i + ∑ j, γ j)) := by
      intro γ
      by_cases hγ : γ ∈ (q i).support
      · have hlt := hq i γ hγ
        obtain ⟨c, hc⟩ := IH (N - d i + ∑ j, γ j) (by omega) (bg γ)
          (by simp only [bg, Finset.sum_add_distrib]; omega)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hγ⟩
    choose C hC using key
    refine ⟨fun α => ∑ γ ∈ (q i).support,
      (q i).coeff γ * Polynomial.X ^ (d i - 1 - ∑ j, γ j) * C γ α, ?_, ?_⟩
    · intro z x hsys
      have hprod : ∏ j, x j ^ β j = x i ^ d i * ∏ j, x j ^ β' j := by
        rw [Finset.prod_congr rfl fun j _ => by rw [hβj j, pow_add], Finset.prod_mul_distrib,
          mul_comm]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      have hmon : mon z x β = z ^ (∑ j, β' j) * z ^ (d i - 1) * (∏ j, x j ^ β' j) *
          (z * x i ^ d i) := by
        unfold mon
        rw [hprod, hsum']
        have : ∑ j, β' j + d i = ∑ j, β' j + (d i - 1) + 1 := by omega
        rw [this, pow_add, pow_add]; ring
      rw [hmon, hsys i, MvPolynomial.eval₂_eq', Finset.mul_sum]
      have hterm : ∀ γ ∈ (q i).support,
          z ^ (∑ j, β' j) * z ^ (d i - 1) * (∏ j, x j ^ β' j) *
            ((Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) ((q i).coeff γ) * ∏ j, x j ^ γ j) =
          ∑ α, (evZ ((q i).coeff γ) z * z ^ (d i - 1 - ∑ j, γ j) * evZ (C γ α) z) *
            mon z x (fun j => (α j : ℕ)) := by
        intro γ hγ
        have hlt := hq i γ hγ
        have h1 : z ^ (∑ j, β' j) * z ^ (d i - 1) =
            z ^ (d i - 1 - ∑ j, γ j) * z ^ (∑ j, bg γ j) := by
          rw [← pow_add, ← pow_add]; congr 1
          simp only [bg, Finset.sum_add_distrib]; omega
        have h2 : ∏ j, x j ^ bg γ j = (∏ j, x j ^ β' j) * ∏ j, x j ^ γ j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by simp [bg, pow_add]
        have hrep := ((hC γ hγ).1 z x hsys)
        unfold mon at hrep
        rw [h2] at hrep
        calc _ = evZ ((q i).coeff γ) z * z ^ (d i - 1 - ∑ j, γ j) *
              (z ^ (∑ j, bg γ j) * ((∏ j, x j ^ β' j) * ∏ j, x j ^ γ j)) := by
                rw [h1]; simp only [evZ, Polynomial.coe_eval₂RingHom]; ring
          _ = _ := by
                rw [hrep, Finset.mul_sum]
                refine Finset.sum_congr rfl fun α _ => ?_
                unfold mon; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      simp only [evZ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    · have hN : 1 ≤ N := by omega
      calc ∑ α, l1 (∑ γ ∈ (q i).support,
            (q i).coeff γ * Polynomial.X ^ (d i - 1 - ∑ j, γ j) * C γ α)
          ≤ ∑ α, ∑ γ ∈ (q i).support, l1 ((q i).coeff γ) * l1 (C γ α) := by
            refine Finset.sum_le_sum fun α _ => (l1_sum _ _).trans
              (Finset.sum_le_sum fun γ _ => ?_)
            refine (l1_mul _ _).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (l1_nonneg _)
            refine (l1_mul _ _).trans ?_
            rw [l1_X_pow, mul_one]
        _ = ∑ γ ∈ (q i).support, l1 ((q i).coeff γ) * ∑ α, l1 (C γ α) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun γ _ => by rw [Finset.mul_sum]
        _ ≤ ∑ γ ∈ (q i).support, l1 ((q i).coeff γ) * (H : ℤ) ^ (N - 1) := by
            refine Finset.sum_le_sum fun γ hγ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (l1_nonneg _)
            refine ((hC γ hγ).2).trans ?_
            have hlt := hq i γ hγ
            exact pow_le_pow_right₀ hH' (by omega)
        _ ≤ (H : ℤ) * (H : ℤ) ^ (N - 1) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hqH i) (pow_nonneg (by linarith) _)
        _ = (H : ℤ) ^ N := by
            rw [← pow_succ']; congr 1; omega
end OptCorrEqEFG.BR.SG
namespace OptCorrEqEFG.BR
theorem special_reduction (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (q : Fin n → MvPolynomial (Fin n) (Polynomial ℤ))
    (hq : ∀ i, ∀ γ ∈ (q i).support, ∑ j, γ j < d i)
    (H : ℕ) (hH : 1 ≤ H)
    (hqH : ∀ i, ∑ γ ∈ (q i).support, ∑ a ∈ ((q i).coeff γ).support,
      |((q i).coeff γ).coeff a| ≤ (H : ℤ))
    (β : Fin n → ℕ) :
    ∃ c : ((i : Fin n) → Fin (d i)) → Polynomial ℤ,
      (∀ (z : ℝ) (x : Fin n → ℝ),
        (∀ i, z * x i ^ d i =
          MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) x (q i)) →
        z ^ (∑ i, β i) * ∏ i, x i ^ β i =
          ∑ α, (c α).eval₂ (Int.castRingHom ℝ) z *
            (z ^ (∑ i, (α i : ℕ)) * ∏ i, x i ^ (α i : ℕ))) ∧
      ∑ α, ∑ a ∈ (c α).support, |(c α).coeff a| ≤ (H : ℤ) ^ (∑ i, β i) := by
  obtain ⟨c, h1, h2⟩ := SG.main d hd q hq H hH hqH (∑ i, β i) β rfl
  exact ⟨c, h1, h2⟩
end OptCorrEqEFG.BR

end PK_SolB_SG

section PK_SolB_NRM
open Polynomial
namespace OptCorrEqEFG.BR.NRM
structure SN {R : Type} [CommRing R] (ν : R → ℤ) : Prop where
  zero : ν 0 = 0
  one : ν 1 ≤ 1
  nonneg : ∀ a, 0 ≤ ν a
  add : ∀ a b, ν (a + b) ≤ ν a + ν b
  mul : ∀ a b, ν (a * b) ≤ ν a * ν b
  neg : ∀ a, ν (-a) = ν a
def lift {R : Type} [CommRing R] (ν : R → ℤ) (p : R[X]) : ℤ := ∑ i ∈ p.support, ν (p.coeff i)
section
variable {R : Type} [CommRing R] {ν : R → ℤ}
theorem lift_eq_of_subset (h : SN ν) (p : R[X]) (s : Finset ℕ) (hs : p.support ⊆ s) :
    lift ν p = ∑ i ∈ s, ν (p.coeff i) := by
  unfold lift
  apply Finset.sum_subset hs
  intro i _ hi
  rw [Polynomial.notMem_support_iff.mp hi, h.zero]
theorem lift_nonneg (h : SN ν) (p : R[X]) : 0 ≤ lift ν p :=
  Finset.sum_nonneg fun _ _ => h.nonneg _
theorem lift_zero : lift ν (0 : R[X]) = 0 := by simp [lift]
theorem lift_add (h : SN ν) (p q : R[X]) : lift ν (p + q) ≤ lift ν p + lift ν q := by
  classical
  rw [lift_eq_of_subset h (p+q) (p.support ∪ q.support) Polynomial.support_add,
      lift_eq_of_subset h p (p.support ∪ q.support) Finset.subset_union_left,
      lift_eq_of_subset h q (p.support ∪ q.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact h.add _ _
theorem lift_sum (h : SN ν) {ι : Type} (s : Finset ι) (f : ι → R[X]) :
    lift ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, lift ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lift_add h _ _).trans (by linarith)
theorem lift_monomial (h : SN ν) (n : ℕ) (c : R) : lift ν (monomial n c) = ν c := by
  classical
  rw [lift_eq_of_subset h _ {n} (Polynomial.support_monomial_subset n c)]
  simp
theorem lift_neg (h : SN ν) (p : R[X]) : lift ν (-p) = lift ν p := by
  unfold lift
  rw [Polynomial.support_neg]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_neg, h.neg]
theorem lift_mul (h : SN ν) (p q : R[X]) : lift ν (p * q) ≤ lift ν p * lift ν q := by
  classical
  have e : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  rw [e]
  calc _ ≤ ∑ i ∈ p.support, lift ν (∑ j ∈ q.support, monomial (i+j) (p.coeff i * q.coeff j)) :=
        lift_sum h _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i * q.coeff j) :=
        Finset.sum_le_sum fun i _ => (lift_sum h _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun j _ => lift_monomial h _ _))
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h.mul _ _
    _ = lift ν p * lift ν q := by rw [lift, lift, Finset.sum_mul_sum]
theorem lift_one (h : SN ν) : lift ν (1 : R[X]) ≤ 1 := by
  rw [← Polynomial.C_1, ← Polynomial.monomial_zero_left, lift_monomial h]
  exact h.one
theorem lift_SN (h : SN ν) : SN (lift ν) :=
  ⟨lift_zero, lift_one h, lift_nonneg h, lift_add h, lift_mul h, lift_neg h⟩
theorem lift_prod (h : SN ν) {ι : Type} (s : Finset ι) (f : ι → R[X]) :
    lift ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, lift ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lift_one h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (lift_mul h _ _).trans (mul_le_mul_of_nonneg_left ih (lift_nonneg h _))
theorem lift_X (h : SN ν) : lift ν (X : R[X]) = ν 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, lift_monomial h]
theorem lift_C (h : SN ν) (c : R) : lift ν (C c) = ν c := by
  rw [← Polynomial.monomial_zero_left, lift_monomial h]
end
theorem absSN : SN (fun a : ℤ => |a|) :=
  ⟨abs_zero, by simp, abs_nonneg, abs_add_le, fun a b => (abs_mul a b).le, abs_neg⟩
end OptCorrEqEFG.BR.NRM
namespace OptCorrEqEFG.BR
open NRM
theorem charpoly_l1_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Polynomial ℤ)) :
    ∑ i ∈ M.charpoly.support, ∑ a ∈ (M.charpoly.coeff i).support, |(M.charpoly.coeff i).coeff a| ≤
      ((Fintype.card ι).factorial : ℤ) *
        ∏ j, (1 + ∑ i, ∑ a ∈ (M i j).support, |(M i j).coeff a|) := by
  have h1 : SN (fun a : ℤ => |a|) := absSN
  have h2 : SN (lift (fun a : ℤ => |a|)) := lift_SN h1
  change lift (lift (fun a : ℤ => |a|)) M.charpoly ≤ _ *
    ∏ j, (1 + ∑ i, lift (fun a : ℤ => |a|) (M i j))
  set l1 := lift (fun a : ℤ => |a|) with hl1
  set c : ι → ℤ := fun j => 1 + ∑ i, l1 (M i j) with hc
  have hsum : ∀ i j, l1 (M i j) ≤ ∑ i', l1 (M i' j) := fun i j =>
    Finset.single_le_sum (f := fun i' => l1 (M i' j)) (fun i' _ => lift_nonneg h1 _)
      (Finset.mem_univ i)
  have entry : ∀ i j, lift l1 (Matrix.charmatrix M i j) ≤ c j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.charmatrix_apply_eq, sub_eq_add_neg]
      refine (lift_add h2 _ _).trans ?_
      rw [lift_neg h2, lift_X h2, lift_C h2]
      have : l1 1 ≤ 1 := lift_one h1
      have := hsum i i
      simp only [hc]; linarith
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, lift_neg h2, lift_C h2]
      have := hsum i j
      simp only [hc]; linarith
  have hc0 : ∀ j, 0 ≤ c j := fun j => (lift_nonneg h2 _).trans (entry j j)
  rw [Matrix.charpoly, Matrix.det_apply]
  refine (lift_sum h2 _ _).trans ?_
  have hσ : ∀ σ : Equiv.Perm ι,
      lift l1 (Equiv.Perm.sign σ • ∏ i, Matrix.charmatrix M (σ i) i) ≤ ∏ j, c j := by
    intro σ
    have hp : lift l1 (∏ i, Matrix.charmatrix M (σ i) i) ≤ ∏ j, c j :=
      (lift_prod h2 _ _).trans
        (Finset.prod_le_prod (fun i _ => lift_nonneg h2 _) (fun i _ => entry (σ i) i))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]; exact hp
    · rw [hs, Units.neg_smul, one_smul, lift_neg h2]; exact hp
  calc _ ≤ ∑ σ : Equiv.Perm ι, ∏ j, c j := Finset.sum_le_sum fun σ _ => hσ σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
def L {σ : Type} (p : MvPolynomial σ ℤ) : ℤ := ∑ m ∈ p.support, |p.coeff m|
theorem L_eq_of_subset {σ : Type} (p : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : p.support ⊆ s) : L p = ∑ m ∈ s, |p.coeff m| := by
  unfold L
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
theorem L_nonneg {σ : Type} (p : MvPolynomial σ ℤ) : 0 ≤ L p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem L_add {σ : Type} (p q : MvPolynomial σ ℤ) : L (p + q) ≤ L p + L q := by
  classical
  rw [L_eq_of_subset (p+q) (p.support ∪ q.support) MvPolynomial.support_add,
      L_eq_of_subset p (p.support ∪ q.support) Finset.subset_union_left,
      L_eq_of_subset q (p.support ∪ q.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _
theorem L_neg {σ : Type} (p : MvPolynomial σ ℤ) : L (-p) = L p := by
  unfold L
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.coeff_neg, abs_neg]
theorem L_sum {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    L (∑ i ∈ s, f i) ≤ ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (L_add _ _).trans (by linarith)
theorem L_monomial {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : L (MvPolynomial.monomial s c) = |c| := by
  classical
  rw [L_eq_of_subset _ {s} MvPolynomial.support_monomial_subset]
  simp
theorem L_mul {σ : Type} (p q : MvPolynomial σ ℤ) : L (p * q) ≤ L p * L q := by
  classical
  have e : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      MvPolynomial.monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul]
  rw [e]
  calc _ ≤ ∑ i ∈ p.support,
        L (∑ j ∈ q.support, MvPolynomial.monomial (i+j) (p.coeff i * q.coeff j)) := L_sum _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |p.coeff i * q.coeff j| :=
        Finset.sum_le_sum fun i _ => (L_sum _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun j _ => L_monomial _ _))
    _ = L p * L q := by
        rw [L, L, Finset.sum_mul_sum]
        simp_rw [abs_mul]
theorem L_X {σ : Type} (i : σ) : L (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
  rw [MvPolynomial.X, L_monomial, abs_one]
theorem L_C (a : ℤ) {σ : Type} : L (MvPolynomial.C a : MvPolynomial σ ℤ) = |a| := by
  rw [MvPolynomial.C_apply, L_monomial]
theorem L_pderiv {σ : Type} (i : σ) (p : MvPolynomial σ ℤ) :
    L (MvPolynomial.pderiv i p) ≤ (p.totalDegree : ℤ) * L p := by
  classical
  have e : MvPolynomial.pderiv i p = ∑ v ∈ p.support,
      MvPolynomial.monomial (v - Finsupp.single i 1) (p.coeff v * (v i : ℤ)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    simp_rw [MvPolynomial.pderiv_monomial]
  rw [e]
  refine (L_sum _ _).trans ?_
  rw [L, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [L_monomial, abs_mul, Nat.abs_cast, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : v i ≤ v.sum (fun _ e => e) := by
    by_cases hi : i ∈ v.support
    · exact Finset.single_le_sum (f := fun j => v j) (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  exact_mod_cast h1.trans (MvPolynomial.le_totalDegree hv)
end OptCorrEqEFG.BR

end PK_SolB_NRM

section PK_SolB_LIM
open Filter Topology
namespace OptCorrEqEFG.BR.LIM
open Polynomial in
theorem cauchy_int (f : Polynomial ℤ) (hf : f ≠ 0) (S : ℤ) (hS : ∀ i, |f.coeff i| ≤ S)
    (x : ℝ) (hx : (f.map (Int.castRingHom ℝ)).eval x = 0) : |x| ≤ 1 + (S : ℝ) := by
  set p : ℝ[X] := f.map (Int.castRingHom ℝ) with hp
  have hp0 : p ≠ 0 := by
    rw [hp]; exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hf
  have hroot : p.IsRoot x := hx
  have h1 := hroot.norm_lt_cauchyBound hp0
  have hS0 : (0 : ℝ) ≤ S := by
    have := hS 0; exact_mod_cast (abs_nonneg _).trans this
  have hlead : (1 : ℝ) ≤ ‖p.leadingCoeff‖ := by
    have hl : p.leadingCoeff = (f.leadingCoeff : ℝ) := by
      rw [hp, leadingCoeff_map_of_injective (RingHom.injective_int _)]; rfl
    rw [hl, Real.norm_eq_abs, ← Int.cast_abs]
    have : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf
    exact_mod_cast Int.one_le_abs this
  have hcoef : ∀ i, ‖p.coeff i‖ ≤ (S : ℝ) := by
    intro i
    rw [hp, coeff_map, Real.norm_eq_abs]
    have : (|f.coeff i| : ℝ) ≤ S := by exact_mod_cast hS i
    simpa [Int.cast_abs] using this
  have hsup : (((Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) : NNReal) : ℝ) ≤ S := by
    have : (Finset.range p.natDegree).sup (‖p.coeff ·‖₊) ≤ (⟨(S : ℝ), hS0⟩ : NNReal) :=
      Finset.sup_le fun i _ => by
        exact NNReal.coe_le_coe.1 (hcoef i)
    exact_mod_cast this
  have hcb : (cauchyBound p : ℝ) ≤ S + 1 := by
    simp only [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm]
    have hpos : (0 : ℝ) < ‖p.leadingCoeff‖ := by linarith
    have : (((Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) : NNReal) : ℝ) /
        ‖p.leadingCoeff‖ ≤ S := by
      rw [div_le_iff₀ hpos]
      calc _ ≤ (S : ℝ) := hsup
        _ ≤ S * ‖p.leadingCoeff‖ := le_mul_of_one_le_right hS0 hlead
    linarith
  have : (‖x‖₊ : ℝ) < cauchyBound p := by exact_mod_cast h1
  rw [coe_nnnorm, Real.norm_eq_abs] at this
  linarith
end OptCorrEqEFG.BR.LIM
namespace OptCorrEqEFG.BR
open OptCorrEqEFG.BR.LIM in
theorem limit_root_bound (χ : Polynomial (Polynomial ℤ)) (hχ : χ.Monic)
    (z t : ℕ → ℝ) (tb : ℝ) (hz0 : ∀ n, z n ≠ 0) (hz : Tendsto z atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 tb))
    (hroot : ∀ n, χ.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (z n)) (z n * t n) = 0) :
    |tb| ≤ 1 + ∑ i ∈ χ.support, ∑ a ∈ (χ.coeff i).support, ((|(χ.coeff i).coeff a| : ℤ) : ℝ) := by
  have hχ0 : χ ≠ 0 := hχ.ne_zero
  have hS : χ.support.Nonempty := Polynomial.support_nonempty.2 hχ0
  obtain ⟨m, hm⟩ : ∃ m, m = χ.support.inf' hS (fun i => (χ.coeff i).natTrailingDegree + i) :=
    ⟨_, rfl⟩
  have hle : ∀ i ∈ χ.support, ∀ a ∈ (χ.coeff i).support, m ≤ a + i := by
    intro i hi a ha
    have h1 : m ≤ (χ.coeff i).natTrailingDegree + i := hm ▸ Finset.inf'_le _ hi
    have h2 := Polynomial.natTrailingDegree_le_of_mem_supp a ha
    omega
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℝ, g = fun w s => ∑ i ∈ χ.support, ∑ a ∈ (χ.coeff i).support,
    (((χ.coeff i).coeff a : ℤ) : ℝ) * w ^ (a + i - m) * s ^ i := ⟨_, rfl⟩
  have hfac : ∀ w s : ℝ, χ.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) w) (w * s) =
      w ^ m * g w s := by
    intro w s
    rw [hg, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h := hle i hi a ha
    have hp : w ^ a * w ^ i = w ^ m * w ^ (a + i - m) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_cancel' h]
    simp only [eq_intCast]
    rw [mul_pow]
    linear_combination (((χ.coeff i).coeff a : ℝ) * s ^ i) * hp
  have hcont : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := by
    rw [hg]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_
    fun_prop
  have hgz : ∀ n, g (z n) (t n) = 0 := by
    intro n
    have := hroot n
    rw [hfac] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (hz0 n))
  have hlim : Tendsto (fun n => g (z n) (t n)) atTop (𝓝 (g 0 tb)) :=
    (hcont.tendsto (0, tb)).comp (hz.prodMk_nhds ht)
  have hg0 : g 0 tb = 0 := by
    have hc : (fun n => g (z n) (t n)) = fun _ => (0 : ℝ) := funext hgz
    rw [hc] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℤ, b = fun i => ∑ a ∈ (χ.coeff i).support,
    if a + i = m then (χ.coeff i).coeff a else 0 := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f : Polynomial ℤ, f = ∑ i ∈ χ.support, Polynomial.C (b i) * Polynomial.X ^ i :=
    ⟨_, rfl⟩
  have hfcoeff : ∀ j, f.coeff j = if j ∈ χ.support then b j else 0 := by
    intro j
    simp only [hfd, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  obtain ⟨i0, hi0, hmi0⟩ := Finset.exists_mem_eq_inf' hS (fun i => (χ.coeff i).natTrailingDegree + i)
  have hb0 : b i0 ≠ 0 := by
    have hne : χ.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 hi0
    have : b i0 = (χ.coeff i0).trailingCoeff := by
      rw [hb]; dsimp only
      rw [Finset.sum_eq_single (χ.coeff i0).natTrailingDegree]
      · rw [if_pos (by rw [← hm] at hmi0; omega)]; rfl
      · intro a _ ha
        rw [if_neg]; rw [← hm] at hmi0; omega
      · intro h; exact absurd (Polynomial.natTrailingDegree_mem_support_of_nonzero hne) h
    rw [this]; exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hne
  have hf0 : f ≠ 0 := by
    intro h
    have := hfcoeff i0
    rw [h, if_pos hi0, Polynomial.coeff_zero] at this
    exact hb0 this.symm
  set Sint : ℤ := ∑ i ∈ χ.support, ∑ a ∈ (χ.coeff i).support, |(χ.coeff i).coeff a| with hSint
  have hSb : ∀ j, |f.coeff j| ≤ Sint := by
    intro j
    rw [hfcoeff j]
    have hnn : ∀ i ∈ χ.support, 0 ≤ ∑ a ∈ (χ.coeff i).support, |(χ.coeff i).coeff a| :=
      fun i _ => Finset.sum_nonneg fun a _ => abs_nonneg _
    split_ifs with hj
    · rw [hb]; dsimp only
      calc |∑ a ∈ (χ.coeff j).support, if a + j = m then (χ.coeff j).coeff a else 0| ≤ ∑ a ∈ (χ.coeff j).support, |if a + j = m then (χ.coeff j).coeff a else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ (χ.coeff j).support, |(χ.coeff j).coeff a| := by
            refine Finset.sum_le_sum fun a _ => ?_
            split_ifs <;> simp
        _ ≤ Sint := Finset.single_le_sum hnn hj
    · simpa using Finset.sum_nonneg hnn
  have hfeval : (f.map (Int.castRingHom ℝ)).eval tb = 0 := by
    rw [← hg0, Polynomial.eval_map, hfd, hg]
    simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hb]
    simp only [eq_intCast, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h := hle i hi a ha
    by_cases hai : a + i = m
    · rw [if_pos hai, show a + i - m = 0 by omega]; simp
    · rw [if_neg hai, zero_pow (by omega)]; simp
  have := cauchy_int f hf0 Sint hSb tb hfeval
  calc |tb| ≤ 1 + (Sint : ℝ) := this
    _ = _ := by rw [hSint]; push_cast; rfl
end OptCorrEqEFG.BR

end PK_SolB_LIM

section PK_SolB_ANA
open Filter Topology MvPolynomial
namespace OptCorrEqEFG.BR.ANA
theorem hasStrict {k : ℕ} (P : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    HasStrictFDerivAt (fun y => eval y P)
      (∑ j, (eval x (pderiv j P)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : (∑ j, (eval x (pderiv j (C a : MvPolynomial (Fin k) ℝ))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) = 0 := by
      simp
    rw [this]
    simpa using hasStrictFDerivAt_const (𝕜 := ℝ) a x
  | add p q hp hq =>
    have h2 : (fun y => eval y (p + q)) = fun y => eval y p + eval y q := by
      funext y; simp
    rw [h2]
    refine (hp.add hq).congr_fderiv ?_
    simp [Finset.sum_add_distrib, add_smul]
  | mul_X p i hp =>
    have hXi : HasStrictFDerivAt (fun y : Fin k → ℝ => y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i) x :=
      hasStrictFDerivAt_apply i x
    have h2 : (fun y => eval y (p * X i)) = fun y => eval y p * y i := by
      funext y; simp
    rw [h2]
    refine (hp.mul hXi).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Derivation.leibniz,
      pderiv_X, map_add, map_mul, eval_X]
    simp only [Pi.single_apply, apply_ite (eval x), map_one, map_zero, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    simp [eq_comm]
theorem path_false {n : ℕ} (F : MvPolynomial (Fin (n+1)) ℝ) (y : Fin (n+1) → ℝ)
    (hmin : ∀ᶠ w in 𝓝 y, eval w F ≤ 0 → y 0 ≤ w 0) (v : Fin (n+1) → ℝ) (hv : v 0 < 0)
    (hneg : ∀ᶠ s in 𝓝[>] (0:ℝ), eval (y + s • v) F ≤ 0) : False := by
  have hp : Tendsto (fun s : ℝ => y + s • v) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous (fun s : ℝ => y + s • v) := continuous_const.add (continuous_id.smul continuous_const)
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := hp.eventually hmin
  have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs1, hs2, hs3⟩ := (h1.and (hneg.and h2)).exists
  have := hs1 hs2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  nlinarith
theorem crit {n : ℕ} (F : MvPolynomial (Fin (n+1)) ℝ) (y : Fin (n+1) → ℝ)
    (hy : eval y F ≤ 0) (hmin : ∀ᶠ w in 𝓝 y, eval w F ≤ 0 → y 0 ≤ w 0) :
    eval y F = 0 ∧ ∀ i : Fin (n+1), i ≠ 0 → eval y (pderiv i F) = 0 := by
  have hcont : ∀ v : Fin (n+1) → ℝ, Continuous (fun s : ℝ => eval (y + s • v) F) := fun v =>
    (MvPolynomial.continuous_eval F).comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : eval y F = 0 := by
    by_contra hne
    have hlt : eval y F < 0 := lt_of_le_of_ne hy hne
    let v : Fin (n+1) → ℝ := -Pi.single 0 1
    have ht : Tendsto (fun s : ℝ => eval (y + s • v) F) (𝓝[>] 0) (𝓝 (eval y F)) := by
      have := (hcont v).tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine path_false F y hmin v (by simp [v]) ?_
    exact (ht.eventually_lt_const hlt).mono fun s hs => hs.le
  refine ⟨h0, fun i hi => ?_⟩
  by_contra hai
  set a : Fin (n+1) → ℝ := fun j => eval y (pderiv j F) with ha
  have hai' : a i ≠ 0 := hai
  let c : ℝ := (|a 0| + 1) / a i
  let v : Fin (n+1) → ℝ := -Pi.single 0 1 - c • Pi.single i 1
  have hv0 : v 0 = -1 := by
    simp [v, Pi.single_apply, hi.symm, Ne.symm hi]
  have hpath : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have hF : HasFDerivAt (fun w => eval w F)
      (∑ j, (eval y (pderiv j F)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) j)
      (y + (0:ℝ) • v) := by
    simpa using (hasStrict F y).hasFDerivAt
  have hg := hF.comp_hasDerivAt (0:ℝ) hpath
  have hval : (∑ j, (eval y (pderiv j F)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) j) v = -a 0 - c * a i := by
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, v, Pi.sub_apply, Pi.neg_apply]
    simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ha]
    ring
  have hc : c * a i = |a 0| + 1 := by
    simp only [c]; field_simp
  have hneg' : (∑ j, (eval y (pderiv j F)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) j) v < 0 := by
    rw [hval, hc]; have := neg_abs_le (a 0); linarith
  have hsl := hg.tendsto_slope_zero_right
  have hev := hsl.eventually_lt_const hneg'
  have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  refine path_false F y hmin v (by rw [hv0]; norm_num) ?_
  filter_upwards [hev, h2] with s hs hs0
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at hs
  have : eval (y + s • v) F = s * (s⁻¹ * eval (y + s • v) F) := by field_simp
  rw [this]
  exact (mul_neg_of_pos_of_neg hs0 hs).le
theorem evalF {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (D : ℕ) (z : ℝ) (y : Fin n → ℝ) :
    eval y (C (D:ℝ) * P - C z * ∑ j, X j ^ D) = D * eval y P - z * ∑ j, y j ^ D := by
  simp
theorem evalDF {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (D : ℕ) (z : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    eval y (pderiv i (C (D:ℝ) * P - C z * ∑ j, X j ^ D)) =
      D * eval y (pderiv i P) - z * (D * y i ^ (D - 1)) := by
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
end OptCorrEqEFG.BR.ANA
namespace OptCorrEqEFG.BR
open OptCorrEqEFG.BR.ANA in
theorem critical_sequence (k : ℕ) (Q : MvPolynomial (Fin k) ℝ)
    (hQ : ∃ x, MvPolynomial.eval x Q = 0) (D : ℕ) (hD : Even D) (hD2 : 2 ≤ D)
    (P : MvPolynomial (Fin (k+1)) ℝ)
    (hP : P = (MvPolynomial.rename Fin.succ Q) ^ 2 +
      (MvPolynomial.X 0 - ∑ i : Fin k, MvPolynomial.X i.succ ^ 2) ^ 2) :
    ∃ (z : ℕ → ℝ) (y : ℕ → Fin (k+1) → ℝ) (yb : Fin (k+1) → ℝ),
      (∀ n, 0 < z n) ∧ Tendsto z atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 yb) ∧
      MvPolynomial.eval (fun i => yb i.succ) Q = 0 ∧
      ∀ n, (∀ i : Fin k, z n * y n i.succ ^ (D - 1) =
              MvPolynomial.eval (y n) (MvPolynomial.pderiv i.succ P)) ∧
        z n * y n 0 ^ D = MvPolynomial.eval (y n) (MvPolynomial.C (D : ℝ) * P -
          ∑ i : Fin k, MvPolynomial.X i.succ * MvPolynomial.pderiv i.succ P) := by
  obtain ⟨x0, hx0⟩ := hQ
  have evalP : ∀ y : Fin (k+1) → ℝ, eval y P =
      (eval (fun i => y i.succ) Q) ^ 2 + (y 0 - ∑ i : Fin k, y i.succ ^ 2) ^ 2 := by
    intro y; subst hP; simp [eval_rename, Function.comp_def]
  have Pnn : ∀ y, 0 ≤ eval y P := fun y => by rw [evalP]; positivity
  have hDpos : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD0 : D ≠ 0 := by omega
  set F : ℝ → MvPolynomial (Fin (k+1)) ℝ := fun z => C (D:ℝ) * P - C z * ∑ j, X j ^ D with hFdef
  have Gnn : ∀ w : Fin (k+1) → ℝ, 0 ≤ ∑ j, w j ^ D := fun w =>
    Finset.sum_nonneg fun j _ => hD.pow_nonneg _
  set r : ℝ := ∑ i, x0 i ^ 2 with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg _
  set R : ℝ := r + 2 with hR
  have hRpos : 0 < R := by linarith
  let ystar : Fin (k+1) → ℝ := Fin.cons r x0
  have ys0 : ystar 0 = r := rfl
  have yss : ∀ i, ystar i.succ = x0 i := fun i => rfl
  have hPys : eval ystar P = 0 := by
    rw [evalP]; simp only [yss, ys0]; simp [hx0, hr]
  let z : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have zpos : ∀ n, 0 < z n := fun n => by positivity
  let K : Set (Fin (k+1) → ℝ) := Metric.closedBall 0 R
  let S : ℕ → Set (Fin (k+1) → ℝ) := fun n => K ∩ {w | eval w (F (z n)) ≤ 0}
  have Scomp : ∀ n, IsCompact (S n) := fun n =>
    (isCompact_closedBall 0 R).inter_right (isClosed_le (MvPolynomial.continuous_eval _) continuous_const)
  have sqb : ∀ t : ℝ, t ^ 2 ≤ r → |t| < R := by
    intro t ht
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have ysK : ystar ∈ K := by
    simp only [K, Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hRpos.le).2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [ys0, Real.norm_eq_abs, abs_of_nonneg hr0]; linarith
    · rw [yss, Real.norm_eq_abs]
      exact (sqb _ (Finset.single_le_sum (f := fun i => x0 i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i))).le
  have ysS : ∀ n, ystar ∈ S n := fun n => ⟨ysK, by
    show eval ystar (F (z n)) ≤ 0
    simp only [hFdef, evalF, hPys, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg (zpos n).le (Gnn _)⟩
  have hex : ∀ n, ∃ w ∈ S n, IsMinOn (fun w : Fin (k+1) → ℝ => w 0) (S n) w := fun n =>
    (Scomp n).exists_isMinOn ⟨ystar, ysS n⟩ (continuous_apply 0).continuousOn
  choose y hyS hymin using hex
  have hyK : ∀ n, y n ∈ K := fun n => (hyS n).1
  obtain ⟨yb, -, φ, hφ, hconv⟩ := (isCompact_closedBall (0 : Fin (k+1) → ℝ) R).tendsto_subseq hyK
  have Gb : ∀ w ∈ K, ∑ j, w j ^ D ≤ (k+1) * R ^ D := by
    intro w hw
    have hw' : ‖w‖ ≤ R := by simpa [K] using hw
    calc ∑ j, w j ^ D ≤ ∑ _j : Fin (k+1), R ^ D := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← hD.pow_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm w j).trans hw') _
      _ = (k+1) * R ^ D := by simp
  have hzφ : Tendsto (fun m => z (φ m)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hineq : ∀ n, (D:ℝ) * eval (y n) P ≤ z n * ((k+1) * R ^ D) := by
    intro n
    have h1 : eval (y n) (F (z n)) ≤ 0 := (hyS n).2
    simp only [hFdef, evalF] at h1
    have := mul_le_mul_of_nonneg_left (Gb _ (hyK n)) (zpos n).le
    linarith
  have hPyb : eval yb P = 0 := by
    have t1 : Tendsto (fun m => (D:ℝ) * eval (y (φ m)) P) atTop (𝓝 ((D:ℝ) * eval yb P)) :=
      ((MvPolynomial.continuous_eval P).tendsto yb |>.comp hconv).const_mul _
    have t2 : Tendsto (fun m => z (φ m) * ((k+1) * R ^ D)) atTop (𝓝 0) := by
      simpa using hzφ.mul_const ((k+1) * R ^ D)
    have := le_of_tendsto_of_tendsto' t1 t2 (fun m => hineq (φ m))
    have := Pnn yb
    nlinarith
  rw [evalP] at hPyb
  have hQyb : eval (fun i => yb i.succ) Q = 0 := by
    have h1 := sq_nonneg (eval (fun i => yb i.succ) Q)
    have h2 := sq_nonneg (yb 0 - ∑ i : Fin k, yb i.succ ^ 2)
    have : (eval (fun i => yb i.succ) Q) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have hyb0 : yb 0 = ∑ i : Fin k, yb i.succ ^ 2 := by
    have h1 := sq_nonneg (eval (fun i => yb i.succ) Q)
    have h2 := sq_nonneg (yb 0 - ∑ i : Fin k, yb i.succ ^ 2)
    have : (yb 0 - ∑ i : Fin k, yb i.succ ^ 2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  have hyb0r : yb 0 ≤ r := by
    have t : Tendsto (fun m => y (φ m) 0) atTop (𝓝 (yb 0)) :=
      ((continuous_apply 0).tendsto yb).comp hconv
    refine le_of_tendsto' t fun m => ?_
    have := (hymin (φ m)) (ysS (φ m))
    simpa [ys0] using this
  have hybB : yb ∈ Metric.ball (0 : Fin (k+1) → ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hRpos]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · have : 0 ≤ yb 0 := by rw [hyb0]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg this]; linarith
    · rw [Real.norm_eq_abs]
      refine sqb _ ?_
      calc yb i.succ ^ 2 ≤ ∑ j : Fin k, yb j.succ ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin k => yb j.succ ^ 2) (fun j _ => sq_nonneg _)
              (Finset.mem_univ i)
        _ = yb 0 := hyb0.symm
        _ ≤ r := hyb0r
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hconv.eventually (Metric.isOpen_ball.mem_nhds hybB))
  refine ⟨fun m => z (φ (m + N)), fun m => y (φ (m + N)), yb, fun m => zpos _,
    hzφ.comp (tendsto_add_atTop_nat N), hconv.comp (tendsto_add_atTop_nat N), hQyb, ?_⟩
  intro m
  have hin : y (φ (m + N)) ∈ Metric.ball (0 : Fin (k+1) → ℝ) R := hN (m + N) (by omega)
  have hc := crit (F (z (φ (m + N)))) (y (φ (m + N))) (hyS _).2 (by
    filter_upwards [Metric.isOpen_ball.mem_nhds hin] with w hw hwF
    exact (hymin (φ (m + N))) ⟨Metric.ball_subset_closedBall hw, hwF⟩)
  obtain ⟨h0, hder⟩ := hc
  set Y := y (φ (m + N)) with hY
  set Z := z (φ (m + N)) with hZ
  have hcr : ∀ i : Fin k, Z * Y i.succ ^ (D - 1) = eval Y (pderiv i.succ P) := by
    intro i
    have := hder i.succ (Fin.succ_ne_zero i)
    simp only [hFdef, evalDF] at this
    have h2 : (D:ℝ) * (eval Y (pderiv i.succ P) - Z * Y i.succ ^ (D - 1)) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hDpos.ne'
    · linarith
  refine ⟨hcr, ?_⟩
  simp only [hFdef] at h0
  rw [evalF, Fin.sum_univ_succ] at h0
  have hs : ∑ i : Fin k, Y i.succ * eval Y (pderiv i.succ P) = Z * ∑ i : Fin k, Y i.succ ^ D := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hcr i]
    have := mul_pow_sub_one hD0 (Y i.succ)
    rw [← this]; ring
  simp only [map_sub, map_mul, eval_C, map_sum, eval_X]
  rw [hs]
  linarith
end OptCorrEqEFG.BR

end PK_SolB_ANA

section PK_SolB_AsmA
open Filter Topology
namespace OptCorrEqEFG.BR.ASM
open OptCorrEqEFG.BR
theorem totalDegree_pderiv_le {σ : Type} (i : σ) (p : MvPolynomial σ ℤ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  have h := Finsupp.degree_mono (tsub_le_self : s - Finsupp.single i 1 ≤ s)
  exact h
theorem L_rename {σ τ : Type} (f : σ → τ) (hf : Function.Injective f) (p : MvPolynomial σ ℤ) :
    L (MvPolynomial.rename f p) = L p := by
  classical
  unfold L
  rw [MvPolynomial.support_rename_of_injective hf, Finset.sum_image]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective hf h
theorem l1_C (c : ℤ) : ∑ a ∈ (Polynomial.C c).support, |(Polynomial.C c).coeff a| = |c| := by
  by_cases h : c = 0
  · simp [h]
  · rw [Polynomial.support_C h]; simp
theorem l12_mapC {σ : Type} (p : MvPolynomial σ ℤ) :
    ∑ γ ∈ (MvPolynomial.map Polynomial.C p).support,
      ∑ a ∈ ((MvPolynomial.map Polynomial.C p).coeff γ).support,
        |((MvPolynomial.map Polynomial.C p).coeff γ).coeff a| = L p := by
  classical
  rw [MvPolynomial.support_map_of_injective _ Polynomial.C_injective]
  unfold L
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [MvPolynomial.coeff_map, l1_C]
theorem charpoly_eval {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Polynomial ℤ))
    (z t : ℝ) :
    M.charpoly.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) t =
      (Matrix.scalar ι t - M.map (fun p => p.eval₂ (Int.castRingHom ℝ) z)).det := by
  have h := RingHom.map_det
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) t) (Matrix.charmatrix M)
  rw [Matrix.charpoly]
  rw [Polynomial.coe_eval₂RingHom] at h
  rw [h]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply, Matrix.scalar_apply]
  · simp [Matrix.charmatrix_apply, Matrix.scalar_apply, hij]
theorem det_zero {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (t : ℝ) (v : ι → ℝ)
    (hv : v ≠ 0) (hrel : ∀ α, ∑ α', A α' α * v α' = t * v α) :
    (Matrix.scalar ι t - A).det = 0 := by
  rw [← Matrix.det_transpose, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  funext α
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.scalar_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
  rw [hrel α]
  simp [Matrix.diagonal_apply, ite_mul]
end OptCorrEqEFG.BR.ASM

end PK_SolB_AsmA

section PK_SolB_AsmC
open Filter Topology
namespace OptCorrEqEFG.BR.ASM
open OptCorrEqEFG.BR
noncomputable def Pz (k : ℕ) (Q : MvPolynomial (Fin k) ℤ) : MvPolynomial (Fin (k+1)) ℤ :=
  (MvPolynomial.rename Fin.succ Q) ^ 2 +
    (MvPolynomial.X 0 - ∑ i : Fin k, MvPolynomial.X i.succ ^ 2) ^ 2
noncomputable def pj (k : ℕ) (Q : MvPolynomial (Fin k) ℤ) (j : Fin (k+1)) :
    MvPolynomial (Fin (k+1)) ℤ :=
  if j = 0 then MvPolynomial.C 10 * Pz k Q -
      ∑ i : Fin k, MvPolynomial.X i.succ * MvPolynomial.pderiv i.succ (Pz k Q)
  else MvPolynomial.pderiv j (Pz k Q)
def dd (k : ℕ) (j : Fin (k+1)) : ℕ := if j = 0 then 10 else 9
theorem deg_Pz (k : ℕ) (Q : MvPolynomial (Fin k) ℤ) (hQ : Q.totalDegree ≤ 4) :
    (Pz k Q).totalDegree ≤ 8 := by
  unfold Pz
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have := MvPolynomial.totalDegree_rename_le Fin.succ Q
    omega
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h : (MvPolynomial.X (0 : Fin (k+1)) - ∑ i : Fin k,
        (MvPolynomial.X i.succ : MvPolynomial (Fin (k+1)) ℤ) ^ 2).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]; norm_num
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]
    omega
theorem deg_pj (k : ℕ) (Q : MvPolynomial (Fin k) ℤ) (hQ : Q.totalDegree ≤ 4) (j : Fin (k+1)) :
    (pj k Q j).totalDegree < dd k j := by
  have h8 := deg_Pz k Q hQ
  unfold pj dd
  split_ifs with hj
  · refine lt_of_le_of_lt ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) (by norm_num : 9 < 10)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C]; omega
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      have := totalDegree_pderiv_le i.succ (Pz k Q)
      omega
  · have := totalDegree_pderiv_le j (Pz k Q); omega
theorem L_sub {σ : Type} (p q : MvPolynomial σ ℤ) : L (p - q) ≤ L p + L q := by
  rw [sub_eq_add_neg]; exact (L_add _ _).trans (by rw [L_neg])
theorem L_sq {σ : Type} (p : MvPolynomial σ ℤ) : L (p ^ 2) ≤ L p ^ 2 := by
  rw [pow_two, pow_two]; exact L_mul _ _
theorem L_Q (k τ : ℕ) (Q : MvPolynomial (Fin k) ℤ) (hQ : Q.totalDegree ≤ 4)
    (hc : ∀ m, |Q.coeff m| < 2 ^ τ) : L Q ≤ 5 ^ k * 2 ^ τ := by
  classical
  have hsub : Q.support ⊆ (Fintype.piFinset fun _ : Fin k => Finset.range 5).image
      (Finsupp.equivFunOnFinite.symm) := by
    intro m hm
    rw [Finset.mem_image]
    refine ⟨m, ?_, by simp⟩
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := MvPolynomial.le_totalDegree hm
    have h2 : m i ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finset.mem_range]
    omega
  have hcard : Q.support.card ≤ 5 ^ k := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp
  unfold L
  calc ∑ m ∈ Q.support, |Q.coeff m| ≤ ∑ _m ∈ Q.support, (2 : ℤ) ^ τ :=
        Finset.sum_le_sum fun m _ => (hc m).le
    _ = Q.support.card * 2 ^ τ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 ^ k * 2 ^ τ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hcard
theorem L_Pz (k τ : ℕ) (Q : MvPolynomial (Fin k) ℤ) (hQ : Q.totalDegree ≤ 4)
    (hc : ∀ m, |Q.coeff m| < 2 ^ τ) : L (Pz k Q) ≤ (5 ^ k * 2 ^ τ) ^ 2 + (1 + k) ^ 2 := by
  unfold Pz
  refine (L_add _ _).trans (add_le_add ?_ ?_)
  · refine (L_sq _).trans ?_
    rw [L_rename _ (Fin.succ_injective _)]
    exact pow_le_pow_left₀ (L_nonneg _) (L_Q k τ Q hQ hc) 2
  · refine (L_sq _).trans (pow_le_pow_left₀ (L_nonneg _) ?_ 2)
    refine (L_sub _ _).trans ?_
    rw [L_X]
    have : L (∑ i : Fin k, (MvPolynomial.X i.succ : MvPolynomial (Fin (k+1)) ℤ) ^ 2) ≤ k := by
      refine (L_sum _ _).trans ?_
      calc ∑ i : Fin k, L ((MvPolynomial.X i.succ : MvPolynomial (Fin (k+1)) ℤ) ^ 2)
          ≤ ∑ _i : Fin k, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
            refine (L_sq _).trans ?_; rw [L_X]; norm_num
        _ = k := by simp
    linarith
theorem L_pj (k τ : ℕ) (Q : MvPolynomial (Fin k) ℤ) (hQ : Q.totalDegree ≤ 4)
    (hc : ∀ m, |Q.coeff m| < 2 ^ τ) (j : Fin (k+1)) :
    L (pj k Q j) ≤ (10 + 8 * k) * ((5 ^ k * 2 ^ τ) ^ 2 + (1 + k) ^ 2) := by
  have hP := L_Pz k τ Q hQ hc
  have h8 := deg_Pz k Q hQ
  have hd : ∀ i, L (MvPolynomial.pderiv i (Pz k Q)) ≤ 8 * L (Pz k Q) := by
    intro i
    refine (L_pderiv i _).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h8) (L_nonneg _)
  have hnn := L_nonneg (Pz k Q)
  unfold pj
  split_ifs with hj
  · refine (L_sub _ _).trans ?_
    have h1 : L (MvPolynomial.C 10 * Pz k Q) ≤ 10 * L (Pz k Q) := by
      refine (L_mul _ _).trans ?_; rw [L_C]; norm_num
    have h2 : L (∑ i : Fin k, MvPolynomial.X i.succ * MvPolynomial.pderiv i.succ (Pz k Q)) ≤
        k * (8 * L (Pz k Q)) := by
      refine (L_sum _ _).trans ?_
      calc ∑ i : Fin k, L (MvPolynomial.X i.succ * MvPolynomial.pderiv i.succ (Pz k Q))
          ≤ ∑ _i : Fin k, 8 * L (Pz k Q) := Finset.sum_le_sum fun i _ => by
            refine (L_mul _ _).trans ?_; rw [L_X, one_mul]; exact hd _
        _ = k * (8 * L (Pz k Q)) := by simp
    nlinarith
  · have := hd j
    have : (0 : ℤ) ≤ k := by positivity
    nlinarith
end OptCorrEqEFG.BR.ASM

end PK_SolB_AsmC

section PK_SolB_AsmB
open Filter Topology
namespace OptCorrEqEFG.BR.ASM
open OptCorrEqEFG.BR
theorem coord_bound (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (q : Fin n → MvPolynomial (Fin n) (Polynomial ℤ))
    (hq : ∀ i, ∀ γ ∈ (q i).support, ∑ j, γ j < d i)
    (H : ℕ) (hH : 1 ≤ H)
    (hqH : ∀ i, ∑ γ ∈ (q i).support, ∑ a ∈ ((q i).coeff γ).support,
      |((q i).coeff γ).coeff a| ≤ (H : ℤ))
    (z : ℕ → ℝ) (y : ℕ → Fin n → ℝ) (yb : Fin n → ℝ) (hz0 : ∀ m, z m ≠ 0)
    (hz : Tendsto z atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 yb))
    (hsys : ∀ m i, z m * y m i ^ d i =
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (z m)) (y m) (q i))
    (j : Fin n) (E : ℕ) (hE : ∀ α : (i : Fin n) → Fin (d i), ∑ i, (α i : ℕ) + 1 ≤ E) :
    |yb j| ≤ 1 + ((Fintype.card ((i : Fin n) → Fin (d i))).factorial : ℝ) *
      ((1 : ℝ) + (H : ℝ) ^ E) ^ (Fintype.card ((i : Fin n) → Fin (d i))) := by
  classical
  let β : ((i : Fin n) → Fin (d i)) → Fin n → ℕ := fun α i => (α i : ℕ) + if i = j then 1 else 0
  have red := fun α => special_reduction n d hd q hq H hH hqH (β α)
  let c := fun α => Classical.choose (red α)
  have hc := fun α => Classical.choose_spec (red α)
  let M : Matrix ((i : Fin n) → Fin (d i)) ((i : Fin n) → Fin (d i)) (Polynomial ℤ) :=
    fun α' α => c α α'
  have hsumβ : ∀ α, ∑ i, β α i = ∑ i, (α i : ℕ) + 1 := by
    intro α
    simp only [β, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hprodβ : ∀ α (x : Fin n → ℝ), ∏ i, x i ^ β α i = x j * ∏ i, x i ^ (α i : ℕ) := by
    intro α x
    simp only [β, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hroot : ∀ m, M.charpoly.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (z m))
      (z m * y m j) = 0 := by
    intro m
    rw [charpoly_eval]
    let v : ((i : Fin n) → Fin (d i)) → ℝ :=
      fun α => z m ^ (∑ i, (α i : ℕ)) * ∏ i, y m i ^ (α i : ℕ)
    refine det_zero _ _ v ?_ ?_
    · intro hv
      have := congrFun hv (fun i => ⟨0, hd i⟩)
      simp [v] at this
    · intro α
      have h0 := (hc α).1 (z m) (y m) (hsys m)
      have h : z m ^ (∑ i, (α i : ℕ) + 1) * (y m j * ∏ i, y m i ^ (α i : ℕ)) =
          ∑ α', (c α α').eval₂ (Int.castRingHom ℝ) (z m) *
            (z m ^ (∑ i, (α' i : ℕ)) * ∏ i, y m i ^ (α' i : ℕ)) := by
        rw [← hsumβ, ← hprodβ]; exact h0
      calc _ = ∑ α', (c α α').eval₂ (Int.castRingHom ℝ) (z m) *
            (z m ^ (∑ i, (α' i : ℕ)) * ∏ i, y m i ^ (α' i : ℕ)) := rfl
        _ = _ := by rw [← h]; ring
  have ht : Tendsto (fun m => y m j) atTop (𝓝 (yb j)) :=
    ((continuous_apply j).tendsto yb).comp hy
  have hlim := limit_root_bound M.charpoly (Matrix.charpoly_monic M) z (fun m => y m j) (yb j)
    hz0 hz ht hroot
  have hl1 := charpoly_l1_le M
  have hcol : ∀ α, (1 : ℤ) + ∑ i, ∑ a ∈ (M i α).support, |(M i α).coeff a| ≤ 1 + (H : ℤ) ^ E := by
    intro α
    have h2 : ∑ α', ∑ a ∈ (c α α').support, |(c α α').coeff a| ≤ (H : ℤ) ^ (∑ i, (α i : ℕ) + 1) :=
      calc _ ≤ (H : ℤ) ^ (∑ i, β α i) := (hc α).2
        _ = _ := by rw [hsumβ]
    have : (H : ℤ) ^ (∑ i, (α i : ℕ) + 1) ≤ (H : ℤ) ^ E :=
      pow_le_pow_right₀ (by exact_mod_cast hH) (hE α)
    simp only [M]
    linarith
  have hprod : ∏ α, ((1 : ℤ) + ∑ i, ∑ a ∈ (M i α).support, |(M i α).coeff a|) ≤
      (1 + (H : ℤ) ^ E) ^ (Fintype.card ((i : Fin n) → Fin (d i))) := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun α _ => ?_) (fun α _ => hcol α)
    have : (0 : ℤ) ≤ ∑ i, ∑ a ∈ (M i α).support, |(M i α).coeff a| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hfin : ∑ i ∈ M.charpoly.support, ∑ a ∈ (M.charpoly.coeff i).support,
      |(M.charpoly.coeff i).coeff a| ≤
      ((Fintype.card ((i : Fin n) → Fin (d i))).factorial : ℤ) *
        (1 + (H : ℤ) ^ E) ^ (Fintype.card ((i : Fin n) → Fin (d i))) :=
    hl1.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hcast : (∑ i ∈ M.charpoly.support, ∑ a ∈ (M.charpoly.coeff i).support,
      ((|(M.charpoly.coeff i).coeff a| : ℤ) : ℝ)) ≤
      ((Fintype.card ((i : Fin n) → Fin (d i))).factorial : ℝ) *
        ((1 : ℝ) + (H : ℝ) ^ E) ^ (Fintype.card ((i : Fin n) → Fin (d i))) := by
    have := (Int.cast_le (R := ℝ)).2 hfin
    push_cast at this
    simpa only [Int.cast_abs] using this
  linarith
end OptCorrEqEFG.BR.ASM

end PK_SolB_AsmB

section PK_SolB_Arith
namespace OptCorrEqEFG.BR.ASM
theorem two_pow_ge (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
theorem arith (k τ H : ℕ) (hτ : 1 ≤ τ) (hH1 : 1 ≤ H) (hH : H ≤ 2 ^ (2 * τ + 12 * (k + 1))) :
    1 + (10 * 9 ^ k).factorial * (1 + H ^ (8 * k + 10)) ^ (10 * 9 ^ k) ≤
      2 ^ (τ * 2 ^ (16 * (k + 1))) := by
  set N := 10 * 9 ^ k with hNdef
  set A := 2 * τ + 12 * (k + 1) with hA
  set E := 8 * k + 10 with hE
  have hN : N ≤ 2 ^ (4 * (k + 1)) := by
    have : 9 ^ k ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc N = 10 * 9 ^ k := hNdef
      _ ≤ 16 * 16 ^ k := by omega
      _ = 2 ^ (4 * (k + 1)) := by rw [pow_mul, pow_succ]; norm_num [mul_comm]
  clear_value N A E
  have h1 : N.factorial ≤ (2 ^ (4 * (k + 1))) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left hN N)
  have hHE : H ^ E ≤ 2 ^ (A * E) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hH E
  have hHE1 : 1 ≤ H ^ E := Nat.one_le_pow _ _ hH1
  have h2 : 1 + H ^ E ≤ 2 ^ (A * E + 1) := by
    have : 2 ^ (A * E + 1) = 2 ^ (A * E) * 2 := pow_succ _ _
    omega
  have h3 : N.factorial * (1 + H ^ E) ^ N ≤ 2 ^ ((4 * (k + 1) + (A * E + 1)) * N) := by
    calc N.factorial * (1 + H ^ E) ^ N ≤ (2 ^ (4 * (k + 1))) ^ N * (2 ^ (A * E + 1)) ^ N :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 N)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  set x := (4 * (k + 1) + (A * E + 1)) * N with hx
  have h4 : 1 + 2 ^ x ≤ 2 ^ (x + 1) := by
    have := Nat.one_le_two_pow (n := x)
    have : 2 ^ (x + 1) = 2 ^ x * 2 := pow_succ _ _
    omega
  have hK2 : (k + 1) ^ 2 ≤ 2 ^ (2 * (k + 1)) := by
    rw [pow_mul, show (2:ℕ) ^ 2 = 4 by norm_num]
    have := two_pow_ge (k + 1)
    calc (k + 1) ^ 2 ≤ (2 ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 ^ (k + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hAE : 4 * (k + 1) + (A * E + 1) ≤ τ * (200 * (k + 1) ^ 2) := by
    have hA' : A ≤ τ * (14 * (k + 1)) := by
      rw [hA]; nlinarith
    have hE' : E ≤ 10 * (k + 1) := by rw [hE]; omega
    have : A * E ≤ τ * (14 * (k + 1)) * (10 * (k + 1)) := Nat.mul_le_mul hA' hE'
    nlinarith
  have h256 : 201 ≤ 2 ^ (8 * (k + 1)) := by
    calc 201 ≤ 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (8 * (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : x + 1 ≤ τ * 2 ^ (16 * (k + 1)) := by
    have hb : 200 * (k + 1) ^ 2 * N + 1 ≤ 2 ^ (16 * (k + 1)) := by
      have : 200 * (k + 1) ^ 2 * N + 1 ≤ 201 * (k + 1) ^ 2 * N := by
        have : 1 ≤ (k + 1) ^ 2 * N := Nat.one_le_iff_ne_zero.2 (by rw [hNdef]; positivity)
        nlinarith
      calc 200 * (k + 1) ^ 2 * N + 1 ≤ 201 * (k + 1) ^ 2 * N := this
        _ ≤ 2 ^ (8 * (k + 1)) * 2 ^ (2 * (k + 1)) * 2 ^ (4 * (k + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h256 hK2) hN
        _ = 2 ^ (14 * (k + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (16 * (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc x + 1 ≤ τ * (200 * (k + 1) ^ 2) * N + 1 := by
          rw [hx]; exact Nat.add_le_add_right (Nat.mul_le_mul_right N hAE) 1
      _ ≤ τ * (200 * (k + 1) ^ 2 * N + 1) := by nlinarith
      _ ≤ τ * 2 ^ (16 * (k + 1)) := Nat.mul_le_mul_left τ hb
  calc 1 + N.factorial * (1 + H ^ E) ^ N ≤ 1 + 2 ^ x := by omega
    _ ≤ 2 ^ (x + 1) := h4
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h5
end OptCorrEqEFG.BR.ASM

end PK_SolB_Arith

section PK_SolB_AsmD
open Filter Topology
namespace OptCorrEqEFG.BR.ASM
open OptCorrEqEFG.BR
theorem H_bound (k τ : ℕ) :
    (10 + 8 * k) * ((5 ^ k * 2 ^ τ) ^ 2 + (1 + k) ^ 2) ≤ 2 ^ (2 * τ + 12 * (k + 1)) := by
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h1 : 10 + 8 * k ≤ 2 ^ (k + 4) := by
    rw [pow_add]; norm_num; omega
  have h5 : 5 ^ k ≤ 2 ^ (3 * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
  have hA : (5 ^ k * 2 ^ τ) ^ 2 ≤ 2 ^ (6 * k + 2 * τ) := by
    calc (5 ^ k * 2 ^ τ) ^ 2 ≤ (2 ^ (3 * k) * 2 ^ τ) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h5) 2
      _ = 2 ^ (6 * k + 2 * τ) := by rw [← pow_add, ← pow_mul]; congr 1; ring
  have hB : (1 + k) ^ 2 ≤ 2 ^ (6 * k + 2 * τ) := by
    calc (1 + k) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (10 + 8 * k) * ((5 ^ k * 2 ^ τ) ^ 2 + (1 + k) ^ 2)
      ≤ 2 ^ (k + 4) * (2 ^ (6 * k + 2 * τ) * 2) := Nat.mul_le_mul h1 (by omega)
    _ = 2 ^ (7 * k + 2 * τ + 5) := by rw [← pow_succ, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem main : ∃ c : ℕ, ∀ (k τ : ℕ) (Q : MvPolynomial (Fin k) ℤ),
    1 ≤ τ → Q.totalDegree ≤ 4 → (∀ m, |Q.coeff m| < 2 ^ τ) →
    (∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0) →
    ∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0 ∧
      ∀ i, |x i| ≤ (2 : ℝ) ^ (τ * 2 ^ (c * (k + 1))) := by
  refine ⟨16, fun k τ Q hτ hdeg hc hzero => ?_⟩
  classical
  set Qr := MvPolynomial.map (Int.castRingHom ℝ) Q with hQr
  have haeval : ∀ x, MvPolynomial.aeval x Q = MvPolynomial.eval x Qr := fun x => by
    rw [hQr, MvPolynomial.eval_map, MvPolynomial.aeval_def]
    congr 1
  have hQz : ∃ x, MvPolynomial.eval x Qr = 0 := by
    obtain ⟨x, hx⟩ := hzero; exact ⟨x, by rw [← haeval]; exact hx⟩
  set Pr := MvPolynomial.map (Int.castRingHom ℝ) (Pz k Q) with hPr
  have hP : Pr = (MvPolynomial.rename Fin.succ Qr) ^ 2 +
      (MvPolynomial.X 0 - ∑ i : Fin k, MvPolynomial.X i.succ ^ 2) ^ 2 := by
    simp [hPr, Pz, hQr, MvPolynomial.map_rename]
  obtain ⟨z, y, yb, hzpos, hz, hy, hyb, hcrit⟩ :=
    critical_sequence k Qr hQz 10 (by decide) (by norm_num) Pr hP
  let q : Fin (k+1) → MvPolynomial (Fin (k+1)) (Polynomial ℤ) :=
    fun j => MvPolynomial.map Polynomial.C (pj k Q j)
  have hevq : ∀ (w : ℝ) (x : Fin (k+1) → ℝ) j,
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) w) x (q j) =
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (pj k Q j)) := by
    intro w x j
    simp only [q]
    rw [MvPolynomial.eval₂_map, MvPolynomial.eval_map]
    congr 1
    exact RingHom.ext_int _ _
  have hsys : ∀ m j, z m * y m j ^ dd k j =
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (z m)) (y m) (q j) := by
    intro m j
    rw [hevq]
    induction j using Fin.cases with
    | zero =>
      have h := (hcrit m).2
      simp only [dd, if_true]
      rw [h]
      congr 1
      simp [pj, hPr, MvPolynomial.pderiv_map]
      left; rfl
    | succ i =>
      have h := (hcrit m).1 i
      have hne : (i.succ : Fin (k+1)) ≠ 0 := Fin.succ_ne_zero i
      simp only [dd, hne, if_false]
      rw [show (10 - 1 : ℕ) = 9 by norm_num] at h
      rw [h]
      congr 1
      simp [pj, hne, hPr, MvPolynomial.pderiv_map]
  have hq : ∀ j, ∀ γ ∈ (q j).support, ∑ i, γ i < dd k j := by
    intro j γ hγ
    have hγ' := MvPolynomial.support_map_subset _ _ hγ
    have h1 := MvPolynomial.le_totalDegree hγ'
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    exact lt_of_le_of_lt h1 (deg_pj k Q hdeg j)
  set H : ℕ := (10 + 8 * k) * ((5 ^ k * 2 ^ τ) ^ 2 + (1 + k) ^ 2) with hHdef
  have hH : 1 ≤ H := by
    rw [hHdef]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hqH : ∀ j, ∑ γ ∈ (q j).support, ∑ a ∈ ((q j).coeff γ).support,
      |((q j).coeff γ).coeff a| ≤ (H : ℤ) := by
    intro j
    simp only [q]
    rw [l12_mapC, hHdef]
    have := L_pj k τ Q hdeg hc j
    push_cast
    exact this
  have hd : ∀ j, 1 ≤ dd k j := by intro j; unfold dd; split_ifs <;> norm_num
  have hE : ∀ α : (j : Fin (k+1)) → Fin (dd k j), ∑ i, (α i : ℕ) + 1 ≤ 8 * k + 10 := by
    intro α
    rw [Fin.sum_univ_succ]
    have h0 : (α 0 : ℕ) < 10 := by have := (α 0).2; simpa [dd] using this
    have hs : ∀ i : Fin k, (α i.succ : ℕ) ≤ 8 := by
      intro i
      have := (α i.succ).2
      simp only [dd, Fin.succ_ne_zero, if_false] at this
      omega
    have : ∑ i : Fin k, (α i.succ : ℕ) ≤ ∑ _i : Fin k, 8 := Finset.sum_le_sum fun i _ => hs i
    simp at this
    omega
  have hcard : Fintype.card ((j : Fin (k+1)) → Fin (dd k j)) = 10 * 9 ^ k := by
    rw [Fintype.card_pi, Fin.prod_univ_succ]
    simp [dd, Fin.succ_ne_zero]
  have hzne : ∀ m, z m ≠ 0 := fun m => (hzpos m).ne'
  have harith := arith k τ H hτ hH (by rw [hHdef]; exact H_bound k τ)
  refine ⟨fun i => yb i.succ, by rw [haeval]; exact hyb, fun i => ?_⟩
  have hb := coord_bound (k+1) (dd k) hd q hq H hH hqH z y yb hzne hz hy hsys i.succ
    (8 * k + 10) hE
  rw [hcard] at hb
  refine hb.trans ?_
  have hcast : ((1 + (10 * 9 ^ k).factorial * (1 + H ^ (8 * k + 10)) ^ (10 * 9 ^ k) : ℕ) : ℝ) ≤
      ((2 ^ (τ * 2 ^ (16 * (k + 1))) : ℕ) : ℝ) := by exact_mod_cast harith
  push_cast at hcast
  exact hcast
end OptCorrEqEFG.BR.ASM

end PK_SolB_AsmD

theorem solution : ∃ c : ℕ, ∀ (k τ : ℕ) (Q : MvPolynomial (Fin k) ℤ),
    1 ≤ τ → Q.totalDegree ≤ 4 → (∀ m, |Q.coeff m| < 2 ^ τ) →
    (∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0) →
    ∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0 ∧ ∀ i, |x i| ≤ (2 : ℝ) ^ (τ * 2 ^ (c * (k + 1))) :=
  OptCorrEqEFG.BR.ASM.main
