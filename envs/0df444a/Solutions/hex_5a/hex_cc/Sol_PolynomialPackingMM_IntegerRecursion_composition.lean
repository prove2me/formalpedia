-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.composition
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:34:46.827293+00:00
-- url     : https://prove2.me/submissions/5158e4c6-8589-4b0a-8e75-4655f40026a7

import Definitions.hex_0d.hex_7e.Def_PolynomialPackingMM_IntegerRecursion_PackingOperations

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_5acc7931

/-! ### Lower bounds on the support of a Laurent polynomial -/

/-- The support of `x` lies in `[m, ∞)`. -/
def LowerBd (x : Laurent) (m : ℤ) : Prop := ∀ k : ℤ, k < m → x.coeff k = 0

lemma lowerBd_mono {x : Laurent} {m m' : ℤ} (h : LowerBd x m) (hm : m' ≤ m) : LowerBd x m' :=
  fun k hk => h k (lt_of_lt_of_le hk hm)

lemma lowerBd_add {x y : Laurent} {m : ℤ} (hx : LowerBd x m) (hy : LowerBd y m) :
    LowerBd (x + y) m := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx k hk, hy k hk, add_zero]

lemma lowerBd_sum {ι : Type*} (s : Finset ι) (f : ι → Laurent) {m : ℤ}
    (h : ∀ i ∈ s, LowerBd (f i) m) : LowerBd (∑ i ∈ s, f i) m := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i hi => h i hi k hk)

lemma lowerBd_mul {x y : Laurent} {m n : ℤ} (hx : LowerBd x m) (hy : LowerBd y n) :
    LowerBd (x * y) (m + n) := by
  intro k hk
  by_contra hne
  have hk' : k ∈ (x * y).coeff.support := Finsupp.mem_support_iff.mpr hne
  have h := AddMonoidAlgebra.support_coeff_mul_subset x y hk'
  rw [Finset.mem_add] at h
  obtain ⟨i, hi, j, hj, hij⟩ := h
  have hi' : m ≤ i := by
    by_contra h; push Not at h
    exact (Finsupp.mem_support_iff.mp hi) (hx i h)
  have hj' : n ≤ j := by
    by_contra h; push Not at h
    exact (Finsupp.mem_support_iff.mp hj) (hy j h)
  omega

lemma exists_lowerBd (x : Laurent) : ∃ m, LowerBd x m := by
  obtain ⟨m, hm⟩ := Finset.bddBelow x.coeff.support
  refine ⟨m, fun k hk => ?_⟩
  by_contra hne
  have := hm (Finsupp.mem_support_iff.mpr hne)
  omega

lemma exists_unif_lowerBd {ι : Type*} [Finite ι] (f : ι → Laurent) :
    ∃ m, ∀ i, LowerBd (f i) m := by
  choose g hg using fun i => exists_lowerBd (f i)
  obtain ⟨M, hM⟩ := Finite.exists_le (fun i => -g i)
  refine ⟨-M, fun i => lowerBd_mono (hg i) ?_⟩
  have := hM i
  omega

lemma posErr_iff (x : Laurent) : PositiveError x ↔ LowerBd x 1 :=
  ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩

/-! ### Rational Laurent polynomials form a subring -/

lemma isRat_iff (x : Laurent) :
    IsRationalLaurent x ↔ x ∈ (AddMonoidAlgebra.singleZeroRingHom (R := ℚ) (M := ℤ)).range := by
  constructor
  · intro h
    refine ⟨x.coeff 0, AddMonoidAlgebra.ext ?_⟩
    ext k
    show (AddMonoidAlgebra.single 0 (x.coeff 0)).coeff k = x.coeff k
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [h k hk, Finsupp.single_apply, if_neg (Ne.symm hk)]
  · rintro ⟨q, rfl⟩ k hk
    show (AddMonoidAlgebra.single 0 q).coeff k = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hk)]

/-! ### Rescaling `ε ↦ ε ^ N` -/

/-- The ring endomorphism `ε ↦ ε ^ N` of Laurent polynomials. -/
noncomputable def resc (N : ℕ) : Laurent →+* Laurent :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (AddMonoidHom.mulLeft (N : ℤ))

lemma resc_rat (N : ℕ) (q : ℚ) : resc N (rationalLaurent q) = rationalLaurent q := by
  unfold resc rationalLaurent
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  exact congrArg (fun m => AddMonoidAlgebra.single m q) (map_zero _)

lemma resc_lowerBd (N : ℕ) (hN : 1 ≤ N) {x : Laurent} (hx : LowerBd x 1) :
    LowerBd (resc N x) N := by
  intro k hk
  by_contra hne
  have hk' : k ∈ (resc N x).coeff.support := Finsupp.mem_support_iff.mpr hne
  have h2 : (resc N x).coeff = Finsupp.mapDomain (fun j => (N : ℤ) * j) x.coeff := rfl
  rw [h2] at hk'
  have h3 := Finsupp.mapDomain_support hk'
  rw [Finset.mem_image] at h3
  obtain ⟨j, hj, hjk⟩ := h3
  have hj1 : 1 ≤ j := by
    by_contra h; push Not at h
    exact (Finsupp.mem_support_iff.mp hj) (hx j h)
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have : (N : ℤ) ≤ (N : ℤ) * j := by nlinarith
  omega

/-! ### Composition of packings -/

lemma block_swap {α β γ δ ε ζ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [Fintype ζ] [AddCommMonoid M] (F : α → β → γ → δ → ε → ζ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f =
      ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, F a b c d e f := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f
      = ∑ p : α × β × γ, ∑ q : δ × ε × ζ, F p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : δ × ε × ζ, ∑ p : α × β × γ, F p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 :=
        Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

lemma rev3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (F : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- Rescale every entry of a packing by `ε ↦ ε ^ N`. -/
noncomputable def rescale {S R : Tasks} (N : ℕ) (D : PackingData S R) : PackingData S R :=
  ⟨fun z x => resc N (D.left z x), fun w y => resc N (D.right w y),
    fun c e => resc N (D.decode c e)⟩

lemma rescale_coeff {S R : Tasks} (N : ℕ) (D : PackingData S R) (c : OutputIndex S)
    (x : LeftIndex S) (y : RightIndex S) :
    (rescale N D).coefficient c x y = resc N (D.coefficient c x y) := by
  simp only [PackingData.coefficient, rescale, map_sum, map_mul, resc_rat]

/-- Composition of encoder/decoder data. -/
noncomputable def comp {T S R : Tasks} (D1 : PackingData T S) (D2 : PackingData S R) :
    PackingData T R where
  left z a := ∑ x, D2.left z x * D1.left x a
  right w b := ∑ y, D2.right w y * D1.right y b
  decode o e := ∑ c, D1.decode o c * D2.decode c e

lemma comp_coeff {T S R : Tasks} (D1 : PackingData T S) (D2 : PackingData S R)
    (o : OutputIndex T) (a : LeftIndex T) (b : RightIndex T) :
    (comp D1 D2).coefficient o a b =
      ∑ c, ∑ x, ∑ y, D1.decode o c * D2.coefficient c x y * D1.left x a * D1.right y b := by
  simp only [PackingData.coefficient, comp, Finset.sum_mul, Finset.mul_sum]
  refine (block_swap _).trans ?_
  refine (rev3 _).trans ?_
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun x _ =>
    Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun e _ =>
      Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun w _ => by ring))))))

lemma comp_valid_exact {T S R : Tasks} (D1 : PackingData T S) (D2 : PackingData S R)
    (h1 : D1.Valid .exact) (h2 : D2.Valid .exact) : (comp D1 D2).Valid .exact := by
  obtain ⟨h1l, h1r, h1d, h1c⟩ := h1
  obtain ⟨h2l, h2r, h2d, h2c⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z a
    rw [isRat_iff]
    exact Subring.sum_mem _ (fun x _ => Subring.mul_mem _ ((isRat_iff _).mp (h2l z x))
      ((isRat_iff _).mp (h1l x a)))
  · intro w b
    rw [isRat_iff]
    exact Subring.sum_mem _ (fun y _ => Subring.mul_mem _ ((isRat_iff _).mp (h2r w y))
      ((isRat_iff _).mp (h1r y b)))
  · intro o e
    rw [isRat_iff]
    exact Subring.sum_mem _ (fun c _ => Subring.mul_mem _ ((isRat_iff _).mp (h1d o c))
      ((isRat_iff _).mp (h2d c e)))
  · intro o a b
    rw [comp_coeff]
    simp only [h2c]
    exact h1c o a b

lemma comp_valid_approx {T S R : Tasks} (D1 : PackingData T S) (D2 : PackingData S R)
    (h1 : D1.Valid .approximate) (h2 : D2.Valid .approximate) :
    ∃ D : PackingData T R, D.Valid .approximate := by
  obtain ⟨m1, hm1⟩ := exists_unif_lowerBd
    (fun p : OutputIndex T × OutputIndex S => D1.decode p.1 p.2)
  obtain ⟨m2, hm2⟩ := exists_unif_lowerBd
    (fun p : LeftIndex S × LeftIndex T => D1.left p.1 p.2)
  obtain ⟨m3, hm3⟩ := exists_unif_lowerBd
    (fun p : RightIndex S × RightIndex T => D1.right p.1 p.2)
  set N : ℕ := (1 - m1 - m2 - m3).toNat + 1 with hNdef
  have hN : 1 ≤ N := by omega
  have hN' : 1 ≤ m1 + (N : ℤ) + m2 + m3 := by
    have := Int.self_le_toNat (1 - m1 - m2 - m3)
    omega
  refine ⟨comp D1 (rescale N D2), fun o a b => ?_⟩
  rw [posErr_iff]
  have hD1c : D1.coefficient o a b = ∑ c, ∑ x, ∑ y,
      D1.decode o c * rationalLaurent (targetCoefficient S c x y) * D1.left x a *
        D1.right y b := rfl
  have key : (comp D1 (rescale N D2)).coefficient o a b - rationalLaurent (targetCoefficient T o a b)
      = (D1.coefficient o a b - rationalLaurent (targetCoefficient T o a b)) +
        ∑ c, ∑ x, ∑ y, D1.decode o c *
          ((rescale N D2).coefficient c x y - rationalLaurent (targetCoefficient S c x y)) *
            D1.left x a * D1.right y b := by
    rw [comp_coeff, hD1c]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [key]
  apply lowerBd_add ((posErr_iff _).mp (h1 o a b))
  apply lowerBd_sum; intro c _
  apply lowerBd_sum; intro x _
  apply lowerBd_sum; intro y _
  have e1 := hm1 (o, c)
  have e2 := hm2 (x, a)
  have e3 := hm3 (y, b)
  have e4 : LowerBd ((rescale N D2).coefficient c x y -
      rationalLaurent (targetCoefficient S c x y)) N := by
    rw [rescale_coeff, ← resc_rat N (targetCoefficient S c x y), ← map_sub]
    exact resc_lowerBd N hN ((posErr_iff _).mp (h2 c x y))
  have := lowerBd_mul (lowerBd_mul (lowerBd_mul e1 e4) e2) e3
  exact lowerBd_mono this (by omega)

end P2M_5acc7931

open P2M_5acc7931
open PolynomialPackingMM.IntegerRecursion

theorem solution :
  (∀ (mode : Mode) (T S R : Tasks),
    HasPacking mode T S → HasPacking mode S R → HasPacking mode T R) ∧
  (∀ T S R : Tasks, 0 < totalEffort T → 0 < totalEffort S → 0 < totalEffort R →
    compression T R = compression T S * compression S R) := by
  refine ⟨?_, ?_⟩
  · rintro mode T S R ⟨D1, h1⟩ ⟨D2, h2⟩
    cases mode with
    | exact => exact ⟨comp D1 D2, comp_valid_exact D1 D2 h1 h2⟩
    | approximate => exact comp_valid_approx D1 D2 h1 h2
  · intro T S R _ hS _
    have hS' : (totalEffort S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
    unfold compression
    rw [div_mul_div_cancel₀ hS']
