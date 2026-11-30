-- Prove2me | solution 1 for ParriloTheta.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T06:32:14.481434+00:00
-- url     : https://prove2.me/submissions/01d5efc6-b05f-4bf0-972f-8e92892d9437

import Mathlib

open MvPolynomial

private lemma isSumSq_map {R S F : Type*} [Mul R] [Add R] [Zero R] [Mul S] [Add S] [Zero S]
    [FunLike F R S] [ZeroHomClass F R S] [AddHomClass F R S] [MulHomClass F R S]
    (f : F) {s : R} (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs with
  | zero => simp
  | sq_add a _ ih =>
    rw [map_add, map_mul]
    exact IsSumSq.sq_add (f a) ih

private lemma isSumSq_exists_fin {R : Type*} [CommSemiring R] {s : R} (hs : IsSumSq s) :
    ∃ (k : ℕ) (g : Fin k → R), s = ∑ j, g j ^ 2 := by
  induction hs with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add a hs ih =>
    rcases ih with ⟨k, g, rfl⟩
    refine ⟨k + 1, Fin.cons a g, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [sq]

private lemma phi_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι →₀ ℕ) (c : ℝ) :
    aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) (monomial e c) = monomial (2 • e) c := by
  rw [monomial_eq, map_mul, aeval_C, map_finsuppProd]
  rw [monomial_eq]
  congr 1
  have hsupp : (2 • e).support = e.support := by
    ext i
    simp only [Finsupp.mem_support_iff, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ne_eq]
    omega
  rw [Finsupp.prod, Finsupp.prod, hsupp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, aeval_X, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, pow_mul]

private lemma coeff_two_nsmul_phi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (e : ι →₀ ℕ) :
    coeff (2 • e) (aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) p) = coeff e p := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp_rw [phi_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hne
    have hne2 : 2 • b ≠ 2 • e := by
      intro heq
      apply hne
      ext i
      have hi := congr_fun (congr_arg DFunLike.coe heq) i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      omega
    simp [hne2]
  · intro hnot
    simp [notMem_support_iff.mp hnot]

private lemma phi_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) :
      MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ) := by
  intro p₁ p₂ h
  ext e
  have h1 := congr_arg (coeff (2 • e)) h
  rwa [coeff_two_nsmul_phi, coeff_two_nsmul_phi] at h1

private lemma phi_isHomogeneous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) :
    (aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) p).IsHomogeneous (2 * d) := by
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [phi_monomial]
  refine isHomogeneous_monomial (coeff e p) ?_
  have hd : e.degree = d := by
    rw [Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support he).symm
  have h2 : (2 • e).degree = 2 * e.degree := by
    rw [map_nsmul, smul_eq_mul]
  rw [h2, hd]

private lemma sum_sq_eq_zero_iff {ι : Type*} {k : ℕ} (f : Fin k → MvPolynomial ι ℝ) :
    ∑ j, f j ^ 2 = 0 → ∀ j, f j = 0 := by
  intro hsum j
  apply MvPolynomial.funext
  intro x
  have hx : ∑ i, eval x (f i) ^ 2 = 0 := by
    have := congr_arg (eval x) hsum
    simpa only [map_zero, map_sum, map_pow] using this
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (eval x (f i))).mp hx
  simpa [eval_zero] using sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))

private lemma homogeneousComponent_sq_of_bound {ι : Type*} [DecidableEq ι]
    (g : MvPolynomial ι ℝ) (M : ℕ)
    (hbd : ∀ e ∈ g.support, e.degree ≤ M ∨ M ≤ e.degree)
    (hside : (∀ e ∈ g.support, e.degree ≤ M) ∨ (∀ e ∈ g.support, M ≤ e.degree)) :
    homogeneousComponent (2 * M) (g ^ 2) = (homogeneousComponent M g) ^ 2 := by
  have _ := hbd
  ext e
  rw [coeff_homogeneousComponent]
  by_cases he : e.degree = 2 * M
  · rw [if_pos he, sq, sq, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_sum : ab.1 + ab.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hdeg : ab.1.degree + ab.2.degree = 2 * M := by
      rw [← map_add, hab_sum, he]
    by_cases ha : ab.1 ∈ g.support <;> by_cases hb : ab.2 ∈ g.support
    · rcases hside with hle | hge
      · have h1 := hle ab.1 ha
        have h2 := hle ab.2 hb
        have hm1 : ab.1.degree = M := by omega
        have hm2 : ab.2.degree = M := by omega
        rw [coeff_homogeneousComponent, if_pos hm1, coeff_homogeneousComponent, if_pos hm2]
      · have h1 := hge ab.1 ha
        have h2 := hge ab.2 hb
        have hm1 : ab.1.degree = M := by omega
        have hm2 : ab.2.degree = M := by omega
        rw [coeff_homogeneousComponent, if_pos hm1, coeff_homogeneousComponent, if_pos hm2]
    · simp [notMem_support_iff.mp hb, coeff_homogeneousComponent]
    · simp [notMem_support_iff.mp ha, coeff_homogeneousComponent]
    · simp [notMem_support_iff.mp ha, coeff_homogeneousComponent]
  · rw [if_neg he]
    have hhom : ((homogeneousComponent M g) ^ 2).IsHomogeneous (2 * M) := by
      simpa [sq, two_mul] using
        (homogeneousComponent_isHomogeneous (n := M) (φ := g)).mul
          (homogeneousComponent_isHomogeneous (n := M) (φ := g))
    exact (hhom.coeff_eq_zero he).symm

private lemma sum_sq_isHomogeneous {ι : Type*} [DecidableEq ι] {k d : ℕ}
    (g : Fin k → MvPolynomial ι ℝ)
    (hsum : (∑ j, g j ^ 2).IsHomogeneous (2 * d)) :
    ∀ j, (g j).IsHomogeneous d := by
  let S : Finset ℕ := Finset.univ.biUnion fun j : Fin k => (g j).support.image Finsupp.degree
  have hle_d : ∀ r ∈ S, r ≤ d := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨r₀, hr₀, hd_lt⟩
    let M := S.max' ⟨r₀, hr₀⟩
    have hM_mem : M ∈ S := S.max'_mem ⟨r₀, hr₀⟩
    have hM_gt : d < M := hd_lt.trans_le (S.le_max' r₀ hr₀)
    have hM_bd : ∀ j, ∀ e ∈ (g j).support, e.degree ≤ M := fun j e he =>
      S.le_max' e.degree (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ he⟩)
    have hcomp0 : ∑ j, (homogeneousComponent M (g j)) ^ 2 = 0 := by
      have h0 : homogeneousComponent (2 * M) (∑ j, g j ^ 2) = 0 := by
        apply homogeneousComponent_eq_zero'
        intro e he
        have he_deg : e.degree = 2 * d := by
          rw [Finsupp.degree_apply]
          exact (hsum.degree_eq_sum_deg_support he).symm
        omega
      rw [map_sum] at h0
      have heq : ∑ j, homogeneousComponent (2 * M) (g j ^ 2) =
          ∑ j, (homogeneousComponent M (g j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact homogeneousComponent_sq_of_bound (g j) M (fun e he => Or.inl (hM_bd j e he))
          (Or.inl (hM_bd j))
      rwa [← heq]
    have hall0 := sum_sq_eq_zero_iff (fun j => homogeneousComponent M (g j)) hcomp0
    rcases Finset.mem_biUnion.mp hM_mem with ⟨j₀, _, hj₀⟩
    rcases Finset.mem_image.mp hj₀ with ⟨e₀, he₀, hdeg₀⟩
    have hc := congr_arg (coeff e₀) (hall0 j₀)
    rw [coeff_homogeneousComponent, if_pos hdeg₀, coeff_zero] at hc
    exact (mem_support_iff.mp he₀) hc
  have hge_d : ∀ r ∈ S, d ≤ r := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨r₀, hr₀, hlt_d⟩
    let m := S.min' ⟨r₀, hr₀⟩
    have hm_mem : m ∈ S := S.min'_mem ⟨r₀, hr₀⟩
    have hm_lt : m < d := (S.min'_le r₀ hr₀).trans_lt hlt_d
    have hm_bd : ∀ j, ∀ e ∈ (g j).support, m ≤ e.degree := fun j e he =>
      S.min'_le e.degree (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ he⟩)
    have hcomp0 : ∑ j, (homogeneousComponent m (g j)) ^ 2 = 0 := by
      have h0 : homogeneousComponent (2 * m) (∑ j, g j ^ 2) = 0 := by
        apply homogeneousComponent_eq_zero'
        intro e he
        have he_deg : e.degree = 2 * d := by
          rw [Finsupp.degree_apply]
          exact (hsum.degree_eq_sum_deg_support he).symm
        omega
      rw [map_sum] at h0
      have heq : ∑ j, homogeneousComponent (2 * m) (g j ^ 2) =
          ∑ j, (homogeneousComponent m (g j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact homogeneousComponent_sq_of_bound (g j) m (fun e he => Or.inr (hm_bd j e he))
          (Or.inr (hm_bd j))
      rwa [← heq]
    have hall0 := sum_sq_eq_zero_iff (fun j => homogeneousComponent m (g j)) hcomp0
    rcases Finset.mem_biUnion.mp hm_mem with ⟨j₀, _, hj₀⟩
    rcases Finset.mem_image.mp hj₀ with ⟨e₀, he₀, hdeg₀⟩
    have hc := congr_arg (coeff e₀) (hall0 j₀)
    rw [coeff_homogeneousComponent, if_pos hdeg₀, coeff_zero] at hc
    exact (mem_support_iff.mp he₀) hc
  intro j e he
  have he_supp : e ∈ (g j).support := mem_support_iff.mpr he
  have hmem : e.degree ∈ S :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ he_supp⟩
  have hdeg_eq : e.degree = d := le_antisymm (hle_d _ hmem) (hge_d _ hmem)
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  exact hdeg_eq

private def oddSupp {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι →₀ ℕ) : Finset ι :=
  Finset.univ.filter fun i => e i % 2 = 1

private noncomputable def parityPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (g : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ e ∈ g.support.filter (fun e => oddSupp e = I), monomial e (coeff e g)

private lemma sum_parityPart {ι : Type*} [Fintype ι] [DecidableEq ι] (g : MvPolynomial ι ℝ) :
    ∑ I : Finset ι, parityPart I g = g := by
  conv_rhs => rw [g.as_sum]
  exact Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_univ (oddSupp e)) _

private noncomputable def signFlip {ι : Type*} [DecidableEq ι] (J : Finset ι) :
    MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  aeval fun i => if i ∈ J then -(X i : MvPolynomial ι ℝ) else X i

private lemma signFlip_phi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (q : MvPolynomial ι ℝ) :
    signFlip J (aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) q) =
      aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) q := by
  rw [q.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [phi_monomial, monomial_eq, map_mul, map_finsuppProd]
  have hC : signFlip J (C (coeff e q)) = C (coeff e q) := by
    unfold signFlip; rw [aeval_C, algebraMap_eq]
  have hX : ∀ i : ι, signFlip J (X i) = if i ∈ J then -(X i : MvPolynomial ι ℝ) else X i :=
    fun i => by unfold signFlip; rw [aeval_X]
  rw [hC]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  rw [map_pow, hX i, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, pow_mul]
  split_ifs
  · rw [neg_sq, ← pow_mul]
  · rw [← pow_mul]

private lemma neg_one_pow_sum_eq_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι →₀ ℕ) (J : Finset ι) :
    (-1 : ℝ) ^ (∑ i ∈ e.support, if i ∈ J then e i else 0) = (-1 : ℝ) ^ (oddSupp e ∩ J).card := by
  have hmod : (∑ i ∈ e.support, if i ∈ J then e i else 0) % 2 = (oddSupp e ∩ J).card % 2 := by
    have h1 : ∑ i ∈ e.support, (if i ∈ J then e i else 0) =
        ∑ i ∈ e.support, (if i ∈ J then 2 * (e i / 2) + e i % 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> omega
    rw [h1]
    have h2 : (∑ i ∈ e.support, if i ∈ J then 2 * (e i / 2) + e i % 2 else 0) % 2 =
        (∑ i ∈ e.support, if i ∈ J then e i % 2 else 0) % 2 := by
      have hev : ∀ (A : Finset ι) (f₁ f₂ : ι → ℕ),
          (∀ i ∈ A, f₁ i % 2 = f₂ i % 2) → (∑ i ∈ A, f₁ i) % 2 = (∑ i ∈ A, f₂ i) % 2 := by
        intro A f₁ f₂ hf
        induction A using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hhead := hf a (Finset.mem_insert_self a s)
          have htail := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
          omega
      refine hev _ _ _ fun i _ => ?_
      split_ifs <;> omega
    rw [h2]
    have hsub : oddSupp e ∩ J ⊆ e.support := by
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hi_odd, _⟩
      have hi1 : e i % 2 = 1 := (Finset.mem_filter.mp hi_odd).2
      exact Finsupp.mem_support_iff.mpr (by omega)
    have h3 : ∑ i ∈ e.support, (if i ∈ J then e i % 2 else 0) =
        ∑ i ∈ e.support, if i ∈ oddSupp e ∩ J then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiJ : i ∈ J <;> by_cases hmod1 : e i % 2 = 1
      · have : i ∈ oddSupp e ∩ J := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod1⟩, hiJ⟩
        simp [hiJ, hmod1, this]
      · have : i ∉ oddSupp e ∩ J := by simp [oddSupp, hiJ, hmod1]
        have h0 : e i % 2 = 0 := by omega
        simp [hiJ, h0, this]
      · have : i ∉ oddSupp e ∩ J := by simp [oddSupp, hiJ]
        simp [hiJ, this]
      · have : i ∉ oddSupp e ∩ J := by simp [oddSupp, hiJ]
        simp [hiJ, this]
    rw [h3, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, Nat.cast_id]
  rw [neg_one_pow_eq_pow_mod_two, hmod, ← neg_one_pow_eq_pow_mod_two]

private lemma signFlip_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (e : ι →₀ ℕ) (c : ℝ) :
    signFlip J (monomial e c) = ((-1 : ℝ) ^ (oddSupp e ∩ J).card) • monomial e c := by
  classical
  rw [monomial_eq, map_mul, map_finsuppProd]
  have hC : signFlip J (C c) = C c := by unfold signFlip; rw [aeval_C, algebraMap_eq]
  have hX : ∀ i : ι, signFlip J (X i) = if i ∈ J then -(X i : MvPolynomial ι ℝ) else X i :=
    fun i => by unfold signFlip; rw [aeval_X]
  rw [hC]
  have hprod : e.prod (fun i k => signFlip J ((X i : MvPolynomial ι ℝ) ^ k)) =
      C ((-1 : ℝ) ^ (∑ i ∈ e.support, if i ∈ J then e i else 0)) *
        e.prod (fun i k => (X i : MvPolynomial ι ℝ) ^ k) := by
    simp_rw [Finsupp.prod]
    have hterm : ∀ i ∈ e.support,
        signFlip J ((X i : MvPolynomial ι ℝ) ^ e i) =
          C ((-1 : ℝ) ^ (if i ∈ J then e i else 0)) * (X i : MvPolynomial ι ℝ) ^ e i := by
      intro i _
      rw [map_pow, hX i]
      split_ifs with hi
      · rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
      · simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have hprod' : (e.prod fun a b => signFlip J (X a ^ b)) =
      e.prod (fun i k => signFlip J ((X i : MvPolynomial ι ℝ) ^ k)) := rfl
  rw [hprod', hprod, neg_one_pow_sum_eq_inter, Algebra.smul_def, algebraMap_eq]
  ring

private lemma signFlip_parityPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J I : Finset ι) (g : MvPolynomial ι ℝ) :
    signFlip J (parityPart I g) = ((-1 : ℝ) ^ (I ∩ J).card) • parityPart I g := by
  dsimp [parityPart]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hodd : oddSupp e = I := (Finset.mem_filter.mp he).2
  rw [signFlip_monomial, hodd]

private lemma sign_orthog {ι : Type*} [Fintype ι] [DecidableEq ι] (I I' : Finset ι) :
    ∑ J : Finset ι, (-1 : ℝ) ^ ((I ∩ J).card + (I' ∩ J).card) =
      if I = I' then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases heq : I = I'
  · subst heq
    rw [if_pos rfl]
    have hterm : ∀ J : Finset ι, (-1 : ℝ) ^ ((I ∩ J).card + (I ∩ J).card) = 1 := fun J => by
      rw [← two_mul, pow_mul]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, mul_one]
    norm_cast
  · rw [if_neg heq]
    have hex : ∃ a : ι, (a ∈ I ∧ a ∉ I') ∨ (a ∈ I' ∧ a ∉ I) := by
      by_contra h
      push Not at h
      apply heq
      ext a
      exact ⟨(h a).1, (h a).2⟩
    rcases hex with ⟨a, hmem⟩
    let τ : Finset ι → Finset ι := fun J => if a ∈ J then J.erase a else insert a J
    have hτ_invol : ∀ J, τ (τ J) = J := fun J => by
      dsimp [τ]
      by_cases ha : a ∈ J
      · rw [if_pos ha, if_neg (Finset.notMem_erase a J), Finset.insert_erase ha]
      · rw [if_neg ha, if_pos (Finset.mem_insert_self a J), Finset.erase_insert ha]
    have hτ_flip : ∀ J, (-1 : ℝ) ^ ((I ∩ τ J).card + (I' ∩ τ J).card) =
        -((-1 : ℝ) ^ ((I ∩ J).card + (I' ∩ J).card)) := fun J => by
      have hcard_erase : ∀ (A J : Finset ι), a ∈ A → a ∈ J →
          (A ∩ J.erase a).card + 1 = (A ∩ J).card := by
        intro A J haA haJ
        have heq_set : A ∩ J = insert a (A ∩ J.erase a) := by
          ext x
          by_cases hx : x = a <;> simp [hx, haA, haJ]
        have hnot : a ∉ A ∩ J.erase a := by simp
        rw [heq_set, Finset.card_insert_of_notMem hnot]
      have hcard_ins : ∀ (A J : Finset ι), a ∈ A → a ∉ J →
          (A ∩ insert a J).card = (A ∩ J).card + 1 := by
        intro A J haA haJ
        have heq_set : A ∩ insert a J = insert a (A ∩ J) := by
          ext x
          by_cases hx : x = a <;> simp [hx, haA, haJ]
        have hnot : a ∉ A ∩ J := by simp [haJ]
        rw [heq_set, Finset.card_insert_of_notMem hnot]
      have hcard_same : ∀ (A J : Finset ι), a ∉ A → (A ∩ τ J).card = (A ∩ J).card := by
        intro A J hna
        congr 1
        ext x
        dsimp [τ]
        split_ifs <;> by_cases hx : x = a <;> simp [hx, hna]
      have hdiff : (I ∩ τ J).card + (I' ∩ τ J).card = (I ∩ J).card + (I' ∩ J).card + 1 ∨
          (I ∩ τ J).card + (I' ∩ τ J).card + 1 = (I ∩ J).card + (I' ∩ J).card := by
        by_cases haJ : a ∈ J
        · right
          rcases hmem with ⟨haI, hnaI'⟩ | ⟨haI', hnaI⟩
          · have h1 := hcard_erase I J haI haJ
            have h2 := hcard_same I' J hnaI'
            dsimp [τ] at h2 ⊢
            rw [if_pos haJ] at h2 ⊢
            omega
          · have h1 := hcard_same I J hnaI
            have h2 := hcard_erase I' J haI' haJ
            dsimp [τ] at h1 ⊢
            rw [if_pos haJ] at h1 ⊢
            omega
        · left
          rcases hmem with ⟨haI, hnaI'⟩ | ⟨haI', hnaI⟩
          · have h1 := hcard_ins I J haI haJ
            have h2 := hcard_same I' J hnaI'
            dsimp [τ] at h2 ⊢
            rw [if_neg haJ] at h2 ⊢
            omega
          · have h1 := hcard_same I J hnaI
            have h2 := hcard_ins I' J haI' haJ
            dsimp [τ] at h1 ⊢
            rw [if_neg haJ] at h1 ⊢
            omega
      rcases hdiff with h | h
      · rw [h, pow_succ]
        ring
      · rw [← h, pow_succ]
        ring
    have hsum_τ : ∑ J : Finset ι, (-1 : ℝ) ^ ((I ∩ τ J).card + (I' ∩ τ J).card) =
        ∑ J : Finset ι, (-1 : ℝ) ^ ((I ∩ J).card + (I' ∩ J).card) := by
      refine Finset.sum_bij (fun J _ => τ J) (fun _ _ => Finset.mem_univ _)
        (fun J₁ _ J₂ _ h => by have := congr_arg τ h; rwa [hτ_invol, hτ_invol] at this)
        (fun J _ => ⟨τ J, Finset.mem_univ _, hτ_invol J⟩) (fun _ _ => rfl)
    simp_rw [hτ_flip, Finset.sum_neg_distrib] at hsum_τ
    linarith

private lemma sum_signFlip_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (g : MvPolynomial ι ℝ) :
    ∑ J : Finset ι, (signFlip J g) ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι) • ∑ I : Finset ι, (parityPart I g) ^ 2 := by
  have hg_sum : ∀ J : Finset ι,
      signFlip J g = ∑ I : Finset ι, ((-1 : ℝ) ^ (I ∩ J).card) • parityPart I g := by
    intro J
    conv_lhs => rw [← sum_parityPart g, map_sum]
    refine Finset.sum_congr rfl fun I _ => signFlip_parityPart J I g
  simp_rw [hg_sum, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcomm2 : (∑ I : Finset ι, ∑ J : Finset ι, ∑ I' : Finset ι,
        (((-1 : ℝ) ^ (I ∩ J).card) • parityPart I g) *
          (((-1 : ℝ) ^ (I' ∩ J).card) • parityPart I' g)) =
      ∑ I : Finset ι, ∑ I' : Finset ι, ∑ J : Finset ι,
        (((-1 : ℝ) ^ (I ∩ J).card) • parityPart I g) *
          (((-1 : ℝ) ^ (I' ∩ J).card) • parityPart I' g) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm2]
  have hswap : ∀ I I' : Finset ι,
      ∑ J : Finset ι,
          (((-1 : ℝ) ^ (I ∩ J).card) • parityPart I g) *
            (((-1 : ℝ) ^ (I' ∩ J).card) • parityPart I' g) =
        (∑ J : Finset ι, (-1 : ℝ) ^ ((I ∩ J).card + (I' ∩ J).card)) •
          (parityPart I g * parityPart I' g) := by
    intro I I'
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]
    rw [mul_comm ((-1 : ℝ) ^ (I' ∩ J).card)]
  calc ∑ I : Finset ι, ∑ I' : Finset ι, ∑ J : Finset ι,
          (((-1 : ℝ) ^ (I ∩ J).card) • parityPart I g) *
            (((-1 : ℝ) ^ (I' ∩ J).card) • parityPart I' g)
      = ∑ I : Finset ι, ∑ I' : Finset ι,
          (∑ J : Finset ι, (-1 : ℝ) ^ ((I ∩ J).card + (I' ∩ J).card)) •
            (parityPart I g * parityPart I' g) := by
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => hswap I I'
    _ = ∑ I : Finset ι, ∑ I' : Finset ι,
          (if I = I' then (2 : ℝ) ^ Fintype.card ι else 0) •
            (parityPart I g * parityPart I' g) := by
          simp_rw [sign_orthog]
    _ = ((2 : ℝ) ^ Fintype.card ι) • ∑ I : Finset ι, parityPart I g * parityPart I g := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_eq_single I]
          · simp
          · intro I' _ hne
            rw [if_neg hne.symm, zero_smul]
          · intro h; simp at h

private noncomputable def halfPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (g : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ e ∈ g.support.filter (fun e => oddSupp e = I),
    monomial (e.mapRange (· / 2) rfl) (coeff e g)

private lemma oddSupp_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι →₀ ℕ} {d : ℕ} (hd : e.degree = d) :
    (oddSupp e).card ≤ d ∧ (oddSupp e).card % 2 = d % 2 ∧
      (e.mapRange (· / 2) rfl).degree = (d - (oddSupp e).card) / 2 := by
  have hsub : oddSupp e ⊆ Finset.univ := Finset.subset_univ _
  have _ := hsub
  have hsum_e : e.degree = 2 * (e.mapRange (· / 2) rfl).degree + (oddSupp e).card := by
    have h1 : e.degree = ∑ i : ι, e i := by
      simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
    have h2 : (e.mapRange (· / 2) rfl).degree = ∑ i : ι, e i / 2 := by
      simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
    rw [h1, h2, Finset.mul_sum]
    have h3 : (oddSupp e).card = ∑ i : ι, if i ∈ oddSupp e then 1 else 0 := by
      simp
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ oddSupp e
    · have hmod : e i % 2 = 1 := (Finset.mem_filter.mp hi).2
      rw [if_pos hi]
      omega
    · have hmod : e i % 2 ≠ 1 := by simpa [oddSupp] using hi
      rw [if_neg hi]
      omega
  omega

private lemma parityPart_eq_zero_of_bad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : MvPolynomial ι ℝ} {d : ℕ} (hg : g.IsHomogeneous d) (I : Finset ι)
    (hbad : ¬ (I.card ≤ d ∧ I.card % 2 = d % 2)) :
    parityPart I g = 0 := by
  dsimp [parityPart]
  refine Finset.sum_eq_zero fun e he => ?_
  rcases Finset.mem_filter.mp he with ⟨he_supp, rfl⟩
  exfalso
  apply hbad
  have hdeg : e.degree = d := by
    rw [Finsupp.degree_apply]
    exact (hg.degree_eq_sum_deg_support he_supp).symm
  have h := oddSupp_degree hdeg
  exact ⟨h.1, h.2.1⟩

private lemma halfPart_isHomogeneous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : MvPolynomial ι ℝ} {d : ℕ} (hg : g.IsHomogeneous d) (I : Finset ι) :
    (halfPart I g).IsHomogeneous ((d - I.card) / 2) := by
  dsimp [halfPart]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  rcases Finset.mem_filter.mp he with ⟨he_supp, rfl⟩
  have hdeg : e.degree = d := by
    rw [Finsupp.degree_apply]
    exact (hg.degree_eq_sum_deg_support he_supp).symm
  exact isHomogeneous_monomial (coeff e g) (oddSupp_degree hdeg).2.2

private lemma parityPart_eq_prod_X_mul_phi_halfPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (g : MvPolynomial ι ℝ) :
    parityPart I g = (∏ i ∈ I, (X i : MvPolynomial ι ℝ)) *
      aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) (halfPart I g) := by
  unfold parityPart halfPart
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hodd : oddSupp e = I := (Finset.mem_filter.mp he).2
  rw [phi_monomial, monomial_eq, monomial_eq, mul_left_comm]
  congr 1
  change (∏ i ∈ e.support, (X i : MvPolynomial ι ℝ) ^ e i) =
    (∏ j ∈ I, (X j : MvPolynomial ι ℝ)) *
      ∏ i ∈ (2 • e.mapRange (· / 2) rfl).support,
        (X i : MvPolynomial ι ℝ) ^ (2 • e.mapRange (· / 2) rfl) i
  have h1 : (∏ j ∈ I, (X j : MvPolynomial ι ℝ)) = ∏ j ∈ Finset.univ, if j ∈ I then X j else 1 := by
    simp [Finset.prod_ite_mem]
  rw [h1]
  have hprod1 : ∏ i ∈ e.support, (X i : MvPolynomial ι ℝ) ^ e i =
      ∏ i ∈ Finset.univ, (X i : MvPolynomial ι ℝ) ^ e i := by
    refine Finset.prod_subset (Finset.subset_univ e.support) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hprod2 : ∏ i ∈ (2 • e.mapRange (· / 2) rfl).support,
        (X i : MvPolynomial ι ℝ) ^ (2 • e.mapRange (· / 2) rfl) i =
      ∏ i ∈ Finset.univ, (X i : MvPolynomial ι ℝ) ^ (2 * (e i / 2)) := by
    have hsub := Finset.subset_univ (2 • e.mapRange (· / 2) rfl).support
    rw [← Finset.prod_subset hsub]
    · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    · intro i _ hi
      have h0 := Finsupp.notMem_support_iff.mp hi
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply] at h0
      have hzero : 2 * (e i / 2) = 0 := h0
      rw [hzero, pow_zero]
  rw [hprod1, hprod2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiI : i ∈ I
  · have hmem_odd : i ∈ oddSupp e := by rwa [hodd]
    have hmod : e i % 2 = 1 := (Finset.mem_filter.mp hmem_odd).2
    have hexp : e i = 1 + 2 * (e i / 2) := by omega
    rw [if_pos hiI]
    nth_rw 1 [hexp]
    rw [pow_add, pow_one]
  · have hmod : e i % 2 ≠ 1 := by
      have hi_not : i ∉ oddSupp e := hodd ▸ hiI
      simpa [oddSupp] using hi_not
    have hexp : e i = 2 * (e i / 2) := by omega
    rw [if_neg hiI, one_mul]
    nth_rw 1 [hexp]

private lemma phi_prod_X {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) (∏ i ∈ I, (X i : MvPolynomial ι ℝ)) =
      (∏ i ∈ I, (X i : MvPolynomial ι ℝ)) ^ 2 := by
  rw [map_prod]
  simp_rw [aeval_X]
  rw [← Finset.prod_pow]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (q : MvPolynomial ι ℝ) (d : ℕ)
    (hq : q.IsHomogeneous d) :
    IsSumSq (aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2) q) ↔
      ∃ σ : Finset ι → MvPolynomial ι ℝ,
        (∀ I : Finset ι, I.card ≤ d → I.card % 2 = d % 2 →
          (σ I).IsHomogeneous (d - I.card) ∧ IsSumSq (σ I)) ∧
        q = ∑ I ∈ Finset.univ.filter (fun I : Finset ι => I.card ≤ d ∧ I.card % 2 = d % 2),
              σ I * ∏ i ∈ I, X i := by
  let φ : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
    aeval (fun i => (X i : MvPolynomial ι ℝ) ^ 2)
  constructor
  · intro hsq
    rcases isSumSq_exists_fin hsq with ⟨k, g, hg_eq⟩
    have hg_hom : ∀ j, (g j).IsHomogeneous d :=
      sum_sq_isHomogeneous g (hg_eq ▸ phi_isHomogeneous hq)
    have hphi_sum : ∑ J : Finset ι, signFlip J (φ q) =
        ∑ J : Finset ι, ∑ j : Fin k, (signFlip J (g j)) ^ 2 := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hg_eq, map_sum]
      simp_rw [map_pow]
    have hlhs : ∑ J : Finset ι, signFlip J (φ q) = ((2 : ℝ) ^ Fintype.card ι) • φ q := by
      have hterm : ∀ J : Finset ι, signFlip J (φ q) = φ q := fun J => signFlip_phi J q
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset]
      rw [nsmul_eq_mul, Algebra.smul_def, algebraMap_eq]
      norm_cast
    have hrhs : ∑ J : Finset ι, ∑ j : Fin k, (signFlip J (g j)) ^ 2 =
        ((2 : ℝ) ^ Fintype.card ι) • ∑ I : Finset ι, ∑ j : Fin k, (parityPart I (g j)) ^ 2 := by
      rw [Finset.sum_comm]
      have heq1 : (∑ j : Fin k, ∑ J : Finset ι, (signFlip J (g j)) ^ 2) =
          ∑ j : Fin k, ((2 : ℝ) ^ Fintype.card ι) • ∑ I : Finset ι, (parityPart I (g j)) ^ 2 :=
        Finset.sum_congr rfl fun j _ => sum_signFlip_sq (g j)
      rw [heq1, ← Finset.smul_sum, Finset.sum_comm]
    rw [hlhs, hrhs] at hphi_sum
    have h2ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
    have hphi_par : φ q = ∑ I : Finset ι, ∑ j : Fin k, (parityPart I (g j)) ^ 2 := by
      have hmul := congr_arg (((2 : ℝ) ^ Fintype.card ι)⁻¹ • ·) hphi_sum
      rwa [smul_smul, inv_mul_cancel₀ h2ne, one_smul,
        smul_smul, inv_mul_cancel₀ h2ne, one_smul] at hmul
    let σ : Finset ι → MvPolynomial ι ℝ := fun I => ∑ j : Fin k, (halfPart I (g j)) ^ 2
    refine ⟨σ, ?_, ?_⟩
    · intro I hId hmod
      refine ⟨?_, ?_⟩
      · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        have hj := halfPart_isHomogeneous (hg_hom j) I
        have hpow : ((halfPart I (g j)) ^ 2).IsHomogeneous ((d - I.card) / 2 + (d - I.card) / 2) := by
          rw [sq]
          exact hj.mul hj
        have heven : (d - I.card) / 2 + (d - I.card) / 2 = d - I.card := by omega
        rwa [heven] at hpow
      · exact IsSumSq.sum_sq Finset.univ fun j => halfPart I (g j)
    · apply phi_injective
      change φ q = φ _
      rw [hphi_par, map_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun I : Finset ι => I.card ≤ d ∧ I.card % 2 = d % 2)]
      have hbad0 : ∑ I ∈ Finset.univ.filter (fun I : Finset ι => ¬(I.card ≤ d ∧ I.card % 2 = d % 2)),
          ∑ j : Fin k, (parityPart I (g j)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun I hI => Finset.sum_eq_zero fun j _ => ?_
        rw [parityPart_eq_zero_of_bad (hg_hom j) I (Finset.mem_filter.mp hI).2, zero_pow two_ne_zero]
      rw [hbad0, add_zero]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, phi_prod_X I]
      dsimp [σ]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [parityPart_eq_prod_X_mul_phi_halfPart I (g j), mul_pow, map_pow]
      ring
  · rintro ⟨σ, hσ, hq_eq⟩
    change IsSumSq (φ q)
    rw [hq_eq, map_sum]
    refine IsSumSq.sum fun I hI => ?_
    rcases Finset.mem_filter.mp hI with ⟨_, hId, hmod⟩
    rw [map_mul, phi_prod_X I]
    exact IsSumSq.mul (isSumSq_map φ (hσ I hId hmod).2)
      (by rw [sq]; exact IsSumSq.mul_self _)
