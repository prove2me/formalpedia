-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveProj_elim
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:59:11.974458+00:00
-- url     : https://prove2.me/submissions/ea0b33c4-151f-4d1b-b884-464a138d72a4

import Definitions.hex_df.hex_3d.Def_HodgeComputerFPT_GlobalOneForm_AlgDefs

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section CurveProjElimProof

/-! ### Block 1: Homogeneous Submodule Basis, Hilbert Bound (`≤ 63` at `deg 11`) & Special-Fiber Dimension-1 -/

private lemma equivFunOnFinite_symm_apply4 {α : Type*} [Zero α] (f : Fin 4 → α) (i : Fin 4) :
    (Finsupp.equivFunOnFinite.symm f) i = f i := rfl

private lemma equivFunOnFinite_symm_apply_fin {ι α : Type*} [Fintype ι] [Zero α]
    (f : ι → α) (i : ι) : (Finsupp.equivFunOnFinite.symm f) i = f i := rfl

private lemma mvpoly_support_nonempty {R : Type*} [CommSemiring R] {p : MvPolynomial (Fin 4) R}
    (hp : p ≠ 0) : p.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  apply hp; ext m
  rw [MvPolynomial.coeff_zero]
  by_contra hc
  exact Finset.notMem_empty m (h ▸ MvPolynomial.mem_support_iff.mpr hc)

private lemma homogeneousComponent_eq_zero_of_isHomogeneous_ne {R : Type*} [CommSemiring R]
    {m n : ℕ} {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous m) (hne : m ≠ n) :
    MvPolynomial.homogeneousComponent n p = 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with h
  · by_contra hc
    have hw := hp hc
    have hdeg : Finsupp.degree e = m := by
      change ∑ i ∈ e.support, e i = m
      rw [Finsupp.weight_apply] at hw
      simpa only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using hw
    exact hne (hdeg.symm.trans h)
  · rfl

/-- Explicit finite set of 4-variable exponents of total degree `n`. -/
def exp4Set (n : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  (((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    (fun t => t.1 + t.2.1 + t.2.2 ≤ n)).image
    (fun t => Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2, n - (t.1 + t.2.1 + t.2.2)])

lemma mem_exp4Set_iff (n : ℕ) (m : Fin 4 →₀ ℕ) :
    m ∈ exp4Set n ↔ m 0 + m 1 + m 2 + m 3 = n := by
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b, c⟩, ht, rfl⟩
    have hle : a + b + c ≤ n := (Finset.mem_filter.mp ht).2
    change a + b + c + (n - (a + b + c)) = n
    omega
  · intro hm
    have h012 : m 0 + m 1 + m 2 ≤ n := by omega
    have h0lt : m 0 < n + 1 := by omega
    have h1lt : m 1 < n + 1 := by omega
    have h2lt : m 2 < n + 1 := by omega
    refine Finset.mem_image.mpr ⟨(m 0, m 1, m 2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, h012⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h0lt,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1lt, Finset.mem_range.mpr h2lt⟩⟩
    · ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change n - (m 0 + m 1 + m 2) = m 3; omega

lemma exp4Set_degree_eq (n : ℕ) {m : Fin 4 →₀ ℕ} (hm : m ∈ exp4Set n) :
    Finsupp.degree m = n := by
  have hsum := (mem_exp4Set_iff n m).mp hm
  change ∑ i ∈ m.support, m i = n
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_four]
  exact hsum

lemma mem_exp4Set_of_weight_eq (n : ℕ) {m : Fin 4 →₀ ℕ}
    (hw : Finsupp.weight (1 : Fin 4 → ℕ) m = n) : m ∈ exp4Set n := by
  rw [mem_exp4Set_iff]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hw
  simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw

private lemma card_pair_le (k : ℕ) :
    (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter
      (fun p => p.1 + p.2 ≤ k)).card = (k + 2).choose 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hsplit : ((Finset.range (k + 2)) ×ˢ (Finset.range (k + 2))).filter (fun p => p.1 + p.2 ≤ k + 1) =
        (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p => p.1 + p.2 ≤ k)) ∪
        ((Finset.range (k + 2)).image fun a => (a, k + 1 - a)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _⟩, hle⟩
        by_cases hlt : a + b ≤ k
        · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨_, _⟩, hle⟩ | ⟨a', ha', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint
        (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p => p.1 + p.2 ≤ k))
        ((Finset.range (k + 2)).image fun a => (a, k + 1 - a)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      rcases Finset.mem_image.mp hp2 with ⟨a, ha, rfl⟩
      have ha' := Finset.mem_range.mp ha
      dsimp only at h1; omega
    have hcard_eq : ((Finset.range (k + 2)).image fun a => (a, k + 1 - a)).card = k + 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hcard_eq]
    have hch : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ (k + 2) 1
    rw [Nat.choose_one_right] at hch
    rw [show k + 1 + 2 = k + 3 by omega, hch]
    omega

lemma card_exp4Set (n : ℕ) : (exp4Set n).card = (n + 3).choose 3 := by
  have hinj : Set.InjOn
      (fun t : ℕ × ℕ × ℕ => Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2, n - (t.1 + t.2.1 + t.2.2)])
      (((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
        (fun t => t.1 + t.2.1 + t.2.2 ≤ n) : Set (ℕ × ℕ × ℕ)) := by
    intro t₁ _ t₂ _ h
    have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
    have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
    simp only [equivFunOnFinite_symm_apply4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  rw [exp4Set, Finset.card_image_of_injOn hinj]
  clear hinj
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit : ((Finset.range (n + 2)) ×ˢ ((Finset.range (n + 2)) ×ˢ (Finset.range (n + 2)))).filter
          (fun t => t.1 + t.2.1 + t.2.2 ≤ n + 1) =
        (((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
          (fun t => t.1 + t.2.1 + t.2.2 ≤ n)) ∪
        ((((Finset.range (n + 2)) ×ˢ (Finset.range (n + 2))).filter
          (fun p => p.1 + p.2 ≤ n + 1)).image fun p => (p.1, p.2, n + 1 - (p.1 + p.2))) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _, _⟩, hle⟩
        by_cases hlt : a + b + c ≤ n
        · exact Or.inl ⟨⟨by omega, by omega, by omega⟩, hlt⟩
        · exact Or.inr ⟨(a, b), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl, by omega⟩
      · rintro (⟨⟨_, _, _⟩, hle⟩ | ⟨⟨a', b'⟩, ⟨⟨_, _⟩, hle⟩, rfl, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint
        (((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
          (fun t => t.1 + t.2.1 + t.2.2 ≤ n))
        ((((Finset.range (n + 2)) ×ˢ (Finset.range (n + 2))).filter
          (fun p => p.1 + p.2 ≤ n + 1)).image fun p => (p.1, p.2, n + 1 - (p.1 + p.2))) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2
      rcases Finset.mem_image.mp ht2 with ⟨p, hp, rfl⟩
      have hp' := (Finset.mem_filter.mp hp).2
      dsimp only at h1; omega
    have hinj2 : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2, n + 1 - (p.1 + p.2))) :=
      fun p₁ p₂ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injective _ hinj2,
      card_pair_le (n + 1)]
    have hch : (n + 4).choose 3 = (n + 3).choose 2 + (n + 3).choose 3 := Nat.choose_succ_succ (n + 3) 2
    rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega, hch]
    omega

/-- Explicit `R`-basis of the degree-`n` homogeneous submodule of `MvPolynomial (Fin 4) R`. -/
noncomputable def homogeneousBasis_fin4 (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (exp4Set n) R (MvPolynomial.homogeneousSubmodule (Fin 4) R n) :=
  Module.Basis.ofRepr
    { toFun := fun p => Finsupp.equivFunOnFinite.symm fun m => p.1.coeff m.1
      map_add' := fun p q => by
        ext m
        change (p.1 + q.1).coeff m.1 = p.1.coeff m.1 + q.1.coeff m.1
        exact MvPolynomial.coeff_add _ _ _
      map_smul' := fun r p => by
        ext m
        change (r • p.1).coeff m.1 = r * p.1.coeff m.1
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
      invFun := fun c =>
        ⟨∑ m : exp4Set n, MvPolynomial.monomial m.1 (c m),
          MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
            MvPolynomial.isHomogeneous_monomial (c m) (exp4Set_degree_eq n m.2)⟩
      left_inv := fun p => by
        apply Subtype.ext
        ext e
        change (∑ m : exp4Set n, MvPolynomial.monomial m.1 (p.1.coeff m.1)).coeff e = p.1.coeff e
        rw [MvPolynomial.coeff_sum]
        by_cases he : e ∈ exp4Set n
        · rw [Finset.sum_eq_single ⟨e, he⟩]
          · simp [MvPolynomial.coeff_monomial]
          · intro m _ hm
            have hne : m.1 ≠ e := fun h => hm (Subtype.ext h)
            simp [MvPolynomial.coeff_monomial, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_zero]
          · symm; by_contra hc
            exact he (mem_exp4Set_of_weight_eq n (p.2 hc))
          · intro m _
            have hne : m.1 ≠ e := fun h => he (h ▸ m.2)
            simp [MvPolynomial.coeff_monomial, hne]
      right_inv := fun c => by
        ext m
        change (∑ m' : exp4Set n, MvPolynomial.monomial m'.1 (c m')).coeff m.1 = c m
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
        · simp [MvPolynomial.coeff_monomial]
        · intro m' _ hm'
          have hne : m'.1 ≠ m.1 := fun h => hm' (Subtype.ext h)
          simp [MvPolynomial.coeff_monomial, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim }

lemma homogeneousSubmodule_fin4_finite (R : Type*) [CommRing R] (n : ℕ) :
    Module.Finite R (MvPolynomial.homogeneousSubmodule (Fin 4) R n) :=
  Module.Finite.of_basis (homogeneousBasis_fin4 R n)

lemma finrank_homogeneousSubmodule_fin4 (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (MvPolynomial.homogeneousSubmodule (Fin 4) F n) = (n + 3).choose 3 := by
  rw [Module.finrank_eq_card_basis (homogeneousBasis_fin4 F n), Fintype.card_coe, card_exp4Set]

/-- If `F` (deg `d₁`) and `G` (deg `d₂`) are homogeneous and `q * F = p` with `p` homogeneous of
degree `n` (`d₁ ≤ n`) and `F ≠ 0` over an integral domain `R`, then `q` is homogeneous of degree `n - d₁`. -/
lemma isHomogeneous_of_mul_eq_homogeneous {R : Type*} [CommRing R] [IsDomain R]
    {d n : ℕ} {F q : MvPolynomial (Fin 4) R} (hF0 : F ≠ 0) (hF : F.IsHomogeneous d)
    (hFq : (q * F).IsHomogeneous n) (hdn : d ≤ n) :
    q.IsHomogeneous (n - d) := by
  have hcomp : MvPolynomial.homogeneousComponent n (q * F) = q * F :=
    homogeneousComponent_eq_self_of_isHomogeneous hFq
  have hmul_comp : MvPolynomial.homogeneousComponent (n - d) q * F = q * F := by
    have h1 : (MvPolynomial.homogeneousComponent (n - d) q * F).IsHomogeneous n := by
      have h2 := (MvPolynomial.homogeneousComponent_isHomogeneous (n - d) q).mul hF
      rwa [Nat.sub_add_cancel hdn] at h2
    rw [← hcomp]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent q, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single (n - d)]
    · exact (homogeneousComponent_eq_self_of_isHomogeneous h1).symm
    · intro k _ hk
      have hkd : (MvPolynomial.homogeneousComponent k q * F).IsHomogeneous (k + d) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous k q).mul hF
      have hne : k + d ≠ n := by omega
      exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hkd hne
    · intro hnot
      have hq0 : MvPolynomial.homogeneousComponent (n - d) q = 0 := by
        by_contra hne
        have hmem : n - d ∈ Finset.range (q.totalDegree + 1) := by
          obtain ⟨m, hm⟩ := mvpoly_support_nonempty hne
          have hwt := (MvPolynomial.homogeneousComponent_isHomogeneous (n - d) q)
            (MvPolynomial.mem_support_iff.mp hm)
          have hcm : q.coeff m ≠ 0 := by
            have hm' := MvPolynomial.mem_support_iff.mp hm
            rw [MvPolynomial.coeff_homogeneousComponent] at hm'
            exact fun hc => hm' (by simp [hc])
          have hle : Finsupp.degree m ≤ q.totalDegree := by
            rw [MvPolynomial.totalDegree]
            exact Finset.le_sup (f := fun s => s.sum fun _ e => e) (MvPolynomial.mem_support_iff.mpr hcm)
          have hwt_eq : Finsupp.weight (1 : Fin 4 → ℕ) m = Finsupp.degree m := by
            rw [Finsupp.weight_apply]; change ∑ i ∈ m.support, m i • 1 = ∑ i ∈ m.support, m i; simp
          rw [hwt_eq] at hwt
          exact Finset.mem_range.mpr (by omega)
        exact hnot hmem
      rw [hq0, zero_mul, map_zero]
  have hqeq : q = MvPolynomial.homogeneousComponent (n - d) q :=
    mul_right_cancel₀ hF0 hmul_comp.symm
  rw [hqeq]
  exact MvPolynomial.homogeneousComponent_isHomogeneous (n - d) q

/-- Any non-unit factor `P` of a nonzero homogeneous polynomial `F` over a field `κ` is homogeneous
of positive degree `1 ≤ d_P ≤ d_F`. -/
lemma isHomogeneous_of_dvd_homogeneous {κ : Type*} [Field κ] {d : ℕ} {F P : MvPolynomial (Fin 4) κ}
    (hF0 : F ≠ 0) (hF : F.IsHomogeneous d) (hPnu : ¬ IsUnit P) (hdvd : P ∣ F) :
    ∃ dP : ℕ, 1 ≤ dP ∧ dP ≤ d ∧ P.IsHomogeneous dP := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hP0 : P ≠ 0 := fun h0 => hF0 (by rw [hQ, h0, zero_mul])
  have hQ0 : Q ≠ 0 := fun h0 => hF0 (by rw [hQ, h0, mul_zero])
  have hP_nonempty : (Finset.image (fun m => Finsupp.degree m) P.support).Nonempty :=
    (mvpoly_support_nonempty hP0).image _
  have hQ_nonempty : (Finset.image (fun m => Finsupp.degree m) Q.support).Nonempty :=
    (mvpoly_support_nonempty hQ0).image _
  let pMin := (Finset.image (fun m => Finsupp.degree m) P.support).min' hP_nonempty
  let pMax := (Finset.image (fun m => Finsupp.degree m) P.support).max' hP_nonempty
  let qMin := (Finset.image (fun m => Finsupp.degree m) Q.support).min' hQ_nonempty
  let qMax := (Finset.image (fun m => Finsupp.degree m) Q.support).max' hQ_nonempty
  have hcomp_ne : ∀ (R : MvPolynomial (Fin 4) κ) (k : ℕ),
      (∃ m ∈ R.support, Finsupp.degree m = k) → MvPolynomial.homogeneousComponent k R ≠ 0 := by
    intro R k ⟨m, hm, hmk⟩ h0
    have hc := congrArg (fun p : MvPolynomial (Fin 4) κ => p.coeff m) h0
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero] at hc
    rw [if_pos hmk] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hPmin_ne : MvPolynomial.homogeneousComponent pMin P ≠ 0 :=
    hcomp_ne P pMin (by rcases Finset.mem_image.mp (Finset.min'_mem _ hP_nonempty) with ⟨m, hm, h⟩; exact ⟨m, hm, h⟩)
  have hPmax_ne : MvPolynomial.homogeneousComponent pMax P ≠ 0 :=
    hcomp_ne P pMax (by rcases Finset.mem_image.mp (Finset.max'_mem _ hP_nonempty) with ⟨m, hm, h⟩; exact ⟨m, hm, h⟩)
  have hQmin_ne : MvPolynomial.homogeneousComponent qMin Q ≠ 0 :=
    hcomp_ne Q qMin (by rcases Finset.mem_image.mp (Finset.min'_mem _ hQ_nonempty) with ⟨m, hm, h⟩; exact ⟨m, hm, h⟩)
  have hQmax_ne : MvPolynomial.homogeneousComponent qMax Q ≠ 0 :=
    hcomp_ne Q qMax (by rcases Finset.mem_image.mp (Finset.max'_mem _ hQ_nonempty) with ⟨m, hm, h⟩; exact ⟨m, hm, h⟩)
  have hcomp_zero_lt : ∀ (R : MvPolynomial (Fin 4) κ) (k : ℕ),
      (∀ m ∈ R.support, k < Finsupp.degree m) → MvPolynomial.homogeneousComponent k R = 0 := by
    intro R k hlt; ext m; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hm
    · by_contra hc; exact (hlt m (MvPolynomial.mem_support_iff.mpr hc)).ne hm.symm
    · rfl
  have hcomp_zero_gt : ∀ (R : MvPolynomial (Fin 4) κ) (k : ℕ),
      (∀ m ∈ R.support, Finsupp.degree m < k) → MvPolynomial.homogeneousComponent k R = 0 := by
    intro R k hgt; ext m; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hm
    · by_contra hc; exact (hgt m (MvPolynomial.mem_support_iff.mpr hc)).ne hm
    · rfl
  have hpMin_le : pMin ≤ P.totalDegree := by
    rcases Finset.mem_image.mp (Finset.min'_mem _ hP_nonempty) with ⟨m, hm, hdeg⟩
    change (Finset.image (fun m => Finsupp.degree m) P.support).min' hP_nonempty ≤ P.totalDegree
    rw [← hdeg, MvPolynomial.totalDegree]; exact Finset.le_sup hm
  have hpMax_le : pMax ≤ P.totalDegree := by
    rcases Finset.mem_image.mp (Finset.max'_mem _ hP_nonempty) with ⟨m, hm, hdeg⟩
    change (Finset.image (fun m => Finsupp.degree m) P.support).max' hP_nonempty ≤ P.totalDegree
    rw [← hdeg, MvPolynomial.totalDegree]; exact Finset.le_sup hm
  have hqMin_le : qMin ≤ Q.totalDegree := by
    rcases Finset.mem_image.mp (Finset.min'_mem _ hQ_nonempty) with ⟨m, hm, hdeg⟩
    change (Finset.image (fun m => Finsupp.degree m) Q.support).min' hQ_nonempty ≤ Q.totalDegree
    rw [← hdeg, MvPolynomial.totalDegree]; exact Finset.le_sup hm
  have hqMax_le : qMax ≤ Q.totalDegree := by
    rcases Finset.mem_image.mp (Finset.max'_mem _ hQ_nonempty) with ⟨m, hm, hdeg⟩
    change (Finset.image (fun m => Finsupp.degree m) Q.support).max' hQ_nonempty ≤ Q.totalDegree
    rw [← hdeg, MvPolynomial.totalDegree]; exact Finset.le_sup hm
  have hprod_min : MvPolynomial.homogeneousComponent (pMin + qMin) (P * Q) =
      MvPolynomial.homogeneousComponent pMin P * MvPolynomial.homogeneousComponent qMin Q := by
    conv_lhs =>
      rw [← MvPolynomial.sum_homogeneousComponent P, ← MvPolynomial.sum_homogeneousComponent Q,
        Finset.sum_mul_sum, map_sum]
    rw [Finset.sum_eq_single pMin]
    · rw [map_sum, Finset.sum_eq_single qMin]
      · exact homogeneousComponent_eq_self_of_isHomogeneous
          ((MvPolynomial.homogeneousComponent_isHomogeneous pMin P).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous qMin Q))
      · intro b _ hne
        exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
          ((MvPolynomial.homogeneousComponent_isHomogeneous pMin P).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous b Q)) (by omega)
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · intro a _ ha
      rw [map_sum]; refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : a + b = pMin + qMin
      · by_cases hlt : a < pMin
        · rw [hcomp_zero_lt P a (fun m hm => lt_of_lt_of_le hlt (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm))),
            zero_mul, map_zero]
        · have hblt : b < qMin := by omega
          rw [hcomp_zero_lt Q b (fun m hm => lt_of_lt_of_le hblt (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm))),
            mul_zero, map_zero]
      · exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
          ((MvPolynomial.homogeneousComponent_isHomogeneous a P).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous b Q)) hab
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hprod_max : MvPolynomial.homogeneousComponent (pMax + qMax) (P * Q) =
      MvPolynomial.homogeneousComponent pMax P * MvPolynomial.homogeneousComponent qMax Q := by
    conv_lhs =>
      rw [← MvPolynomial.sum_homogeneousComponent P, ← MvPolynomial.sum_homogeneousComponent Q,
        Finset.sum_mul_sum, map_sum]
    rw [Finset.sum_eq_single pMax]
    · rw [map_sum, Finset.sum_eq_single qMax]
      · exact homogeneousComponent_eq_self_of_isHomogeneous
          ((MvPolynomial.homogeneousComponent_isHomogeneous pMax P).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous qMax Q))
      · intro b _ hne
        exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
          ((MvPolynomial.homogeneousComponent_isHomogeneous pMax P).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous b Q)) (by omega)
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · intro a _ ha
      rw [map_sum]; refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : a + b = pMax + qMax
      · by_cases hgt : pMax < a
        · rw [hcomp_zero_gt P a (fun m hm => lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hm)) hgt),
            zero_mul, map_zero]
        · have hbgt : qMax < b := by omega
          rw [hcomp_zero_gt Q b (fun m hm => lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hm)) hbgt),
            mul_zero, map_zero]
      · exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
          ((MvPolynomial.homogeneousComponent_isHomogeneous a P).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous b Q)) hab
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hmin_eq : pMin + qMin = d := by
    by_contra hne
    have h0 := homogeneousComponent_eq_zero_of_isHomogeneous_ne hF (Ne.symm hne)
    rw [hQ, hprod_min] at h0
    exact mul_ne_zero hPmin_ne hQmin_ne h0
  have hmax_eq : pMax + qMax = d := by
    by_contra hne
    have h0 := homogeneousComponent_eq_zero_of_isHomogeneous_ne hF (Ne.symm hne)
    rw [hQ, hprod_max] at h0
    exact mul_ne_zero hPmax_ne hQmax_ne h0
  have hp_le : pMin ≤ pMax := Finset.min'_le _ _ (Finset.max'_mem _ hP_nonempty)
  have hq_le : qMin ≤ qMax := Finset.min'_le _ _ (Finset.max'_mem _ hQ_nonempty)
  have hp_eq : pMin = pMax := by omega
  have hP_hom : P.IsHomogeneous pMin := by
    intro m hm
    have hmem : Finsupp.degree m ∈ Finset.image (fun m => Finsupp.degree m) P.support :=
      Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hm)
    have h1 := Finset.min'_le _ _ hmem
    have h2 := Finset.le_max' _ _ hmem
    have hwt_eq : Finsupp.weight (1 : Fin 4 → ℕ) m = Finsupp.degree m := by
      rw [Finsupp.weight_apply]; change ∑ i ∈ m.support, m i • 1 = ∑ i ∈ m.support, m i; simp
    rw [hwt_eq]; omega
  have hp_pos : 1 ≤ pMin := by
    by_contra h0
    have hp0 : pMin = 0 := by omega
    rw [hp0] at hP_hom
    have hPc : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.coeff_C]
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        by_contra hc
        have hwt := hP_hom hc
        have hwt_eq : Finsupp.weight (1 : Fin 4 → ℕ) m = Finsupp.degree m := by
          rw [Finsupp.weight_apply]; change ∑ i ∈ m.support, m i • 1 = ∑ i ∈ m.support, m i; simp
        rw [hwt_eq] at hwt
        apply hm; ext i
        change ∑ j ∈ m.support, m j = 0 at hwt
        rw [Finset.sum_eq_zero_iff] at hwt
        by_cases hi : i ∈ m.support
        · exact hwt i hi
        · exact Finsupp.notMem_support_iff.mp hi
    have hc0_ne : P.coeff 0 ≠ 0 := fun hc => hP0 (by rw [hPc, hc, map_zero])
    exact hPnu (by rw [hPc]; exact (hc0_ne.isUnit).map MvPolynomial.C)
  exact ⟨pMin, hp_pos, by omega, hP_hom⟩

/-- **Hilbert Bound at Degree 11:** For any two coprime homogeneous polynomials
`F` (deg 2) and `G` (deg 3) in `L[x₀, x₁, x₂, x₃]`, the degree-11 quotient
`L[x]₁₁ / (F, G)₁₁` has dimension `≤ 63`. -/
theorem finrank_quot_deg11_le_63 {L : Type*} [Field L]
    {F G : MvPolynomial (Fin 4) L}
    (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 3) (_hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hrel : IsRelPrime F G) :
    let V11 := MvPolynomial.homogeneousSubmodule (Fin 4) L 11
    let I11 : Submodule L V11 :=
      Submodule.comap V11.subtype ((Ideal.span ({F, G} : Set (MvPolynomial (Fin 4) L))).restrictScalars L)
    Module.finrank L (V11 ⧸ I11) ≤ 63 := by
  intro V11 I11
  let V9 := MvPolynomial.homogeneousSubmodule (Fin 4) L 9
  let V8 := MvPolynomial.homogeneousSubmodule (Fin 4) L 8
  let V6 := MvPolynomial.homogeneousSubmodule (Fin 4) L 6
  have : FiniteDimensional L V11 := homogeneousSubmodule_fin4_finite L 11
  have : FiniteDimensional L V9 := homogeneousSubmodule_fin4_finite L 9
  have : FiniteDimensional L V8 := homogeneousSubmodule_fin4_finite L 8
  have : FiniteDimensional L V6 := homogeneousSubmodule_fin4_finite L 6
  let Φ : V9 × V8 →ₗ[L] V11 :=
    { toFun := fun pq => ⟨pq.1.1 * F + pq.2.1 * G, (pq.1.2.mul hF).add (pq.2.2.mul hG)⟩
      map_add' := fun a b => Subtype.ext (by
        change (a.1.1 + b.1.1) * F + (a.2.1 + b.2.1) * G = (a.1.1 * F + a.2.1 * G) + (b.1.1 * F + b.2.1 * G)
        ring)
      map_smul' := fun c a => Subtype.ext (by
        change (c • a.1.1) * F + (c • a.2.1) * G = c • (a.1.1 * F + a.2.1 * G)
        simp only [smul_add, smul_mul_assoc]) }
  have hrange_le : LinearMap.range Φ ≤ I11 := by
    rintro ⟨y, hy⟩ ⟨⟨p, q⟩, hEq⟩
    change y ∈ Ideal.span ({F, G} : Set (MvPolynomial (Fin 4) L))
    have hy_eq : y = p.1 * F + q.1 * G := (congrArg Subtype.val hEq).symm
    rw [hy_eq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert F _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem F (Set.mem_singleton G))))
  -- Bound `finrank (ker Φ) ≤ finrank V6 = 84` via `ker Φ ↪ V6`:
  have hker_dvd : ∀ pq : LinearMap.ker Φ, ∃ r : V6, pq.1.1.1 = r.1 * G := by
    rintro ⟨⟨p, q⟩, hpq⟩
    have h0 : p.1 * F + q.1 * G = 0 := congrArg Subtype.val hpq
    have hdvd : G ∣ p.1 * F := ⟨-q.1, by linear_combination h0⟩
    have hGp : G ∣ p.1 := hrel.symm.dvd_of_dvd_mul_right hdvd
    obtain ⟨r, hr⟩ := hGp
    have hr' : p.1 = r * G := by rw [hr, mul_comm]
    have hrhom : r.IsHomogeneous 6 :=
      isHomogeneous_of_mul_eq_homogeneous hG0 hG (hr' ▸ p.2) (by omega)
    exact ⟨⟨r, hrhom⟩, hr'⟩
  let ψ : LinearMap.ker Φ →ₗ[L] V6 :=
    { toFun := fun pq => Classical.choose (hker_dvd pq)
      map_add' := fun x y => by
        apply Subtype.ext; apply mul_right_cancel₀ hG0
        change (Classical.choose (hker_dvd (x + y))).1 * G =
          ((Classical.choose (hker_dvd x)).1 + (Classical.choose (hker_dvd y)).1) * G
        rw [add_mul, ← Classical.choose_spec (hker_dvd x), ← Classical.choose_spec (hker_dvd y)]
        exact (Classical.choose_spec (hker_dvd (x + y))).symm
      map_smul' := fun c x => by
        apply Subtype.ext; apply mul_right_cancel₀ hG0
        change (Classical.choose (hker_dvd (c • x))).1 * G = (c • (Classical.choose (hker_dvd x)).1) * G
        rw [smul_mul_assoc, ← Classical.choose_spec (hker_dvd x)]
        exact (Classical.choose_spec (hker_dvd (c • x))).symm }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro pq h0
    have hp0 : pq.1.1.1 = 0 := by
      have hspec := Classical.choose_spec (hker_dvd pq)
      have hψ0 : (Classical.choose (hker_dvd pq)).1 = 0 := congrArg Subtype.val h0
      rw [hψ0, zero_mul] at hspec
      exact hspec
    have hsum0 : pq.1.1.1 * F + pq.1.2.1 * G = 0 := congrArg Subtype.val pq.2
    rw [hp0, zero_mul, zero_add] at hsum0
    have hq0 : pq.1.2.1 = 0 := (mul_eq_zero.mp hsum0).resolve_right hG0
    exact Subtype.ext (Prod.ext (Subtype.ext hp0) (Subtype.ext hq0))
  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤ Module.finrank L V6 :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hprod_fr : Module.finrank L (V9 × V8) = Module.finrank L V9 + Module.finrank L V8 :=
    Module.finrank_prod
  have hq_fr := Submodule.finrank_quotient_add_finrank I11
  have hle_I : Module.finrank L (LinearMap.range Φ) ≤ Module.finrank L I11 :=
    Submodule.finrank_mono hrange_le
  have h11 : Module.finrank L V11 = 364 := by rw [finrank_homogeneousSubmodule_fin4]; decide
  have h9 : Module.finrank L V9 = 220 := by rw [finrank_homogeneousSubmodule_fin4]; decide
  have h8 : Module.finrank L V8 = 165 := by rw [finrank_homogeneousSubmodule_fin4]; decide
  have h6 : Module.finrank L V6 = 84 := by rw [finrank_homogeneousSubmodule_fin4]; decide
  omega

/-- **DVR Special-Fiber Dimension-1 Criterion (`special_fiber_no_surface_factor_of_relPrime_deg23`):**
For a DVR `D` (`L = Frac(D)`, `κ = ResidueField D`), coprime homogeneous `F` (deg 2) and `G` (deg 3)
in `L[x]`, saturated closure `J_D = (F, G)_L ∩ D[x]`, and special fiber `I_0 = J_D mod ϖ ⊂ κ[x]`:
NO prime `P ∈ κ[x]` dividing a nonzero homogeneous deg-2 `F₀ ∈ I_0` can satisfy `I_0 ≤ (P)`! -/
theorem special_fiber_no_surface_factor_of_relPrime_deg23
    {D L : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Algebra D L] [IsFractionRing D L]
    {F G : MvPolynomial (Fin 4) L}
    (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 3) (_hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hrel : IsRelPrime F G)
    {F₀ : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D)}
    (hF₀_hom : F₀.IsHomogeneous 2) (hF₀_ne : F₀ ≠ 0)
    (P : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D))
    (hP_prime : Prime P) (hP_dvd : P ∣ F₀) :
    let I_L := Ideal.span ({F, G} : Set (MvPolynomial (Fin 4) L))
    let J_D := I_L.comap (MvPolynomial.map (algebraMap D L))
    let I_0 := Ideal.map (MvPolynomial.map (IsLocalRing.residue D)) J_D
    ¬ (I_0 ≤ Ideal.span ({P} : Set _)) := by
  classical
  intro I_L J_D I_0 hle
  let κ := IsLocalRing.ResidueField D
  let π := IsLocalRing.residue D
  let V11D := MvPolynomial.homogeneousSubmodule (Fin 4) D 11
  let V11L := MvPolynomial.homogeneousSubmodule (Fin 4) L 11
  let V11κ := MvPolynomial.homogeneousSubmodule (Fin 4) κ 11
  let N11 : Submodule D V11D := Submodule.comap V11D.subtype (J_D.restrictScalars D)
  let I11L : Submodule L V11L := Submodule.comap V11L.subtype (I_L.restrictScalars L)
  let I11κ : Submodule κ V11κ := Submodule.comap V11κ.subtype (I_0.restrictScalars κ)
  have hmkN : ∀ x : V11D, N11.mkQ x = 0 ↔ x ∈ N11 := fun x => by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hmkL : ∀ x : V11L, I11L.mkQ x = 0 ↔ x ∈ I11L := fun x => by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hmkκ : ∀ x : V11κ, I11κ.mkQ x = 0 ↔ x ∈ I11κ := fun x => by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  let M11 := V11D ⧸ N11
  have : Module.Finite D V11D := homogeneousSubmodule_fin4_finite D 11
  have : Module.Finite D M11 := Module.Finite.quotient D N11
  have : Module.IsTorsionFree D M11 := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro d m hdm
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective N11 m
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      rw [hmkN]
      change MvPolynomial.map (algebraMap D L) p.1 ∈ I_L
      have hd_mem : d • p ∈ N11 := (hmkN (d • p)).mp (by rwa [map_smul])
      have hL : algebraMap D L d • MvPolynomial.map (algebraMap D L) p.1 ∈ I_L := by
        have h1 : MvPolynomial.map (algebraMap D L) (d • p.1) ∈ I_L := hd_mem
        rwa [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul] at h1
      have hdL_ne : algebraMap D L d ≠ 0 :=
        fun h0 => hd0 (IsFractionRing.injective D L (h0.trans (map_zero _).symm))
      have hinv : (algebraMap D L d)⁻¹ • (algebraMap D L d • MvPolynomial.map (algebraMap D L) p.1) ∈ I_L :=
        Submodule.smul_mem (I_L.restrictScalars L) (algebraMap D L d)⁻¹ hL
      rwa [smul_smul, inv_mul_cancel₀ hdL_ne, one_smul] at hinv
  have : Module.Free D M11 := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex D M11
  let bM : Module.Basis ι D M11 := Module.Free.chooseBasis D M11
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype D M11
  -- Step 1: `Fintype.card ι ≤ finrank L (V11L ⧸ I11L) ≤ 63`
  let liftD : ι → V11D := fun i => Classical.choose (Submodule.mkQ_surjective N11 (bM i))
  have hliftD : ∀ i, N11.mkQ (liftD i) = bM i :=
    fun i => Classical.choose_spec (Submodule.mkQ_surjective N11 (bM i))
  let toL : ι → (V11L ⧸ I11L) := fun i =>
    I11L.mkQ ⟨MvPolynomial.map (algebraMap D L) (liftD i).1, (liftD i).2.map (algebraMap D L)⟩
  have hLI_toL : LinearIndependent L toL := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨s, hs⟩ : ∃ s : D, s ≠ 0 ∧ ∀ i : ι, ∃ d : D, algebraMap D L d = algebraMap D L s * c i := by
      have hex : ∀ i : ι, ∃ a : D × nonZeroDivisors D, c i * algebraMap D L a.2.1 = algebraMap D L a.1 :=
        fun i => IsLocalization.surj (nonZeroDivisors D) (c i)
      let den : ι → nonZeroDivisors D := fun i => (Classical.choose (hex i)).2
      let s : D := ∏ i : ι, (den i).1
      have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
      refine ⟨s, hs0, fun i => ?_⟩
      let num := (Classical.choose (hex i)).1
      let rest := ∏ j ∈ Finset.univ.erase i, (den j).1
      refine ⟨rest * num, ?_⟩
      have hspec : c i * algebraMap D L (den i).1 = algebraMap D L num := Classical.choose_spec (hex i)
      have hs_eq : s = rest * (den i).1 := by
        rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
      rw [hs_eq, map_mul, map_mul, mul_assoc, mul_comm (algebraMap D L (den i).1), hspec]
    let d : ι → D := fun i => Classical.choose (hs.2 i)
    have hd : ∀ i, algebraMap D L (d i) = algebraMap D L s * c i := fun i => Classical.choose_spec (hs.2 i)
    have hsumD_mem : ∑ i : ι, d i • liftD i ∈ N11 := by
      change MvPolynomial.map (algebraMap D L) (∑ i : ι, d i • liftD i).1 ∈ I_L
      have hsc := congrArg (fun x => algebraMap D L s • x) hc
      rw [smul_zero, Finset.smul_sum] at hsc
      have hmk : I11L.mkQ
          ⟨MvPolynomial.map (algebraMap D L) (∑ i : ι, d i • liftD i).1,
            (∑ i : ι, d i • liftD i).2.map (algebraMap D L)⟩ = 0 := by
        rw [← hsc]
        have heq : (⟨MvPolynomial.map (algebraMap D L) (∑ i : ι, d i • liftD i).1,
              (∑ i : ι, d i • liftD i).2.map (algebraMap D L)⟩ : V11L) =
            ∑ i : ι, (algebraMap D L s * c i) •
              ⟨MvPolynomial.map (algebraMap D L) (liftD i).1, (liftD i).2.map (algebraMap D L)⟩ := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, ← hd]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
        rw [heq, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, mul_smul]
      exact (hmkL _).mp hmk
    have hcomb0 : ∑ i : ι, d i • bM i = 0 := by
      have h1 : N11.mkQ (∑ i : ι, d i • liftD i) = 0 := (hmkN _).mpr hsumD_mem
      simpa only [map_sum, map_smul, hliftD] using h1
    have hd0 : ∀ i, d i = 0 := Fintype.linearIndependent_iff.mp bM.linearIndependent d hcomb0
    intro i
    have hsL : algebraMap D L s ≠ 0 :=
      fun h0 => hs.1 (IsFractionRing.injective D L (h0.trans (map_zero _).symm))
    have hci := hd i
    rw [hd0 i, map_zero] at hci
    exact (mul_eq_zero.mp hci.symm).resolve_left hsL
  have hcard_le_63 : Fintype.card ι ≤ 63 := by
    have : FiniteDimensional L V11L := homogeneousSubmodule_fin4_finite L 11
    have : FiniteDimensional L (V11L ⧸ I11L) := Module.Finite.quotient L I11L
    calc Fintype.card ι ≤ Module.finrank L (V11L ⧸ I11L) := hLI_toL.fintype_card_le_finrank
      _ ≤ 63 := finrank_quot_deg11_le_63 hF hG _hF0 hG0 hrel
  -- Step 2: `V11κ ⧸ I11κ` is spanned over `κ` by the `card ι` images of `liftD i`!
  let toκ : ι → (V11κ ⧸ I11κ) := fun i =>
    I11κ.mkQ ⟨MvPolynomial.map π (liftD i).1, (liftD i).2.map π⟩
  have hspan_κ : Submodule.span κ (Set.range toκ) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective I11κ q
    -- Lift `p : V11κ` to `pD : V11D` coefficient-by-coefficient!
    have hex_c : ∀ m : exp4Set 11, ∃ a : D, π a = p.1.coeff m.1 :=
      fun m => IsLocalRing.residue_surjective (p.1.coeff m.1)
    let pD : V11D := ⟨∑ m : exp4Set 11, MvPolynomial.monomial m.1 (Classical.choose (hex_c m)),
      MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
        MvPolynomial.isHomogeneous_monomial _ (exp4Set_degree_eq 11 m.2)⟩
    have hpD_map : MvPolynomial.map π pD.1 = p.1 := by
      ext e
      simp only [pD, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum]
      by_cases he : e ∈ exp4Set 11
      · rw [Finset.sum_eq_single ⟨e, he⟩]
        · simp [MvPolynomial.coeff_monomial, Classical.choose_spec (hex_c ⟨e, he⟩)]
        · intro m _ hm; simp [MvPolynomial.coeff_monomial, show m.1 ≠ e from fun h => hm (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · symm; by_contra hc; exact he (mem_exp4Set_of_weight_eq 11 (p.2 hc))
        · intro m _; simp [MvPolynomial.coeff_monomial, show m.1 ≠ e from fun h => he (h ▸ m.2)]
    let coeffs : ι → D := fun i => bM.repr (N11.mkQ pD) i
    let diffD : V11D := pD - ∑ i : ι, coeffs i • liftD i
    have hdiff_mem : diffD ∈ N11 := by
      rw [← hmkN]
      simp only [diffD, map_sub, map_sum, map_smul, hliftD, coeffs]
      rw [bM.sum_repr, sub_self]
    have hdiff_κ : I11κ.mkQ p = ∑ i : ι, π (coeffs i) • toκ i := by
      rw [← sub_eq_zero]
      have hsub_eq : I11κ.mkQ p - ∑ i : ι, π (coeffs i) • toκ i =
          I11κ.mkQ ⟨MvPolynomial.map π diffD.1, diffD.2.map π⟩ := by
        have h1 : (⟨MvPolynomial.map π diffD.1, diffD.2.map π⟩ : V11κ) =
            p - ∑ i : ι, π (coeffs i) • ⟨MvPolynomial.map π (liftD i).1, (liftD i).2.map π⟩ := by
          apply Subtype.ext
          simp only [diffD, Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul, map_sub, map_sum, hpD_map]
          refine congrArg (p.1 - ·) (Finset.sum_congr rfl fun i _ => ?_)
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
        rw [h1, map_sub, map_sum]
        refine congrArg (I11κ.mkQ p - ·) (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_smul]
      rw [hsub_eq, hmkκ]
      exact Ideal.mem_map_of_mem (MvPolynomial.map π) hdiff_mem
    rw [hdiff_κ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin_κ_le : Module.finrank κ (V11κ ⧸ I11κ) ≤ 63 := by
    have h1 := finrank_span_le_card (R := κ) (Set.range toκ)
    rw [hspan_κ, finrank_top] at h1
    have h2 : (Set.range toκ).toFinset.card ≤ Fintype.card ι := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := toκ)
    calc Module.finrank κ (V11κ ⧸ I11κ) ≤ (Set.range toκ).toFinset.card := by
          simpa [Set.toFinset_card] using h1
      _ ≤ Fintype.card ι := h2
      _ ≤ 63 := hcard_le_63
  -- Step 3: `I_0 ≤ (P)` forces `finrank κ (V11κ ⧸ I11κ) ≥ 78 > 63`!
  obtain ⟨dP, hdP1, hdP2, hPhom⟩ := isHomogeneous_of_dvd_homogeneous hF₀_ne hF₀_hom hP_prime.not_isUnit hP_dvd
  let Vrem := MvPolynomial.homogeneousSubmodule (Fin 4) κ (11 - dP)
  have : FiniteDimensional κ V11κ := homogeneousSubmodule_fin4_finite κ 11
  have : FiniteDimensional κ Vrem := homogeneousSubmodule_fin4_finite κ (11 - dP)
  have hI_le_P : ∀ f : I11κ, ∃ q : Vrem, f.1.1 = q.1 * P := by
    intro f
    have hmemP : f.1.1 ∈ Ideal.span ({P} : Set _) := hle f.2
    rw [Ideal.mem_span_singleton] at hmemP
    obtain ⟨q, hq⟩ := hmemP
    have hq' : f.1.1 = q * P := by rw [hq, mul_comm]
    have hqhom : q.IsHomogeneous (11 - dP) :=
      isHomogeneous_of_mul_eq_homogeneous hP_prime.ne_zero hPhom (hq' ▸ f.1.2) (by omega)
    exact ⟨⟨q, hqhom⟩, hq'⟩
  let θ : I11κ →ₗ[κ] Vrem :=
    { toFun := fun f => Classical.choose (hI_le_P f)
      map_add' := fun x y => by
        apply Subtype.ext; apply mul_right_cancel₀ hP_prime.ne_zero
        change (Classical.choose (hI_le_P (x + y))).1 * P =
          ((Classical.choose (hI_le_P x)).1 + (Classical.choose (hI_le_P y)).1) * P
        rw [add_mul, ← Classical.choose_spec (hI_le_P x), ← Classical.choose_spec (hI_le_P y)]
        exact (Classical.choose_spec (hI_le_P (x + y))).symm
      map_smul' := fun c x => by
        apply Subtype.ext; apply mul_right_cancel₀ hP_prime.ne_zero
        change (Classical.choose (hI_le_P (c • x))).1 * P = (c • (Classical.choose (hI_le_P x)).1) * P
        rw [smul_mul_assoc, ← Classical.choose_spec (hI_le_P x)]
        exact (Classical.choose_spec (hI_le_P (c • x))).symm }
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hspec := Classical.choose_spec (hI_le_P f)
    have hθ0 : (Classical.choose (hI_le_P f)).1 = 0 := congrArg Subtype.val hf
    rw [hθ0, zero_mul] at hspec
    exact Subtype.ext (Subtype.ext hspec)
  have hI_le : Module.finrank κ I11κ ≤ Module.finrank κ Vrem :=
    LinearMap.finrank_le_finrank_of_injective hθ_inj
  have hrem_le : Module.finrank κ Vrem ≤ 286 := by
    rw [finrank_homogeneousSubmodule_fin4]
    have hdP_cases : dP = 1 ∨ dP = 2 := by omega
    rcases hdP_cases with rfl | rfl <;> decide
  have h11κ : Module.finrank κ V11κ = 364 := by rw [finrank_homogeneousSubmodule_fin4]; decide
  have hqκ := Submodule.finrank_quotient_add_finrank I11κ
  omega

/-! ### Block 2: Completing Two Linearly Independent Linear Forms to `M ∈ GL₄(K)` -/

/-- Any two `K`-linearly independent homogeneous degree-1 forms `L₁, L₂ ∈ K[x₀, x₁, x₂, x₃]` can be
sent to `X 0, X 1` by a linear coordinate change `M ∈ GL₄(K)`. -/
theorem exists_gl4_map_lin_indep_to_X0_X1 {K : Type*} [Field K]
    {L₁ L₂ : MvPolynomial (Fin 4) K}
    (hL₁ : L₁.IsHomogeneous 1) (hL₂ : L₂.IsHomogeneous 1)
    (hInd : ∀ a b : K, a • L₁ + b • L₂ = 0 → a = 0 ∧ b = 0) :
    ∃ M : Matrix (Fin 4) (Fin 4) K, IsUnit M.det ∧
      linChangeHom M L₁ = MvPolynomial.X 0 ∧ linChangeHom M L₂ = MvPolynomial.X 1 := by
  classical
  have hlin_eq : ∀ (L : MvPolynomial (Fin 4) K), L.IsHomogeneous 1 →
      L = ∑ j : Fin 4, MvPolynomial.C (L.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
    intro L hL
    ext e
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases he : e ∈ exp4Set 1
    · have hsum := (mem_exp4Set_iff 1 e).mp he
      have hex : ∃ j : Fin 4, e = Finsupp.single j 1 := by
        have hcases : (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0) ∨
            (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0 ∧ e 3 = 0) ∨
            (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 0) ∨
            (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 1) := by omega
        rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
        · exact ⟨0, by ext i; fin_cases i <;> simp [h0, h1, h2, h3]⟩
        · exact ⟨1, by ext i; fin_cases i <;> simp [h0, h1, h2, h3]⟩
        · exact ⟨2, by ext i; fin_cases i <;> simp [h0, h1, h2, h3]⟩
        · exact ⟨3, by ext i; fin_cases i <;> simp [h0, h1, h2, h3]⟩
      obtain ⟨j, rfl⟩ := hex
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [show Finsupp.single k 1 ≠ Finsupp.single j 1 from fun h =>
          hk (by have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h; simp [hk] at this)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · by_contra hc; exact he (mem_exp4Set_of_weight_eq 1 (hL hc))
      · intro k _
        have hne : Finsupp.single k 1 ≠ e := fun h => he (h ▸ (mem_exp4Set_iff 1 _).mpr (by fin_cases k <;> simp))
        simp [hne]
  let v₀ : Fin 4 → K := fun j => L₁.coeff (Finsupp.single j 1)
  let v₁ : Fin 4 → K := fun j => L₂.coeff (Finsupp.single j 1)
  have hv_ind : LinearIndependent K ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : c 0 • L₁ + c 1 • L₂ = 0 := by
      rw [hlin_eq L₁ hL₁, hlin_eq L₂ hL₂]
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hc j
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply] at hj
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
        ← add_mul, ← map_mul, ← map_mul, ← map_add]
      change MvPolynomial.C (c 0 * v₀ j + c 1 * v₁ j) * MvPolynomial.X j = 0
      rw [hj, map_zero, zero_mul]
    have ⟨h0, h1⟩ := hInd (c 0) (c 1) hcomb
    intro i; fin_cases i <;> assumption
  have hv_inj : Function.Injective (![v₀, v₁] : Fin 2 → (Fin 4 → K)) := hv_ind.injective
  have hv01_ne : v₀ ≠ v₁ := fun h => by
    have := hv_inj (show (![v₀, v₁] : Fin 2 → _) 0 = ![v₀, v₁] 1 from h)
    exact Fin.zero_ne_one this
  have hsub_li : LinearIndepOn K id (Set.range (![v₀, v₁] : Fin 2 → (Fin 4 → K))) := by
    have hfun : (Subtype.val : Set.range (![v₀, v₁] : Fin 2 → (Fin 4 → K)) → (Fin 4 → K)) =
        ![v₀, v₁] ∘ (Equiv.ofInjective (![v₀, v₁] : Fin 2 → (Fin 4 → K)) hv_inj).symm := by
      funext ⟨x, hx⟩
      exact (congrArg Subtype.val ((Equiv.ofInjective (![v₀, v₁] : Fin 2 → (Fin 4 → K)) hv_inj).apply_symm_apply ⟨x, hx⟩)).symm
    change LinearIndependent K (Subtype.val : Set.range (![v₀, v₁] : Fin 2 → (Fin 4 → K)) → (Fin 4 → K))
    rw [hfun]
    exact hv_ind.comp _ (Equiv.injective _)
  let s := hsub_li.extend (Set.subset_univ _)
  have hs_sub : Set.range (![v₀, v₁] : Fin 2 → (Fin 4 → K)) ⊆ s := hsub_li.subset_extend _
  let bS : Module.Basis s K (Fin 4 → K) := Module.Basis.extend hsub_li
  have : Fintype s := Set.Finite.fintype (Finite.of_fintype s)
  have hcard_s : Fintype.card s = 4 := by
    have h1 := Module.finrank_eq_card_basis bS
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let rest : Finset s := Finset.univ.filter fun x => x.1 ≠ v₀ ∧ x.1 ≠ v₁
  have hcard_rest : rest.card = 2 := by
    have hv0s : v₀ ∈ s := hs_sub ⟨0, rfl⟩
    have hv1s : v₁ ∈ s := hs_sub ⟨1, rfl⟩
    have hpair : (Finset.univ : Finset s) = rest ∪ {⟨v₀, hv0s⟩, ⟨v₁, hv1s⟩} := by
      ext x; simp only [rest, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_and, true_iff]
      tauto
    have hdisj : Disjoint rest {⟨v₀, hv0s⟩, ⟨v₁, hv1s⟩} := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hx2
      rcases hx2 with h | h <;> tauto
    have hcard_p : ({⟨v₀, hv0s⟩, ⟨v₁, hv1s⟩} : Finset s).card = 2 :=
      Finset.card_pair (fun h => hv01_ne (congrArg Subtype.val h))
    have htot := congrArg Finset.card hpair
    rw [Finset.card_univ, hcard_s, Finset.card_union_of_disjoint hdisj, hcard_p] at htot
    omega
  let eRest : Fin 2 ≃ rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_rest])).symm
  let v : Fin 4 → (Fin 4 → K) := ![v₀, v₁, (eRest 0).1.1, (eRest 1).1.1]
  have hv_all_li : LinearIndependent K v := by
    have hv0s : v₀ ∈ s := hs_sub ⟨0, rfl⟩
    have hv1s : v₁ ∈ s := hs_sub ⟨1, rfl⟩
    let idx : Fin 4 → s := ![⟨v₀, hv0s⟩, ⟨v₁, hv1s⟩, (eRest 0).1, (eRest 1).1]
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      have h0 : (eRest 0).1.1 ≠ v₀ ∧ (eRest 0).1.1 ≠ v₁ := (Finset.mem_filter.mp (eRest 0).2).2
      have h1 : (eRest 1).1.1 ≠ v₀ ∧ (eRest 1).1.1 ≠ v₁ := (Finset.mem_filter.mp (eRest 1).2).2
      have h01 : (eRest 0).1 ≠ (eRest 1).1 := fun h => Fin.zero_ne_one (eRest.injective (Subtype.ext h))
      fin_cases a <;> fin_cases b <;> dsimp [idx] at hab ⊢
      all_goals try exact (hv01_ne (congrArg Subtype.val hab)).elim
      all_goals try exact (hv01_ne (congrArg Subtype.val hab).symm).elim
      all_goals try exact (h0.1 (congrArg Subtype.val hab).symm).elim
      all_goals try exact (h0.1 (congrArg Subtype.val hab)).elim
      all_goals try exact (h0.2 (congrArg Subtype.val hab).symm).elim
      all_goals try exact (h0.2 (congrArg Subtype.val hab)).elim
      all_goals try exact (h1.1 (congrArg Subtype.val hab).symm).elim
      all_goals try exact (h1.1 (congrArg Subtype.val hab)).elim
      all_goals try exact (h1.2 (congrArg Subtype.val hab).symm).elim
      all_goals try exact (h1.2 (congrArg Subtype.val hab)).elim
      all_goals try exact (h01 hab).elim
      all_goals try exact (h01 hab.symm).elim
    have hveq : v = bS ∘ idx := by
      funext i; fin_cases i
      all_goals
        change _ = (Module.Basis.extend hsub_li) _
        rw [Module.Basis.extend_apply_self]
        rfl
    rw [hveq]
    exact (bS.linearIndependent).comp idx hidx_inj
  let P : Matrix (Fin 4) (Fin 4) K := Matrix.of v
  have hP_unit : IsUnit P.det := by
    have hdet_ne : P.det ≠ 0 := by
      rw [← Matrix.det_transpose]
      have hcol : LinearIndependent K (fun i => (Matrix.transpose P).col i) := hv_all_li
      intro h0
      obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hcomb : ∑ i : Fin 4, w i • (Matrix.transpose P).col i = 0 := by
        ext j
        have hj := congrFun hw0 j
        rw [Matrix.mulVec, dotProduct] at hj
        simp only [Matrix.transpose_apply, Pi.zero_apply] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Matrix.transpose_apply, Pi.zero_apply]
        rw [← hj]
        refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      have hwz := Fintype.linearIndependent_iff.mp hcol w hcomb
      exact hw_ne (funext hwz)
    exact isUnit_iff_ne_zero.mpr hdet_ne
  let M : Matrix (Fin 4) (Fin 4) K := P⁻¹
  have hPM : P * M = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hM_unit : IsUnit M.det := by
    have h1 := congrArg Matrix.det hPM
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at h1
    exact isUnit_iff_exists_inv.mpr ⟨P.det, h1⟩
  refine ⟨M, hM_unit, ?_, ?_⟩
  · rw [hlin_eq L₁ hL₁, map_sum]
    have hcalc : ∑ j : Fin 4, (linChangeHom M) (MvPolynomial.C (v₀ j) * MvPolynomial.X j) =
        ∑ k : Fin 4, MvPolynomial.C ((P * M) 0 k) * MvPolynomial.X k := by
      simp only [map_mul, linChangeHom_C, linChangeHom_X, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change MvPolynomial.C (v₀ j) * (MvPolynomial.C (M j k) * MvPolynomial.X k) =
        MvPolynomial.C (v₀ j * M j k) * MvPolynomial.X k
      rw [← mul_assoc, map_mul]
    rw [hcalc, hPM, Finset.sum_eq_single (0 : Fin 4)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [hlin_eq L₂ hL₂, map_sum]
    have hcalc : ∑ j : Fin 4, (linChangeHom M) (MvPolynomial.C (v₁ j) * MvPolynomial.X j) =
        ∑ k : Fin 4, MvPolynomial.C ((P * M) 1 k) * MvPolynomial.X k := by
      simp only [map_mul, linChangeHom_C, linChangeHom_X, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change MvPolynomial.C (v₁ j) * (MvPolynomial.C (M j k) * MvPolynomial.X k) =
        MvPolynomial.C (v₁ j * M j k) * MvPolynomial.X k
      rw [← mul_assoc, map_mul]
    rw [hcalc, hPM, Finset.sum_eq_single (1 : Fin 4)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Block 3: Nakayama Degree-`4N` Lift & Homogeneous Monic Elimination Polynomials `H₂, H₃ ∈ J'_D` -/

/-- **Nakayama Lift on a DVR (`nakayama_deg_4N_lift`):**
If `J_D ⊂ D[y]` is a homogeneous ideal over a local Noetherian ring `D` (`κ = ResidueField D`)
whose mod-`m` image `I_0` satisfies `∀ j, ∃ N, Y_j^N ∈ (Y_0, Y_1) + I_0`, then there exists `d₀ ≥ 1`
such that EVERY homogeneous polynomial `f ∈ D[y]_{d₀}` lies in `(Y_0, Y_1) D[y]_{d₀ - 1} + J_D`! -/
theorem nakayama_deg_4N_lift
    {D : Type*} [CommRing D] [IsLocalRing D]
    (J_D : Ideal (MvPolynomial (Fin 4) D))
    (hJ_hom : ∀ g ∈ J_D, ∀ d : ℕ, MvPolynomial.homogeneousComponent d g ∈ J_D)
    (hIrr : ∀ j : Fin 4, ∃ N : ℕ,
      (MvPolynomial.X j : MvPolynomial (Fin 4) (IsLocalRing.ResidueField D)) ^ N ∈
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _) ⊔
          Ideal.map (MvPolynomial.map (IsLocalRing.residue D)) J_D) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d₀ →
      ∃ p q : MvPolynomial (Fin 4) D,
        p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
        f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J_D := by
  classical
  let κ := IsLocalRing.ResidueField D
  let π := IsLocalRing.residue D
  let I_0 := Ideal.map (MvPolynomial.map π) J_D
  let N : ℕ := (Finset.univ.sup fun j : Fin 4 => Classical.choose (hIrr j)) + 1
  let d₀ : ℕ := 4 * N
  have hd₀_pos : 1 ≤ d₀ := by omega
  have hXN : ∀ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) κ) ^ N ∈
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _) ⊔ I_0 := fun j => by
    have hNj := Classical.choose_spec (hIrr j)
    have hle : Classical.choose (hIrr j) ≤ N :=
      Nat.le_succ_of_le (Finset.le_sup (f := fun k => Classical.choose (hIrr k)) (Finset.mem_univ j))
    rw [show N = Classical.choose (hIrr j) + (N - Classical.choose (hIrr j)) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ hNj
  let Vd := MvPolynomial.homogeneousSubmodule (Fin 4) D d₀
  let Jd : Submodule D Vd := Submodule.comap Vd.subtype (J_D.restrictScalars D)
  have hmkJ : ∀ x : Vd, Jd.mkQ x = 0 ↔ x ∈ Jd := fun x => by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  let Md := Vd ⧸ Jd
  let Nsub : Submodule D Md :=
    Submodule.map Jd.mkQ
      (Submodule.span D {f : Vd | ∃ p q : MvPolynomial (Fin 4) D,
        p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
        f.1 = MvPolynomial.X 0 * p + MvPolynomial.X 1 * q})
  have hMd_fg : (⊤ : Submodule D Md).FG := by
    have : Module.Finite D Vd := homogeneousSubmodule_fin4_finite D d₀
    have : Module.Finite D Md := Module.Finite.quotient D Jd
    exact Module.Finite.fg_top
  -- Show `⊤ ≤ Nsub ⊔ (maximalIdeal D) • ⊤` by checking basis monomials of degree `d₀ = 4N`!
  have hsup : (⊤ : Submodule D Md) ≤ Nsub ⊔ IsLocalRing.maximalIdeal D • (⊤ : Submodule D Md) := by
    have hspan_top : (⊤ : Submodule D Md) = Submodule.span D (Set.range fun m : exp4Set d₀ =>
        Jd.mkQ (homogeneousBasis_fin4 D d₀ m)) := by
      symm; rw [eq_top_iff]; intro x _
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective Jd x
      have hrep := (homogeneousBasis_fin4 D d₀).sum_repr f
      rw [← hrep, map_sum]
      exact Submodule.sum_mem _ fun m _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    conv_lhs => rw [hspan_top]
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    -- Basis vector `monomial m 1` has some `j` with `m j ≥ N`!
    have hm_sum := (mem_exp4Set_iff d₀ m.1).mp m.2
    have hex_j : ∃ j : Fin 4, N ≤ m.1 j := by
      by_contra hall; push Not at hall
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3; omega
    obtain ⟨j, hjN⟩ := hex_j
    let e_rem : Fin 4 →₀ ℕ := m.1 - Finsupp.single j N
    have he_add : e_rem + Finsupp.single j N = m.1 := by
      ext i
      simp only [Finsupp.coe_add, Pi.add_apply, e_rem, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
      by_cases hi : j = i
      · subst hi; simp only [↓reduceIte]; omega
      · simp [hi]
    have hmon_split : MvPolynomial.monomial m.1 (1 : κ) =
        MvPolynomial.monomial e_rem 1 * (MvPolynomial.X j : MvPolynomial (Fin 4) κ) ^ N := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one, he_add]
    have hm_in_sup : MvPolynomial.monomial m.1 (1 : κ) ∈
        Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _) ⊔ I_0 := by
      rw [hmon_split]; exact Ideal.mul_mem_left _ _ (hXN j)
    rw [Submodule.mem_sup] at hm_in_sup
    obtain ⟨u, hu, v, hv, huv⟩ := hm_in_sup
    -- Take degree-`d₀` homogeneous components of `u` and `v`!
    have hu_eq : ∃ p₀ q₀ : MvPolynomial (Fin 4) κ,
        p₀.IsHomogeneous (d₀ - 1) ∧ q₀.IsHomogeneous (d₀ - 1) ∧
        MvPolynomial.homogeneousComponent d₀ u = MvPolynomial.X 0 * p₀ + MvPolynomial.X 1 * q₀ := by
      rw [Ideal.mem_span_pair] at hu
      obtain ⟨a, b, hab⟩ := hu
      refine ⟨MvPolynomial.homogeneousComponent (d₀ - 1) a,
        MvPolynomial.homogeneousComponent (d₀ - 1) b,
        MvPolynomial.homogeneousComponent_isHomogeneous _ _,
        MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
      have hX_mul : ∀ (k : Fin 4) (r : MvPolynomial (Fin 4) κ),
          MvPolynomial.homogeneousComponent d₀ (r * MvPolynomial.X k) =
            MvPolynomial.X k * MvPolynomial.homogeneousComponent (d₀ - 1) r := by
        intro k r; ext e
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul_X',
          mul_comm (MvPolynomial.X k), MvPolynomial.coeff_mul_X']
        let e' : Fin 4 →₀ ℕ := e - Finsupp.single k 1
        have hdeg_succ : k ∈ e.support → Finsupp.degree e' + 1 = Finsupp.degree e := by
          intro hk_supp
          have hk1 : 1 ≤ e k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk_supp)
          have hsub_add : e' + Finsupp.single k 1 = e := by
            ext i
            simp only [Finsupp.coe_add, Pi.add_apply, e', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
            by_cases hi : k = i
            · subst hi; simp only [↓reduceIte]; omega
            · simp [hi]
          rw [← hsub_add, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          have hadd_sum : ∑ i : Fin 4, ((e' + Finsupp.single k 1 : Fin 4 →₀ ℕ) i) = (∑ i : Fin 4, e' i) + 1 := by
            simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact hadd_sum.symm
        split_ifs with h1 h2 h3
        · rw [MvPolynomial.coeff_homogeneousComponent]
          have hsub : Finsupp.degree e' = d₀ - 1 := by
            have := hdeg_succ h2; omega
          change r.coeff e' = if Finsupp.degree e' = d₀ - 1 then r.coeff e' else 0
          simp only [hsub, ↓reduceIte]
        · rfl
        · rw [MvPolynomial.coeff_homogeneousComponent]
          change 0 = if Finsupp.degree e' = d₀ - 1 then r.coeff e' else 0
          split_ifs with hdeg_sub
          · exfalso; apply h1
            have := hdeg_succ h3; omega
          · rfl
        · rfl
      rw [← hab, map_add, hX_mul 0 a, hX_mul 1 b]
    obtain ⟨p₀, q₀, hp₀, hq₀, hu_comp⟩ := hu_eq
    -- Lift `p₀, q₀` to homogeneous `pD, qD` over `D`, and lift `v ∈ I_0` to `vD ∈ J_D`!
    have hlift_hom : ∀ (k : ℕ) (g : MvPolynomial (Fin 4) κ), g.IsHomogeneous k →
        ∃ gD : MvPolynomial (Fin 4) D, gD.IsHomogeneous k ∧ MvPolynomial.map π gD = g := by
      intro k g hg
      have hex : ∀ e : exp4Set k, ∃ a : D, π a = g.coeff e.1 := fun e => IsLocalRing.residue_surjective _
      refine ⟨∑ e : exp4Set k, MvPolynomial.monomial e.1 (Classical.choose (hex e)),
        MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ =>
          MvPolynomial.isHomogeneous_monomial _ (exp4Set_degree_eq k e.2), ?_⟩
      ext e; simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum]
      by_cases he : e ∈ exp4Set k
      · rw [Finset.sum_eq_single ⟨e, he⟩]
        · simp [MvPolynomial.coeff_monomial, Classical.choose_spec (hex ⟨e, he⟩)]
        · intro e' _ hne; simp [MvPolynomial.coeff_monomial, show e'.1 ≠ e from fun h => hne (Subtype.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · symm; by_contra hc; exact he (mem_exp4Set_of_weight_eq k (hg hc))
        · intro e' _; simp [MvPolynomial.coeff_monomial, show e'.1 ≠ e from fun h => he (h ▸ e'.2)]
    obtain ⟨pD, hpD, hpD_map⟩ := hlift_hom (d₀ - 1) p₀ hp₀
    obtain ⟨qD, hqD, hqD_map⟩ := hlift_hom (d₀ - 1) q₀ hq₀
    have hv_lift : ∃ vD : MvPolynomial (Fin 4) D, vD ∈ J_D ∧ vD.IsHomogeneous d₀ ∧
        MvPolynomial.map π vD = MvPolynomial.homogeneousComponent d₀ v := by
      have hsurj : Function.Surjective (MvPolynomial.map π : MvPolynomial (Fin 4) D →+* MvPolynomial (Fin 4) κ) :=
        MvPolynomial.map_surjective π IsLocalRing.residue_surjective
      have hv_in : ∃ w ∈ J_D, MvPolynomial.map π w = v := by
        refine Submodule.span_induction ?_ ⟨0, J_D.zero_mem, map_zero _⟩
          (fun _ _ _ _ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ => ⟨w₁ + w₂, J_D.add_mem hw₁ hw₂, by rw [map_add, h1, h2]⟩)
          (fun r _ _ ⟨w, hw, h1⟩ => ?_) hv
        · rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
        · obtain ⟨rD, rfl⟩ := hsurj r
          exact ⟨rD * w, J_D.mul_mem_left rD hw, by rw [smul_eq_mul, map_mul, h1]⟩
      obtain ⟨w, hw, hw_map⟩ := hv_in
      refine ⟨MvPolynomial.homogeneousComponent d₀ w, hJ_hom w hw d₀,
        MvPolynomial.homogeneousComponent_isHomogeneous d₀ w, ?_⟩
      ext e
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs
      · rw [← MvPolynomial.coeff_map, hw_map]
      · exact map_zero π
    obtain ⟨vD, hvD_mem, hvD_hom, hvD_map⟩ := hv_lift
    let basisM : Vd := homogeneousBasis_fin4 D d₀ m
    have hbasisM_val : basisM.1 = MvPolynomial.monomial m.1 1 := by
      ext e
      change (∑ m' : exp4Set d₀, MvPolynomial.monomial m'.1 ((Finsupp.single m (1 : D)) m')).coeff e = _
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [Finsupp.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hfN_hom0 : (MvPolynomial.X 0 * pD).IsHomogeneous d₀ := by
      have h := (MvPolynomial.isHomogeneous_X D 0).mul hpD
      rwa [show 1 + (d₀ - 1) = d₀ by omega] at h
    have hfN_hom1 : (MvPolynomial.X 1 * qD).IsHomogeneous d₀ := by
      have h := (MvPolynomial.isHomogeneous_X D 1).mul hqD
      rwa [show 1 + (d₀ - 1) = d₀ by omega] at h
    let fN : Vd := ⟨MvPolynomial.X 0 * pD + MvPolynomial.X 1 * qD, hfN_hom0.add hfN_hom1⟩
    let rem : Vd := basisM - fN - ⟨vD, hvD_hom⟩
    have hrem_zero_mod : MvPolynomial.map π rem.1 = 0 := by
      have hm_comp : MvPolynomial.homogeneousComponent d₀ (MvPolynomial.monomial m.1 (1 : κ)) =
          MvPolynomial.monomial m.1 1 :=
        homogeneousComponent_eq_self_of_isHomogeneous (MvPolynomial.isHomogeneous_monomial 1 (exp4Set_degree_eq d₀ m.2))
      have huv_comp := congrArg (MvPolynomial.homogeneousComponent d₀) huv
      rw [map_add, hm_comp, hu_comp] at huv_comp
      simp only [rem, Submodule.coe_sub, fN, hbasisM_val, map_sub, map_add, map_mul,
        MvPolynomial.map_monomial, map_one, MvPolynomial.map_X, hpD_map, hqD_map, hvD_map]
      rw [← huv_comp]; ring
    have hrem_in_m : Jd.mkQ rem ∈ IsLocalRing.maximalIdeal D • (⊤ : Submodule D Md) := by
      have hrep := (homogeneousBasis_fin4 D d₀).sum_repr rem
      rw [← hrep, map_sum]
      refine Submodule.sum_mem _ fun m' _ => ?_
      rw [map_smul]
      have hcm : (homogeneousBasis_fin4 D d₀).repr rem m' ∈ IsLocalRing.maximalIdeal D := by
        rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
        have hc0 := congrArg (fun p : MvPolynomial (Fin 4) κ => p.coeff m'.1) hrem_zero_mod
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hc0
        exact hc0
      exact Submodule.smul_mem_smul hcm Submodule.mem_top
    have hfN_in : Jd.mkQ fN ∈ Nsub :=
      ⟨fN, Submodule.subset_span ⟨pD, qD, hpD, hqD, rfl⟩, rfl⟩
    have hsplit_mk : Jd.mkQ basisM = Jd.mkQ fN + Jd.mkQ rem := by
      have hsub : basisM - (fN + rem) = ⟨vD, hvD_hom⟩ := by
        apply Subtype.ext; simp [rem, sub_eq_add_neg]; abel
      rw [← sub_eq_zero, ← map_add, ← map_sub, hmkJ, hsub]
      exact hvD_mem
    change Jd.mkQ basisM ∈ Nsub ⊔ IsLocalRing.maximalIdeal D • (⊤ : Submodule D Md)
    rw [hsplit_mk]
    exact Submodule.add_mem_sup hfN_in hrem_in_m
  -- Apply Nakayama (`Submodule.le_of_le_smul_of_le_jacobson`):
  have hjac : IsLocalRing.maximalIdeal D ≤ Ideal.jacobson (⊥ : Ideal D) :=
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have htop_le : (⊤ : Submodule D Md) ≤ Nsub :=
    Submodule.le_of_le_smul_of_le_jacobson_bot hMd_fg hjac hsup
  refine ⟨d₀, hd₀_pos, fun f hf => ?_⟩
  have hmem : Jd.mkQ ⟨f, hf⟩ ∈ Nsub := htop_le Submodule.mem_top
  rcases hmem with ⟨g, hg, hgf⟩
  have hsub_mem : (⟨f, hf⟩ : Vd) - g ∈ Jd := by
    rw [← hmkJ, map_sub, hgf, sub_self]
  have hg_rep : ∃ p q : MvPolynomial (Fin 4) D,
      p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
      g.1 = MvPolynomial.X 0 * p + MvPolynomial.X 1 * q := by
    refine Submodule.span_induction ?_ ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _,
      MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
      (fun _ _ _ _ ⟨p₁, q₁, hp₁, hq₁, h1⟩ ⟨p₂, q₂, hp₂, hq₂, h2⟩ =>
        ⟨p₁ + p₂, q₁ + q₂, hp₁.add hp₂, hq₁.add hq₂, by simp [h1, h2]; ring⟩)
      (fun r _ _ ⟨p, q, hp, hq, h1⟩ =>
        ⟨r • p, r • q, by rw [MvPolynomial.smul_eq_C_mul]; simpa using (MvPolynomial.isHomogeneous_C _ r).mul hp,
          by rw [MvPolynomial.smul_eq_C_mul]; simpa using (MvPolynomial.isHomogeneous_C _ r).mul hq,
          by simp [h1, smul_add]⟩) hg
    rintro x ⟨p, q, hp, hq, h1⟩; exact ⟨p, q, hp, hq, h1⟩
  obtain ⟨p, q, hp, hq, hg_eq⟩ := hg_rep
  exact ⟨p, q, hp, hq, by rw [← hg_eq]; exact hsub_mem⟩

theorem homog_monic_H2_of_nakayama {D : Type*} [CommRing D]
    (J_D : Ideal (MvPolynomial (Fin 4) D)) {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hNak : ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d₀ →
      ∃ p q : MvPolynomial (Fin 4) D,
        p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
        f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J_D) :
    ∃ H₂ : MvPolynomial (Fin 4) D,
      H₂ ∈ J_D ∧ H₂.IsHomogeneous (pairSetLt d₀).card ∧
      (∀ e ∈ H₂.support, e 3 = 0) ∧
      H₂.coeff (Finsupp.single 2 (pairSetLt d₀).card) = 1 := by
  classical
  let S := pairSetLt d₀
  let m : ℕ := S.card
  let pdeg : S → ℕ := fun p => p.1.1 + p.1.2
  have hpdeg_lt : ∀ p : S, pdeg p < d₀ := fun p => mem_pairSetLt_iff.mp p.2
  let v : S → MvPolynomial (Fin 4) D := fun p => MvPolynomial.X 2 ^ p.1.1 * MvPolynomial.X 3 ^ p.1.2
  have hex_top : ∀ p : S, pdeg p + 1 = d₀ →
      ∃ g : MvPolynomial (Fin 4) D, g.IsHomogeneous d₀ ∧
        (∀ e ∈ g.support, 1 ≤ e 0 + e 1) ∧ MvPolynomial.X 2 * v p - g ∈ J_D := by
    intro p hp
    have hfp_hom : (MvPolynomial.X 2 * v p).IsHomogeneous d₀ := by
      have h1 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) D).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X D 2
      have h2 : (MvPolynomial.X 2 ^ p.1.1 : MvPolynomial (Fin 4) D).IsHomogeneous p.1.1 := by
        simpa using h1.pow p.1.1
      have h3 : (MvPolynomial.X 3 ^ p.1.2 : MvPolynomial (Fin 4) D).IsHomogeneous p.1.2 := by
        simpa using (MvPolynomial.isHomogeneous_X D 3).pow p.1.2
      have hmul := h1.mul (h2.mul h3)
      rwa [show 1 + (p.1.1 + p.1.2) = d₀ by dsimp [pdeg] at hp; omega] at hmul
    obtain ⟨a, b, ha, hb, hmem⟩ := hNak (MvPolynomial.X 2 * v p) hfp_hom
    have h0h : (MvPolynomial.X 0 * a).IsHomogeneous d₀ := by
      have h := (MvPolynomial.isHomogeneous_X D 0).mul ha
      rwa [show 1 + (d₀ - 1) = d₀ by omega] at h
    have h1h : (MvPolynomial.X 1 * b).IsHomogeneous d₀ := by
      have h := (MvPolynomial.isHomogeneous_X D 1).mul hb
      rwa [show 1 + (d₀ - 1) = d₀ by omega] at h
    refine ⟨MvPolynomial.X 0 * a + MvPolynomial.X 1 * b, h0h.add h1h, fun e he => ?_, hmem⟩
    by_contra h0
    have he0 : e 0 = 0 := by omega
    have he1 : e 1 = 0 := by omega
    have hc : (MvPolynomial.X 0 * a + MvPolynomial.X 1 * b).coeff e = 0 := by
      have hadd : (MvPolynomial.X 0 * a + MvPolynomial.X 1 * b).coeff e =
          (a * MvPolynomial.X 0).coeff e + (b * MvPolynomial.X 1).coeff e := by
        rw [mul_comm (MvPolynomial.X 0) a, mul_comm (MvPolynomial.X 1) b]
        exact MvPolynomial.coeff_add e _ _
      rw [hadd, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
      have hn0 : (0 : Fin 4) ∉ e.support := by rw [Finsupp.notMem_support_iff]; exact he0
      have hn1 : (1 : Fin 4) ∉ e.support := by rw [Finsupp.notMem_support_iff]; exact he1
      simp [hn0, hn1]
    exact MvPolynomial.mem_support_iff.mp he hc
  let gTop : ∀ p : S, pdeg p + 1 = d₀ → MvPolynomial (Fin 4) D := fun p hp => Classical.choose (hex_top p hp)
  have hgTop_hom : ∀ p hp, (gTop p hp).IsHomogeneous d₀ := fun p hp => (Classical.choose_spec (hex_top p hp)).1
  have hgTop_pos : ∀ p hp, ∀ e ∈ (gTop p hp).support, 1 ≤ e 0 + e 1 :=
    fun p hp => (Classical.choose_spec (hex_top p hp)).2.1
  have hgTop_mem : ∀ p hp, MvPolynomial.X 2 * v p - gTop p hp ∈ J_D :=
    fun p hp => (Classical.choose_spec (hex_top p hp)).2.2
  let cTop : ∀ (p : S), pdeg p + 1 = d₀ → S → MvPolynomial (Fin 4) D := fun p hp q =>
    ∑ e ∈ (gTop p hp).support.filter (fun e => e 2 = q.1.1 ∧ e 3 = q.1.2),
      MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) ((gTop p hp).coeff e)
  have hcTop_hom : ∀ p hp q, (cTop p hp q).IsHomogeneous (d₀ - pdeg q) := by
    intro p hp q
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
    have he_supp : e ∈ (gTop p hp).support := (Finset.mem_filter.mp he).1
    have he23 : e 2 = q.1.1 ∧ e 3 = q.1.2 := (Finset.mem_filter.mp he).2
    have hwt := hgTop_hom p hp (MvPolynomial.mem_support_iff.mp he_supp)
    have hsum_e : e 0 + e 1 + e 2 + e 3 = d₀ :=
      (mem_exp4Set_iff d₀ e).mp (mem_exp4Set_of_weight_eq d₀ hwt)
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    let e01 : Fin 4 →₀ ℕ := Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single (1 : Fin 4) (e 1)
    have hsum01 : e01 0 + e01 1 + e01 2 + e01 3 = e 0 + e 1 := by
      simp [e01]
    have hdeg_e01 : e01.degree = e 0 + e 1 := exp4Set_degree_eq _ ((mem_exp4Set_iff _ e01).mpr hsum01)
    change e01.degree = d₀ - pdeg q
    rw [hdeg_e01]; dsimp only [pdeg]; omega
  have hcTop_sum : ∀ p hp, ∑ q : S, cTop p hp q * v q = gTop p hp := by
    intro p hp
    have hterm : ∀ q : S, cTop p hp q * v q =
        ∑ e ∈ (gTop p hp).support.filter (fun e => e 2 = q.1.1 ∧ e 3 = q.1.2),
          MvPolynomial.monomial e ((gTop p hp).coeff e) := by
      intro q
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      have he23 : e 2 = q.1.1 ∧ e 3 = q.1.2 := (Finset.mem_filter.mp he).2
      have hvq : v q = MvPolynomial.monomial (Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3)) (1 : D) := by
        simp only [v, ← he23.1, ← he23.2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      rw [hvq, MvPolynomial.monomial_mul, mul_one]
      refine congrArg (fun x => MvPolynomial.monomial x ((gTop p hp).coeff e)) ?_
      ext i; fin_cases i <;> simp
    simp_rw [hterm]
    conv_rhs => rw [(gTop p hp).as_sum]
    have hpart : ∀ e ∈ (gTop p hp).support, (e 2, e 3) ∈ S := by
      intro e he
      have hwt := hgTop_hom p hp (MvPolynomial.mem_support_iff.mp he)
      have hsum_e := (mem_exp4Set_iff d₀ e).mp (mem_exp4Set_of_weight_eq d₀ hwt)
      have hpos := hgTop_pos p hp e he
      exact mem_pairSetLt_iff.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to (s := (gTop p hp).support) (t := S)
      (g := fun e => (e 2, e 3)) hpart]
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e; simp [Prod.ext_iff]
  let nextPair : ∀ p : S, pdeg p + 1 < d₀ → S := fun p hlt =>
    ⟨(p.1.1 + 1, p.1.2), mem_pairSetLt_iff.mpr (by dsimp [pdeg] at hlt; omega)⟩
  let M₂ : Matrix S S (MvPolynomial (Fin 4) D) := fun p q =>
    if hlt : pdeg p + 1 < d₀ then
      (if q = p then MvPolynomial.X 2 else 0) - (if q = nextPair p hlt then 1 else 0)
    else
      (if q = p then MvPolynomial.X 2 else 0) - cTop p (by have := hpdeg_lt p; omega) q
  let ev012 : MvPolynomial (Fin 4) D →ₐ[D] MvPolynomial (Fin 4) D :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
  let ev002 : MvPolynomial (Fin 4) D →ₐ[D] MvPolynomial (Fin 4) D :=
    MvPolynomial.aeval ![0, 0, MvPolynomial.X 2, 0]
  have hev012_cTop : ∀ p hp q, ev012 (cTop p hp q) = cTop p hp q := by
    intro p hp q
    simp only [cTop, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
      vec4_0, vec4_1, vec4_2, vec4_3]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, pow_zero, mul_one,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial]
  have hev002_cTop : ∀ p hp q, ev002 (cTop p hp q) = 0 := by
    intro p hp q
    simp only [cTop, map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have he_supp : e ∈ (gTop p hp).support := (Finset.mem_filter.mp he).1
    have hpos := hgTop_pos p hp e he_supp
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
      vec4_0, vec4_1, vec4_2, vec4_3]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add]
    by_cases h0 : e 0 = 0
    · have h1 : e 1 ≠ 0 := by omega
      rw [zero_pow h1]; ring
    · rw [zero_pow h0]; ring
  have hM2_v : ∀ p : S, ∑ q : S, M₂ p q * v q ∈ J_D := by
    intro p
    by_cases hlt : pdeg p + 1 < d₀
    · have hsum : ∑ q : S, M₂ p q * v q = MvPolynomial.X 2 * v p - v (nextPair p hlt) := by
        simp only [M₂, hlt, ↓reduceDIte, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      have h0 : MvPolynomial.X 2 * v p - v (nextPair p hlt) = 0 := by
        simp only [v, nextPair, pow_succ]; ring
      rw [h0]; exact J_D.zero_mem
    · have hp_eq : pdeg p + 1 = d₀ := by have := hpdeg_lt p; omega
      have hsum : ∑ q : S, M₂ p q * v q = MvPolynomial.X 2 * v p - gTop p hp_eq := by
        simp only [M₂, hlt, ↓reduceDIte, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcTop_sum p hp_eq]
      rw [hsum]; exact hgTop_mem p hp_eq
  let H₂ : MvPolynomial (Fin 4) D := M₂.det
  have hH2_mem : H₂ ∈ J_D := by
    let p₀ : S := ⟨(0, 0), mem_pairSetLt_iff.mpr (by omega)⟩
    have hvp0 : v p₀ = 1 := by simp [v, p₀]
    have hadj := congrFun (congrArg (fun M => Matrix.mulVec M v) (Matrix.adjugate_mul M₂)) p₀
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hvp0, mul_one] at hadj
    change M₂.det ∈ J_D
    rw [← hadj, ← Matrix.mulVec_mulVec]
    change ∑ q : S, M₂.adjugate p₀ q * (∑ r : S, M₂ q r * v r) ∈ J_D
    exact J_D.sum_mem fun q _ => J_D.mul_mem_left _ (hM2_v q)
  have hM2_hom : ∀ p q : S,
      (pdeg p + 1 < pdeg q → M₂ p q = 0) ∧
      (pdeg q ≤ pdeg p + 1 → (M₂ p q).IsHomogeneous (pdeg p + 1 - pdeg q)) := by
    intro p q
    by_cases hlt : pdeg p + 1 < d₀
    · have hp'_deg : pdeg (nextPair p hlt) = pdeg p + 1 := by simp [pdeg, nextPair]; omega
      have hpp' : p ≠ nextPair p hlt := fun h => by
        have := congrArg (fun x : S => x.1.1) h; dsimp [nextPair] at this; omega
      constructor
      · intro hgt
        have hqp : q ≠ p := fun h => by rw [h] at hgt; omega
        have hqp' : q ≠ nextPair p hlt := fun h => by rw [h, hp'_deg] at hgt; omega
        simp [M₂, hlt, hqp, hqp']
      · intro _
        simp only [M₂, hlt, ↓reduceDIte]
        by_cases hqp : q = p
        · rw [hqp]
          simp only [↓reduceIte, hpp', sub_zero]
          have h1 : pdeg p + 1 - pdeg p = 1 := by omega
          rw [h1]; exact MvPolynomial.isHomogeneous_X D 2
        · by_cases hqp' : q = nextPair p hlt
          · rw [hqp']
            simp only [hpp'.symm, ↓reduceIte, zero_sub]
            have h0 : pdeg p + 1 - pdeg (nextPair p hlt) = 0 := by omega
            rw [h0]; exact (MvPolynomial.isHomogeneous_one (Fin 4) D).neg
          · simp only [hqp, hqp', ↓reduceIte, sub_self]
            exact MvPolynomial.isHomogeneous_zero (Fin 4) D _
    · have hp_eq : pdeg p + 1 = d₀ := by have := hpdeg_lt p; omega
      constructor
      · intro hgt; exfalso; have := hpdeg_lt q; omega
      · intro _
        simp only [M₂, hlt, ↓reduceDIte]
        have hdeg_eq : pdeg p + 1 - pdeg q = d₀ - pdeg q := by omega
        rw [hdeg_eq]
        by_cases hqp : q = p
        · rw [hqp]
          simp only [↓reduceIte]
          have h1 : d₀ - pdeg p = 1 := by omega
          have hc : (cTop p hp_eq p).IsHomogeneous 1 := by
            have := hcTop_hom p hp_eq p; rwa [h1] at this
          rw [h1]
          exact (MvPolynomial.isHomogeneous_X D 2).sub hc
        · simp only [hqp, ↓reduceIte, zero_sub]
          exact (hcTop_hom p hp_eq q).neg
  have hH2_hom : H₂.IsHomogeneous m := by
    change M₂.det.IsHomogeneous m
    rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    by_cases hall : ∀ p : S, pdeg p ≤ pdeg (σ p) + 1
    · have hprod_hom : ∀ t : Finset S,
          (∏ p ∈ t, M₂ (σ p) p).IsHomogeneous (∑ p ∈ t, (pdeg (σ p) + 1 - pdeg p)) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 4) D
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact ((hM2_hom (σ a) a).2 (hall a)).mul ih
      have hsum_deg : ∑ p : S, (pdeg (σ p) + 1 - pdeg p) = m := by
        have hadd : (∑ p : S, (pdeg (σ p) + 1 - pdeg p)) + ∑ p : S, pdeg p =
            ∑ p : S, (pdeg (σ p) + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => Nat.sub_add_cancel (hall p)
        have hperm : ∑ p : S, pdeg (σ p) = ∑ p : S, pdeg p := Equiv.sum_comp σ pdeg
        have hrhs : ∑ p : S, (pdeg (σ p) + 1) = (∑ p : S, pdeg p) + m := by
          rw [Finset.sum_add_distrib, hperm, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_univ, Fintype.card_coe]
        omega
      have hfull : (∏ p : S, M₂ (σ p) p).IsHomogeneous m := by
        rw [← hsum_deg]; exact hprod_hom Finset.univ
      have hsm : Equiv.Perm.sign σ • ∏ p : S, M₂ (σ p) p =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : D) * ∏ p : S, M₂ (σ p) p := by
        rw [Units.smul_def, ← MvPolynomial.smul_eq_C_mul, Int.cast_smul_eq_zsmul]
      rw [hsm]
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) ((Equiv.Perm.sign σ : ℤ) : D)).mul hfull
    · push Not at hall
      obtain ⟨p, hp⟩ := hall
      have h0 : ∏ q : S, M₂ (σ q) q = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p) ((hM2_hom (σ p) p).1 hp)
      rw [h0, smul_zero]; exact MvPolynomial.isHomogeneous_zero (Fin 4) D m
  have hM2_012 : M₂.map ev012 = M₂ := by
    ext p q
    rw [Matrix.map_apply]
    dsimp only [M₂]
    have hevX2 : ev012 (MvPolynomial.X 2) = MvPolynomial.X 2 := by
      rw [MvPolynomial.aeval_X]; exact vec4_2 _ _ _ _
    split_ifs <;> simp only [map_sub, map_zero, map_one, hev012_cTop, hevX2]
  have hH2_012 : ev012 H₂ = H₂ := by
    change ev012.toRingHom M₂.det = M₂.det
    rw [RingHom.map_det]
    exact congrArg Matrix.det hM2_012
  have hH2_no3 : ∀ e ∈ H₂.support, e 3 = 0 := by
    intro e he
    by_contra h3
    have hcoeff0 : (ev012 H₂).coeff e = 0 := by
      conv_lhs => rw [H₂.as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun e' _ => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
        vec4_0, vec4_1, vec4_2, vec4_3]
      by_cases he'3 : e' 3 = 0
      · rw [he'3, pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
          MvPolynomial.monomial_mul, mul_one, mul_one, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 4) (e' 0) + Finsupp.single 1 (e' 1) + Finsupp.single 2 (e' 2) ≠ e := by
          intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
          simp at this; exact h3 this.symm
        simp [hne]
      · simp [he'3]
    rw [hH2_012] at hcoeff0
    exact MvPolynomial.mem_support_iff.mp he hcoeff0
  have hM2_002_entry : ∀ p q : S,
      (M₂.map ev002) p q =
        if hlt : pdeg p + 1 < d₀ then
          (if q = p then MvPolynomial.X 2 else 0) - (if q = nextPair p hlt then 1 else 0)
        else
          if q = p then MvPolynomial.X 2 else 0 := by
    intro p q
    rw [Matrix.map_apply]
    dsimp only [M₂]
    have hevX2 : ev002 (MvPolynomial.X 2) = MvPolynomial.X 2 := by
      rw [MvPolynomial.aeval_X]; exact vec4_2 _ _ _ _
    split_ifs <;> simp only [map_sub, map_zero, map_one, hev002_cTop, hevX2, sub_zero]
  have hH2_002 : ev002 H₂ = MvPolynomial.X 2 ^ m := by
    change ev002.toRingHom M₂.det = MvPolynomial.X 2 ^ m
    rw [RingHom.map_det]
    change (M₂.map ev002).det = MvPolynomial.X 2 ^ m
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm S)]
    · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
      have hdiag : ∀ p : S, (M₂.map ev002) p p = MvPolynomial.X 2 := by
        intro p; rw [hM2_002_entry p p]
        by_cases hlt : pdeg p + 1 < d₀
        · have hpp' : p ≠ nextPair p hlt := fun h => by
            have := congrArg (fun x : S => x.1.1) h; dsimp [nextPair] at this; omega
          simp [hlt, hpp']
        · simp [hlt]
      simp_rw [hdiag]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    · intro σ _ hσ1
      suffices h0 : ∏ p : S, (M₂.map ev002) (σ p) p = 0 by rw [h0, smul_zero]
      by_contra hne
      have hle_deg : ∀ p : S, pdeg (σ p) ≤ pdeg p := by
        intro p
        have hp_ne : (M₂.map ev002) (σ p) p ≠ 0 :=
          fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ p) h0)
        rw [hM2_002_entry (σ p) p] at hp_ne
        by_cases hlt : pdeg (σ p) + 1 < d₀
        · simp only [hlt, ↓reduceDIte] at hp_ne
          by_cases h1 : p = σ p
          · exact le_of_eq (congrArg pdeg h1.symm)
          · by_cases h2 : p = nextPair (σ p) hlt
            · have hp := congrArg pdeg h2; dsimp only [pdeg, nextPair] at hp ⊢; omega
            · simp [h1, h2] at hp_ne
        · simp only [hlt, ↓reduceDIte] at hp_ne
          by_cases h1 : p = σ p
          · exact le_of_eq (congrArg pdeg h1.symm)
          · simp [h1] at hp_ne
      have heq_deg : ∀ p : S, pdeg (σ p) = pdeg p := by
        have hsum : ∑ p : S, pdeg (σ p) = ∑ p : S, pdeg p := Equiv.sum_comp σ pdeg
        intro p
        exact (Finset.sum_eq_sum_iff_of_le (fun q _ => hle_deg q)).mp hsum p (Finset.mem_univ p)
      have hfix : ∀ p : S, σ p = p := by
        intro p
        have hp_ne : (M₂.map ev002) (σ p) p ≠ 0 :=
          fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ p) h0)
        rw [hM2_002_entry (σ p) p] at hp_ne
        have heq_p := heq_deg p
        by_cases hlt : pdeg (σ p) + 1 < d₀
        · simp only [hlt, ↓reduceDIte] at hp_ne
          by_cases h1 : p = σ p
          · exact h1.symm
          · by_cases h2 : p = nextPair (σ p) hlt
            · exfalso; have hp := congrArg pdeg h2; dsimp only [pdeg, nextPair] at hp heq_p; omega
            · simp [h1, h2] at hp_ne
        · simp only [hlt, ↓reduceDIte] at hp_ne
          by_cases h1 : p = σ p
          · exact h1.symm
          · simp [h1] at hp_ne
      exact hσ1 (Equiv.ext hfix)
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hH2_monic : H₂.coeff (Finsupp.single 2 m) = 1 := by
    have hev002_term : ∀ e : Fin 4 →₀ ℕ, e ≠ Finsupp.single 2 m →
        (ev002 (MvPolynomial.monomial e (H₂.coeff e))).coeff (Finsupp.single 2 m) = 0 := by
      intro e hne
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
        vec4_0, vec4_1, vec4_2, vec4_3]
      by_cases h0 : e 0 ≠ 0
      · simp [h0]
      · push Not at h0
        by_cases h1 : e 1 ≠ 0
        · simp [h1]
        · push Not at h1
          by_cases h3 : e 3 ≠ 0
          · simp [h3]
          · push Not at h3
            have hne2 : Finsupp.single (2 : Fin 4) (e 2) ≠ Finsupp.single 2 m := by
              intro h; apply hne; ext i; fin_cases i
              · simp [h0]
              · simp [h1]
              · have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h; simpa using this
              · simp [h3]
            rw [h0, h1, h3]
            simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
              MvPolynomial.coeff_monomial, hne2]
    have hcoeff : (ev002 H₂).coeff (Finsupp.single 2 m) = H₂.coeff (Finsupp.single 2 m) := by
      conv_lhs => rw [H₂.as_sum, map_sum, MvPolynomial.coeff_sum]
      by_cases hmem : Finsupp.single (2 : Fin 4) m ∈ H₂.support
      · rw [Finset.sum_eq_single (Finsupp.single (2 : Fin 4) m)]
        · rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
            vec4_0, vec4_1, vec4_2, vec4_3]
          simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        · intro e _ hne; exact hev002_term e hne
        · intro h; exact (h hmem).elim
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        exact Finset.sum_eq_zero fun e he => hev002_term e (fun h => hmem (h ▸ he))
    rw [← hcoeff, hH2_002, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp
  exact ⟨H₂, hH2_mem, hH2_hom, hH2_no3, hH2_monic⟩

/-- Coordinate swap `X 2 ↔ X 3` fixing `X 0, X 1`. -/
def swap23Equiv (D : Type*) [CommRing D] : MvPolynomial (Fin 4) D ≃ₐ[D] MvPolynomial (Fin 4) D :=
  MvPolynomial.renameEquiv D (Equiv.swap (2 : Fin 4) 3)

private lemma isHomogeneous_rename_equiv {D : Type*} [CommRing D] (σ : Equiv.Perm (Fin 4))
    {k : ℕ} {f : MvPolynomial (Fin 4) D} (hf : f.IsHomogeneous k) :
    (MvPolynomial.rename σ f).IsHomogeneous k := by
  intro e he
  have hinv : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm e) = e := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  have hcoeff : (MvPolynomial.rename σ f).coeff e = f.coeff (Finsupp.mapDomain σ.symm e) := by
    conv_lhs => rw [← hinv]
    exact MvPolynomial.coeff_rename_mapDomain σ σ.injective _ _
  rw [hcoeff] at he
  have hwt := hf he
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hwt ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hwt ⊢
  rw [← hwt]
  refine (Equiv.sum_comp σ (fun i => e i)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]

/-- **Block 3b (Both Elimination Polynomials `H₂, H₃ ∈ J_D` of Equal Degree `m ≥ 1`):** -/
theorem homog_monic_H2_H3_of_nakayama {D : Type*} [CommRing D]
    (J_D : Ideal (MvPolynomial (Fin 4) D)) {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hNak : ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d₀ →
      ∃ p q : MvPolynomial (Fin 4) D,
        p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
        f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ J_D) :
    let m := (pairSetLt d₀).card
    1 ≤ m ∧
    (∃ H₂ : MvPolynomial (Fin 4) D, H₂ ∈ J_D ∧ H₂.IsHomogeneous m ∧
      (∀ e ∈ H₂.support, e 3 = 0) ∧ H₂.coeff (Finsupp.single 2 m) = 1) ∧
    (∃ H₃ : MvPolynomial (Fin 4) D, H₃ ∈ J_D ∧ H₃.IsHomogeneous m ∧
      (∀ e ∈ H₃.support, e 2 = 0) ∧ H₃.coeff (Finsupp.single 3 m) = 1) := by
  intro m
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨(0, 0), mem_pairSetLt_iff.mpr (by omega)⟩
  refine ⟨hm_pos, homog_monic_H2_of_nakayama J_D hd₀ hNak, ?_⟩
  let sw := swap23Equiv D
  have hsw_X0 : sw (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    change MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3) (MvPolynomial.X 0) = MvPolynomial.X 0
    rw [MvPolynomial.rename_X]; rfl
  have hsw_X1 : sw (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    change MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3) (MvPolynomial.X 1) = MvPolynomial.X 1
    rw [MvPolynomial.rename_X]; rfl
  have hNak' : ∀ f : MvPolynomial (Fin 4) D, f.IsHomogeneous d₀ →
      ∃ p q : MvPolynomial (Fin 4) D,
        p.IsHomogeneous (d₀ - 1) ∧ q.IsHomogeneous (d₀ - 1) ∧
        f - (MvPolynomial.X 0 * p + MvPolynomial.X 1 * q) ∈ Ideal.map sw.toRingHom J_D := by
    intro f hf
    obtain ⟨p, q, hp, hq, hmem⟩ := hNak (sw.symm f) (isHomogeneous_rename_equiv _ hf)
    refine ⟨sw p, sw q, isHomogeneous_rename_equiv _ hp, isHomogeneous_rename_equiv _ hq, ?_⟩
    have h1 := Ideal.mem_map_of_mem sw.toRingHom hmem
    simpa [map_sub, map_add, map_mul, hsw_X0, hsw_X1] using h1
  obtain ⟨H₂', hH₂'_mem, hH₂'_hom, hH₂'_no3, hH₂'_monic⟩ :=
    homog_monic_H2_of_nakayama (Ideal.map sw.toRingHom J_D) hd₀ hNak'
  refine ⟨sw.symm H₂', ?_, isHomogeneous_rename_equiv _ hH₂'_hom, ?_, ?_⟩
  · have hmem' : sw.symm H₂' ∈ Ideal.map sw.symm.toRingHom (Ideal.map sw.toRingHom J_D) :=
      Ideal.mem_map_of_mem sw.symm.toRingHom hH₂'_mem
    rw [Ideal.map_map] at hmem'
    have hcomp : sw.symm.toRingHom.comp sw.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => sw.symm_apply_apply x
    rwa [hcomp, Ideal.map_id] at hmem'
  · intro e he
    have hcoeff : (sw.symm H₂').coeff e = H₂'.coeff (Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3) e) := by
      change (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3).symm H₂').coeff e = _
      have hsym : (Equiv.swap (2 : Fin 4) 3).symm = Equiv.swap (2 : Fin 4) 3 := Equiv.symm_swap 2 3
      have hinv : Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3)
          (Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3) e) = e := by
        rw [← Finsupp.mapDomain_comp]
        have : (Equiv.swap (2 : Fin 4) 3) ∘ (Equiv.swap (2 : Fin 4) 3) = id := funext (Equiv.swap_apply_self 2 3)
        rw [this, Finsupp.mapDomain_id]
      rw [hsym]
      conv_lhs => rw [← hinv]
      exact MvPolynomial.coeff_rename_mapDomain (Equiv.swap (2 : Fin 4) 3) (Equiv.swap (2 : Fin 4) 3).injective _ _
    have hmem2 : Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3) e ∈ H₂'.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ MvPolynomial.mem_support_iff.mp he)
    have h3 := hH₂'_no3 _ hmem2
    rwa [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_right] at h3
  · have hsym : (Equiv.swap (2 : Fin 4) 3).symm = Equiv.swap (2 : Fin 4) 3 := Equiv.symm_swap 2 3
    have hmap : Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3) (Finsupp.single (2 : Fin 4) m) =
        Finsupp.single (3 : Fin 4) m := by
      rw [Finsupp.mapDomain_single, Equiv.swap_apply_left]
    change (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3).symm H₂').coeff (Finsupp.single 3 m) = 1
    rw [hsym, ← hmap, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (2 : Fin 4) 3).injective, hH₂'_monic]

/-- Evaluating a homogeneous degree-`m` polynomial `H₂ ∈ D[X₀, X₁, X₂]` monic in `X₂` at
`(a, b, Polynomial.X, 0)` over ANY `D`-algebra `R` yields a **monic** univariate polynomial of
degree `m`! -/
lemma evalAt2_monic_of_homog_monic {D R : Type*} [CommRing D] [CommRing R] [Algebra D R]
    {m : ℕ} {H₂ : MvPolynomial (Fin 4) D} (hH₂_hom : H₂.IsHomogeneous m)
    (hH₂_no3 : ∀ e ∈ H₂.support, e 3 = 0) (hH₂_monic : H₂.coeff (Finsupp.single 2 m) = 1)
    (a b : R) :
    let p₂ : Polynomial R :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap D R)) ![Polynomial.C a, Polynomial.C b, Polynomial.X, 0] H₂
    p₂.Monic ∧ (∀ [Nontrivial R], p₂.natDegree = m) ∧
      (∀ r s : R, Polynomial.aeval r p₂ = MvPolynomial.eval₂ (algebraMap D R) ![a, b, r, s] H₂) := by
  intro p₂
  let φ : MvPolynomial (Fin 4) D →+* Polynomial R :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap D R)) ![Polynomial.C a, Polynomial.C b, Polynomial.X, 0]
  have hp2_eq : p₂ = φ H₂ := rfl
  have hterm : ∀ e ∈ H₂.support,
      φ (MvPolynomial.monomial e (H₂.coeff e)) =
        Polynomial.C (algebraMap D R (H₂.coeff e) * a ^ e 0 * b ^ e 1) * Polynomial.X ^ e 2 := by
    intro e he
    change MvPolynomial.eval₂ _ _ (MvPolynomial.monomial e (H₂.coeff e)) = _
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
      vec4_0, vec4_1, vec4_2, vec4_3, hH₂_no3 e he, pow_zero, mul_one]
    simp only [RingHom.comp_apply, ← map_pow, ← map_mul, ← mul_assoc]
  have hp2_sum : p₂ = ∑ e ∈ H₂.support,
      Polynomial.C (algebraMap D R (H₂.coeff e) * a ^ e 0 * b ^ e 1) * Polynomial.X ^ e 2 := by
    rw [hp2_eq]; conv_lhs => rw [H₂.as_sum, map_sum]
    exact Finset.sum_congr rfl hterm
  have hdeg_le : ∀ e ∈ H₂.support, e 2 ≤ m ∧ (e 2 = m ↔ e = Finsupp.single 2 m) := by
    intro e he
    have hwt := hH₂_hom (MvPolynomial.mem_support_iff.mp he)
    have hsum := (mem_exp4Set_iff m e).mp (mem_exp4Set_of_weight_eq m hwt)
    have h3 := hH₂_no3 e he
    refine ⟨by omega, ⟨fun h2 => ?_, fun h => by rw [h]; simp⟩⟩
    ext i; fin_cases i
    · simp; omega
    · simp; omega
    · simp [h2]
    · simp [h3]
  have hcoeff_m : p₂.coeff m = 1 := by
    rw [hp2_sum]; change Polynomial.lcoeff R m (∑ e ∈ H₂.support, _) = 1
    rw [map_sum]
    by_cases hmem : Finsupp.single (2 : Fin 4) m ∈ H₂.support
    · rw [Finset.sum_eq_single (Finsupp.single (2 : Fin 4) m)]
      · rw [Polynomial.lcoeff_apply]
        simp [hH₂_monic]
      · intro e he hne
        have hlt : e 2 < m := lt_of_le_of_ne (hdeg_le e he).1 (mt (hdeg_le e he).2.mp hne)
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        simp [hlt.ne.symm]
      · intro h; exact (h hmem).elim
    · have h0 : (1 : D) = 0 := by rw [← hH₂_monic, MvPolynomial.notMem_support_iff.mp hmem]
      have hR0 : (1 : R) = 0 := by rw [← map_one (algebraMap D R), h0, map_zero]
      have hsum0 : ∑ x ∈ H₂.support, Polynomial.lcoeff R m
          (Polynomial.C (algebraMap D R (H₂.coeff x) * a ^ x 0 * b ^ x 1) * Polynomial.X ^ x 2) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : e ≠ Finsupp.single 2 m := fun h => hmem (h ▸ he)
        have hlt : e 2 < m := lt_of_le_of_ne (hdeg_le e he).1 (mt (hdeg_le e he).2.mp hne)
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        simp [hlt.ne.symm]
      rw [hsum0, hR0]
  have hcoeff_gt : ∀ k, m < k → p₂.coeff k = 0 := by
    intro k hk
    rw [hp2_sum]; change Polynomial.lcoeff R k (∑ e ∈ H₂.support, _) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hlt : e 2 ≠ k := by have := (hdeg_le e he).1; omega
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    simp [hlt.symm]
  have hdeg_le_p2 : p₂.natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt
  have hmonic : p₂.Monic := by
    by_cases hnt : Nontrivial R
    · have hdeg_eq : p₂.natDegree = m :=
        le_antisymm hdeg_le_p2 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_m]; exact one_ne_zero))
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_m]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  refine ⟨hmonic, ?_, ?_⟩
  · intro _
    exact le_antisymm hdeg_le_p2 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_m]; exact one_ne_zero))
  · intro r s
    rw [hp2_sum, map_sum]
    change _ = MvPolynomial.eval₂Hom (algebraMap D R) ![a, b, r, s] H₂
    conv_rhs => rw [H₂.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    change Polynomial.aeval r _ = MvPolynomial.eval₂ (algebraMap D R) ![a, b, r, s] (MvPolynomial.monomial e (H₂.coeff e))
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
      vec4_0, vec4_1, vec4_2, vec4_3, hH₂_no3 e he, pow_zero, mul_one]
    change (algebraMap D R (H₂.coeff e) * a ^ e 0 * b ^ e 1) * r ^ e 2 = _
    ring

/-- Symmetric version of `evalAt2_monic_of_homog_monic` for `H₃ ∈ D[X₀, X₁, X₃]`. -/
lemma evalAt3_monic_of_homog_monic {D R : Type*} [CommRing D] [CommRing R] [Algebra D R]
    {m : ℕ} {H₃ : MvPolynomial (Fin 4) D} (hH₃_hom : H₃.IsHomogeneous m)
    (hH₃_no2 : ∀ e ∈ H₃.support, e 2 = 0) (hH₃_monic : H₃.coeff (Finsupp.single 3 m) = 1)
    (a b : R) :
    let p₃ : Polynomial R :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap D R)) ![Polynomial.C a, Polynomial.C b, 0, Polynomial.X] H₃
    p₃.Monic ∧ (∀ [Nontrivial R], p₃.natDegree = m) ∧
      (∀ r s : R, Polynomial.aeval s p₃ = MvPolynomial.eval₂ (algebraMap D R) ![a, b, r, s] H₃) := by
  intro p₃
  let sw := swap23Equiv D
  let H₂ := sw H₃
  have hH₂_hom : H₂.IsHomogeneous m := isHomogeneous_rename_equiv (Equiv.swap (2 : Fin 4) 3) hH₃_hom
  have hH₂_no3 : ∀ e ∈ H₂.support, e 3 = 0 := by
    intro e he
    have hcoeff : H₂.coeff e = H₃.coeff (Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3) e) := by
      have hinv : Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3)
          (Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3) e) = e := by
        rw [← Finsupp.mapDomain_comp]
        have : (Equiv.swap (2 : Fin 4) 3) ∘ (Equiv.swap (2 : Fin 4) 3) = id := funext (Equiv.swap_apply_self 2 3)
        rw [this, Finsupp.mapDomain_id]
      change (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3) H₃).coeff e = _
      conv_lhs => rw [← hinv]
      exact MvPolynomial.coeff_rename_mapDomain (Equiv.swap (2 : Fin 4) 3) (Equiv.swap (2 : Fin 4) 3).injective _ _
    have hmem3 : Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3) e ∈ H₃.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ MvPolynomial.mem_support_iff.mp he)
    have h2 := hH₃_no2 _ hmem3
    rwa [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_left] at h2
  have hH₂_monic : H₂.coeff (Finsupp.single 2 m) = 1 := by
    have hmap : Finsupp.mapDomain (Equiv.swap (2 : Fin 4) 3) (Finsupp.single (3 : Fin 4) m) =
        Finsupp.single (2 : Fin 4) m := by
      rw [Finsupp.mapDomain_single, Equiv.swap_apply_right]
    change (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3) H₃).coeff (Finsupp.single 2 m) = 1
    rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (2 : Fin 4) 3).injective, hH₃_monic]
  have hp_eq : p₃ = MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap D R))
      ![Polynomial.C a, Polynomial.C b, Polynomial.X, 0] H₂ := by
    change MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap D R)) ![Polynomial.C a, Polynomial.C b, 0, Polynomial.X] H₃ =
      MvPolynomial.eval₂ _ _ (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3) H₃)
    rw [MvPolynomial.eval₂_rename]
    congr 1; funext i; fin_cases i <;> rfl
  obtain ⟨hmon, hdeg, haev⟩ := evalAt2_monic_of_homog_monic hH₂_hom hH₂_no3 hH₂_monic a b
  refine ⟨hp_eq ▸ hmon, ?_, ?_⟩
  · intro _; rw [hp_eq]; exact hdeg
  · intro r s
    rw [hp_eq, haev s r]
    change MvPolynomial.eval₂ (algebraMap D R) ![a, b, s, r] (MvPolynomial.rename (Equiv.swap (2 : Fin 4) 3) H₃) = _
    rw [MvPolynomial.eval₂_rename]
    congr 1; funext i; fin_cases i <;> rfl

end CurveProjElimProof

end FptGlobalOneForm

end

universe u

theorem solution : FptGlobalOneForm.ElimHelperBundle.{u} where
  isHomogeneous_of_mul_eq_homogeneous := fun {_} _ _ {_ _ _ _} hF0 hF hFq hdn =>
    FptGlobalOneForm.isHomogeneous_of_mul_eq_homogeneous hF0 hF hFq hdn
  isHomogeneous_of_dvd_homogeneous := fun {_} _ {_ _ _} hF0 hF hPnu hdvd =>
    FptGlobalOneForm.isHomogeneous_of_dvd_homogeneous hF0 hF hPnu hdvd
  special_fiber_no_surface_factor_of_relPrime_deg23 := fun {_ _} _ _ _ _ _ _ {_ _} hF hG hF0 hG0 hrel {_} hF₀ hF₀n P hPp hPd =>
    FptGlobalOneForm.special_fiber_no_surface_factor_of_relPrime_deg23 hF hG hF0 hG0 hrel hF₀ hF₀n P hPp hPd
  nakayama_deg_4N_lift := fun {_} _ _ J hJ hIrr =>
    FptGlobalOneForm.nakayama_deg_4N_lift J hJ hIrr
  homog_monic_H2_H3_of_nakayama := fun {_} _ J {_} hd₀ hNak =>
    FptGlobalOneForm.homog_monic_H2_H3_of_nakayama J hd₀ hNak
