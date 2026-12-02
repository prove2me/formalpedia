-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_package
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:26:19.516316+00:00
-- url     : https://prove2.me/submissions/53f8316a-0e9a-4c1e-88dc-03c1b0965c41

import Definitions.hex_16.hex_d7.Def_HodgeComputerFPT_PurityBadLocus_Core
import Theorems.hex_0a.hex_91.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityBadLocus_descent

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed FptNormContactMap

namespace FptPurityBadLocus

private lemma isRelPrime_Q2_L_h_L : IsRelPrime Q2_L h_L :=
  HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_descent.isRelPrime_Q2_L_h_L

private theorem mem_ideal_Q2_h_R1_of_mem_ideal_L {D : ℕ} (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous D)
    (hmem : MvPolynomial.map r1ToLGamma P ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma))) :
    ∃ A B : MvPolynomial (Fin 4) R1,
      A.IsHomogeneous (D - 2) ∧ B.IsHomogeneous (D - 3) ∧ P = A * Q2_R1 + B * h_R1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_descent.mem_ideal_Q2_h_R1_of_mem_ideal_L P hP hmem

section HomogToolkit

/-- Total degree of an exponent vector `e : Fin 4 →₀ ℕ`. -/
private def exp4Deg (e : Fin 4 →₀ ℕ) : ℕ := e 0 + e 1 + e 2 + e 3

private lemma finsupp_degree_eq_exp4Deg (e : Fin 4 →₀ ℕ) : e.degree = exp4Deg e := by
  change ∑ i ∈ e.support, e i = e 0 + e 1 + e 2 + e 3
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_four]

private lemma weight_one_eq_exp4Deg (e : Fin 4 →₀ ℕ) : Finsupp.weight 1 e = exp4Deg e := by
  change (Finsupp.weight (fun _ => 1)) e = exp4Deg e
  rw [← Finsupp.degree_eq_weight_one, finsupp_degree_eq_exp4Deg]

private lemma isHomogeneous_iff_exp4Deg {R : Type*} [CommSemiring R] {p : MvPolynomial (Fin 4) R}
    {d : ℕ} : p.IsHomogeneous d ↔ ∀ e : Fin 4 →₀ ℕ, p.coeff e ≠ 0 → exp4Deg e = d := by
  constructor
  · intro hp e he
    have h : Finsupp.weight 1 e = d := hp he
    rwa [← weight_one_eq_exp4Deg]
  · intro h e he
    change Finsupp.weight 1 e = d
    rw [weight_one_eq_exp4Deg]
    exact h e he

/-- Build an exponent vector `Fin 4 →₀ ℕ` from a 4-tuple `(a, b, c, d)`. -/
private def mkExp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

@[simp] private lemma mkExp4_apply_0 (a b c d : ℕ) : mkExp4 a b c d 0 = a := by
  simp [mkExp4]
@[simp] private lemma mkExp4_apply_1 (a b c d : ℕ) : mkExp4 a b c d 1 = b := by
  simp [mkExp4]
@[simp] private lemma mkExp4_apply_2 (a b c d : ℕ) : mkExp4 a b c d 2 = c := by
  simp [mkExp4]
@[simp] private lemma mkExp4_apply_3 (a b c d : ℕ) : mkExp4 a b c d 3 = d := by
  simp [mkExp4]

private lemma mkExp4_eta (e : Fin 4 →₀ ℕ) : mkExp4 (e 0) (e 1) (e 2) (e 3) = e := by
  ext i; fin_cases i <;> simp

private lemma exp4Deg_mkExp4 (a b c d : ℕ) : exp4Deg (mkExp4 a b c d) = a + b + c + d := by
  simp [exp4Deg]

/-- Explicit `Finset` of degree-`D` exponents in 2 variables `(a, b)` with `a + b = D`. -/
private def exp2Finset (D : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (D + 1)).image (fun a => (a, D - a))

private lemma card_exp2Finset (D : ℕ) : (exp2Finset D).card = D + 1 := by
  rw [exp2Finset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_range]

private lemma mem_exp2Finset {D : ℕ} {p : ℕ × ℕ} :
    p ∈ exp2Finset D ↔ p.1 + p.2 = D := by
  simp only [exp2Finset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; dsimp; omega
  · intro h; exact ⟨p.1, by omega, Prod.ext rfl (by omega)⟩

/-- Explicit `Finset` of degree-`D` exponents in 3 variables `(a, b, c)` with `a + b + c = D`. -/
private def exp3Finset (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (D + 1)).biUnion fun a =>
    (exp2Finset (D - a)).image (fun bc => (a, bc.1, bc.2))

private lemma mem_exp3Finset {D : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ exp3Finset D ↔ t.1 + t.2.1 + t.2.2 = D := by
  simp only [exp3Finset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_exp2Finset]
  constructor
  · rintro ⟨a, ha, ⟨b, c⟩, hbc, rfl⟩; dsimp at hbc ⊢; omega
  · intro h
    exact ⟨t.1, by omega, (t.2.1, t.2.2), by dsimp; omega, by rcases t with ⟨a, b, c⟩; rfl⟩

private lemma card_exp3Finset (D : ℕ) : (exp3Finset D).card = Nat.choose (D + 2) 2 := by
  induction D with
  | zero =>
    have h : exp3Finset 0 = {(0, 0, 0)} := by
      ext ⟨a, b, c⟩; simp only [mem_exp3Finset, Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [h]; simp
  | succ D ih =>
    let f0 : ℕ × ℕ → ℕ × ℕ × ℕ := fun bc => (0, bc.1, bc.2)
    let fS : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1 + 1, t.2.1, t.2.2)
    have hf0_inj : Function.Injective f0 := fun p₁ p₂ h =>
      Prod.ext (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h)
    have hfS_inj : Function.Injective fS := fun t₁ t₂ h => by
      rcases t₁ with ⟨a₁, b₁, c₁⟩; rcases t₂ with ⟨a₂, b₂, c₂⟩
      have h1 : a₁ + 1 = a₂ + 1 := congrArg Prod.fst h
      have h2 : b₁ = b₂ := congrArg (fun t => t.2.1) h
      have h3 : c₁ = c₂ := congrArg (fun t => t.2.2) h
      exact Prod.ext (by omega) (Prod.ext h2 h3)
    have hsplit : exp3Finset (D + 1) = (exp2Finset (D + 1)).image f0 ∪ (exp3Finset D).image fS := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_union, Finset.mem_image, mem_exp3Finset, mem_exp2Finset, f0, fS,
        Prod.mk.injEq]
      constructor
      · intro h
        by_cases ha : a = 0
        · left; exact ⟨(b, c), by dsimp; omega, ha.symm, rfl, rfl⟩
        · right; exact ⟨(a - 1, b, c), by dsimp; omega, by omega, rfl, rfl⟩
      · rintro (⟨⟨b', c'⟩, hbc, ha, hb, hc⟩ | ⟨⟨a', b', c'⟩, habc, ha, hb, hc⟩)
        · subst ha hb hc; dsimp at hbc ⊢; omega
        · subst hb hc; dsimp at habc ⊢; omega
    have hdisj : Disjoint ((exp2Finset (D + 1)).image f0) ((exp3Finset D).image fS) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_image, f0, fS] at ht1 ht2
      rcases ht1 with ⟨_, _, rfl⟩
      rcases ht2 with ⟨⟨a', _, _⟩, _, h⟩
      exact Nat.succ_ne_zero a' (congrArg Prod.fst h)
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hf0_inj, Finset.card_image_of_injective _ hfS_inj,
      card_exp2Finset, ih, show D + 1 + 2 = (D + 2) + 1 by omega]
    rw [Nat.choose_succ_succ (D + 2) 1, Nat.choose_one_right]

/-- Explicit `Finset` of degree-`D` exponents `Fin 4 →₀ ℕ`. -/
private def exp4Finset (D : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  (Finset.range (D + 1)).biUnion fun a =>
    (exp3Finset (D - a)).image (fun t => mkExp4 a t.1 t.2.1 t.2.2)

private lemma mem_exp4Finset {D : ℕ} {e : Fin 4 →₀ ℕ} :
    e ∈ exp4Finset D ↔ exp4Deg e = D := by
  simp only [exp4Finset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_exp3Finset]
  constructor
  · rintro ⟨a, ha, ⟨b, c, d⟩, hbcd, rfl⟩
    dsimp only at hbcd ⊢
    rw [exp4Deg_mkExp4]; omega
  · intro h
    refine ⟨e 0, by unfold exp4Deg at h; omega, (e 1, e 2, e 3), ?_, mkExp4_eta e⟩
    dsimp only; unfold exp4Deg at h; omega

private lemma card_exp4Finset (D : ℕ) : (exp4Finset D).card = Nat.choose (D + 3) 3 := by
  induction D with
  | zero =>
    have h : exp4Finset 0 = {0} := by
      ext e
      simp only [mem_exp4Finset, Finset.mem_singleton, exp4Deg]
      constructor
      · intro he; ext i; fin_cases i <;> simp <;> omega
      · rintro rfl; simp
    rw [h]; simp
  | succ D ih =>
    let f0 : ℕ × ℕ × ℕ → (Fin 4 →₀ ℕ) := fun t => mkExp4 0 t.1 t.2.1 t.2.2
    let fS : (Fin 4 →₀ ℕ) → (Fin 4 →₀ ℕ) := fun e => e + Finsupp.single 0 1
    have hf0_inj : Function.Injective f0 := fun t₁ t₂ h => by
      have h1 := congrArg (fun e : Fin 4 →₀ ℕ => e 1) h
      have h2 := congrArg (fun e : Fin 4 →₀ ℕ => e 2) h
      have h3 := congrArg (fun e : Fin 4 →₀ ℕ => e 3) h
      simp only [f0, mkExp4_apply_1, mkExp4_apply_2, mkExp4_apply_3] at h1 h2 h3
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hfS_inj : Function.Injective fS := fun _ _ h => add_right_cancel h
    have hsplit : exp4Finset (D + 1) = (exp3Finset (D + 1)).image f0 ∪ (exp4Finset D).image fS := by
      ext e
      simp only [Finset.mem_union, Finset.mem_image, mem_exp4Finset, mem_exp3Finset, f0, fS]
      constructor
      · intro h
        by_cases h0 : e 0 = 0
        · left
          refine ⟨(e 1, e 2, e 3), ?_, ?_⟩
          · dsimp only; unfold exp4Deg at h; omega
          · rw [← h0]; exact mkExp4_eta e
        · right
          let e' := mkExp4 (e 0 - 1) (e 1) (e 2) (e 3)
          refine ⟨e', ?_, ?_⟩
          · rw [exp4Deg_mkExp4]; unfold exp4Deg at h; omega
          · ext i
            fin_cases i
            · simp [e']; omega
            · simp [e']
            · simp [e']
            · simp [e']
      · rintro (⟨⟨b, c, d⟩, hbcd, rfl⟩ | ⟨e', he', rfl⟩)
        · dsimp only at hbcd ⊢; rw [exp4Deg_mkExp4]; omega
        · unfold exp4Deg at he' ⊢
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          have h1 : (Finsupp.single (0 : Fin 4) 1) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
          have h2 : (Finsupp.single (0 : Fin 4) 1) 2 = 0 := Finsupp.single_eq_of_ne (by decide)
          have h3 : (Finsupp.single (0 : Fin 4) 1) 3 = 0 := Finsupp.single_eq_of_ne (by decide)
          omega
    have hdisj : Disjoint ((exp3Finset (D + 1)).image f0) ((exp4Finset D).image fS) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_image, f0, fS] at he1 he2
      rcases he1 with ⟨_, _, rfl⟩
      rcases he2 with ⟨e', _, h⟩
      have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, mkExp4_apply_0] at h0
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hf0_inj, Finset.card_image_of_injective _ hfS_inj,
      card_exp3Finset, ih, show D + 1 + 3 = (D + 3) + 1 by omega,
      show D + 1 + 2 = D + 3 by omega]
    rw [Nat.choose_succ_succ (D + 3) 2]

/-- Monomial basis of `MvPolynomial.homogeneousSubmodule (Fin 4) R D` indexed by `exp4Finset D`. -/
private def homogBasis (R : Type*) [CommRing R] (D : ℕ) :
    Module.Basis (exp4Finset D) R (MvPolynomial.homogeneousSubmodule (Fin 4) R D) :=
  Module.Basis.ofEquivFun
    { toFun := fun P e => P.1.coeff e.1
      map_add' := fun P Q => by ext e; simp
      map_smul' := fun r P => by ext e; simp
      invFun := fun f =>
        ⟨∑ e : exp4Finset D, MvPolynomial.monomial e.1 (f e), by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          apply MvPolynomial.IsHomogeneous.sum
          intro e _
          rw [isHomogeneous_iff_exp4Deg]
          intro m hm
          rw [MvPolynomial.coeff_monomial] at hm
          split_ifs at hm with hme
          · subst hme; exact mem_exp4Finset.mp e.2
          · exact absurd rfl hm⟩
      left_inv := fun P => by
        apply Subtype.ext
        ext m
        change (∑ e : exp4Finset D, MvPolynomial.monomial e.1 (P.1.coeff e.1)).coeff m = P.1.coeff m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ exp4Finset D
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : exp4Finset D)]
          · simp
          · intro e _ hne
            have hne' : e.1 ≠ m := fun h => hne (Subtype.ext h)
            simp [MvPolynomial.coeff_monomial, hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_zero]
          · symm; by_contra hne
            exact hm (mem_exp4Finset.mpr ((isHomogeneous_iff_exp4Deg.mp
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mp P.2)) m hne))
          · intro e _
            have hne' : e.1 ≠ m := fun h => hm (h ▸ e.2)
            simp [MvPolynomial.coeff_monomial, hne']
      right_inv := fun f => by
        ext e
        change (∑ e' : exp4Finset D, MvPolynomial.monomial e'.1 (f e')).coeff e.1 = f e
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
        · simp
        · intro e' _ hne
          have hne' : e'.1 ≠ e.1 := fun h => hne (Subtype.ext h)
          simp [MvPolynomial.coeff_monomial, hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot }

private lemma finrank_homogeneousSubmodule (k : Type*) [Field k] (D : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 4) k D) = Nat.choose (D + 3) 3 := by
  rw [Module.finrank_eq_card_basis (homogBasis k D), Fintype.card_coe, card_exp4Finset]

private lemma six_mul_choose_three (n : ℕ) :
    6 * Nat.choose (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 : ∀ m : ℕ, 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
      intro m; induction m with
      | zero => decide
      | succ m ihm =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
        linarith
    have h2n := h2 (n + 1)
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ]
    linarith

/-- Homogeneous component of a product with a homogeneous factor `Q` of degree `d`. -/
private lemma homogeneousComponent_mul_of_homog {R : Type*} [CommRing R]
    {A Q : MvPolynomial (Fin 4) R} {D d : ℕ} (hQ : Q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent D (A * Q) =
      if d ≤ D then MvPolynomial.homogeneousComponent (D - d) A * Q else 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hdeg hd hd
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hQ0 : Q.coeff uv.2 = 0
    · simp [hQ0]
    · have h2 : exp4Deg uv.2 = d := isHomogeneous_iff_exp4Deg.mp hQ uv.2 hQ0
      have he : exp4Deg e = D := by rw [← finsupp_degree_eq_exp4Deg]; exact hdeg
      have h1 : uv.1.degree = D - d := by
        rw [finsupp_degree_eq_exp4Deg]
        have hsum : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
          simp only [exp4Deg, Finsupp.add_apply]; omega
        rw [huv] at hsum; omega
      simp only [MvPolynomial.coeff_homogeneousComponent, h1, ↓reduceIte]
  · simp only [MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hQ0 : Q.coeff uv.2 = 0
    · simp [hQ0]
    · exfalso
      have h2 : exp4Deg uv.2 = d := isHomogeneous_iff_exp4Deg.mp hQ uv.2 hQ0
      have he : exp4Deg e = D := by rw [← finsupp_degree_eq_exp4Deg]; exact hdeg
      have hsum : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
        simp only [exp4Deg, Finsupp.add_apply]; omega
      rw [huv] at hsum; omega
  · symm
    have hhom : (MvPolynomial.homogeneousComponent (D - d) A * Q).IsHomogeneous D := by
      have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous (D - d) A).mul hQ
      rwa [Nat.sub_add_cancel hd] at h1
    by_contra hne
    have he : exp4Deg e = D := isHomogeneous_iff_exp4Deg.mp hhom e hne
    exact hdeg (by rw [finsupp_degree_eq_exp4Deg]; exact he)
  · simp

private lemma homog_mem_span_pair_iff {R : Type*} [CommRing R]
    {P Q h : MvPolynomial (Fin 4) R} {D : ℕ}
    (hP : P.IsHomogeneous D) (hQ : Q.IsHomogeneous 2) (hh : h.IsHomogeneous 3) :
    P ∈ Ideal.span ({Q, h} : Set (MvPolynomial (Fin 4) R)) ↔
      ∃ A B : MvPolynomial (Fin 4) R,
        A.IsHomogeneous (D - 2) ∧ B.IsHomogeneous (D - 3) ∧ P = A * Q + B * h := by
  constructor
  · intro hmem
    rw [Ideal.mem_span_pair] at hmem
    obtain ⟨A₀, B₀, hAB⟩ := hmem
    have hcomp : P = MvPolynomial.homogeneousComponent D (A₀ * Q) +
        MvPolynomial.homogeneousComponent D (B₀ * h) := by
      have h1 := congrArg (MvPolynomial.homogeneousComponent D) hAB.symm
      rwa [MvPolynomial.homogeneousComponent_eq_self hP, map_add] at h1
    rw [homogeneousComponent_mul_of_homog hQ, homogeneousComponent_mul_of_homog hh] at hcomp
    split_ifs at hcomp with h2 h3 h3
    · exact ⟨MvPolynomial.homogeneousComponent (D - 2) A₀,
        MvPolynomial.homogeneousComponent (D - 3) B₀,
        MvPolynomial.homogeneousComponent_isHomogeneous _ _,
        MvPolynomial.homogeneousComponent_isHomogeneous _ _, hcomp⟩
    · refine ⟨MvPolynomial.homogeneousComponent (D - 2) A₀, 0,
        MvPolynomial.homogeneousComponent_isHomogeneous _ _,
        MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
      simpa using hcomp
    · omega
    · refine ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _,
        MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
      simpa using hcomp
  · rintro ⟨A, B, _, _, rfl⟩
    rw [Ideal.mem_span_pair]
    exact ⟨A, B, rfl⟩

/-- Any divisor of a nonzero homogeneous polynomial over an integral domain is homogeneous. -/
private lemma isHomogeneous_of_dvd_homog {R : Type*} [CommRing R] [IsDomain R]
    {p g : MvPolynomial (Fin 4) R} {m : ℕ}
    (hg : g.IsHomogeneous m) (hg0 : g ≠ 0) (hdvd : p ∣ g) :
    ∃ e : ℕ, p.IsHomogeneous e := by
  classical
  obtain ⟨r, rfl⟩ := hdvd
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hg0
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hg0
  let Dp : Finset ℕ := p.support.image exp4Deg
  let Dr : Finset ℕ := r.support.image exp4Deg
  have hDp : Dp.Nonempty := (MvPolynomial.support_nonempty.mpr hp0).image exp4Deg
  have hDr : Dr.Nonempty := (MvPolynomial.support_nonempty.mpr hr0).image exp4Deg
  let pMin := Dp.min' hDp
  let pMax := Dp.max' hDp
  let rMin := Dr.min' hDr
  let rMax := Dr.max' hDr
  have hcomp_ne : ∀ {f : MvPolynomial (Fin 4) R} {d : ℕ},
      d ∈ f.support.image exp4Deg → MvPolynomial.homogeneousComponent d f ≠ 0 := by
    intro f d hd
    rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin 4) R => q.coeff e) h0
    simp only [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_exp4Deg, ↓reduceIte,
      MvPolynomial.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp he hc
  have hmin_le : ∀ {f : MvPolynomial (Fin 4) R} (hf : (f.support.image exp4Deg).Nonempty)
      {e : Fin 4 →₀ ℕ}, f.coeff e ≠ 0 → (f.support.image exp4Deg).min' hf ≤ exp4Deg e :=
    fun hf _ he => Finset.min'_le _ _ (Finset.mem_image_of_mem exp4Deg (MvPolynomial.mem_support_iff.mpr he))
  have hle_max : ∀ {f : MvPolynomial (Fin 4) R} (hf : (f.support.image exp4Deg).Nonempty)
      {e : Fin 4 →₀ ℕ}, f.coeff e ≠ 0 → exp4Deg e ≤ (f.support.image exp4Deg).max' hf :=
    fun hf _ he => Finset.le_max' _ _ (Finset.mem_image_of_mem exp4Deg (MvPolynomial.mem_support_iff.mpr he))
  have hmin_eq : MvPolynomial.homogeneousComponent (pMin + rMin) (p * r) =
      MvPolynomial.homogeneousComponent pMin p * MvPolynomial.homogeneousComponent rMin r := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hdeg
    · refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hp1 : p.coeff uv.1 = 0
      · simp [hp1, MvPolynomial.coeff_homogeneousComponent]
      · by_cases hr1 : r.coeff uv.2 = 0
        · simp [hr1, MvPolynomial.coeff_homogeneousComponent]
        · have h1 : pMin ≤ exp4Deg uv.1 := hmin_le hDp hp1
          have h2 : rMin ≤ exp4Deg uv.2 := hmin_le hDr hr1
          have hsum : exp4Deg uv.1 + exp4Deg uv.2 = pMin + rMin := by
            have ha : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
              simp only [exp4Deg, Finsupp.add_apply]; omega
            rw [huv, ← finsupp_degree_eq_exp4Deg] at ha; omega
          have hu1 : uv.1.degree = pMin := by rw [finsupp_degree_eq_exp4Deg]; omega
          have hu2 : uv.2.degree = rMin := by rw [finsupp_degree_eq_exp4Deg]; omega
          simp only [MvPolynomial.coeff_homogeneousComponent, hu1, hu2, ↓reduceIte]
    · symm
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      simp only [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hu1 hu2
      · exfalso; apply hdeg
        rw [finsupp_degree_eq_exp4Deg] at hu1 hu2 ⊢
        have ha : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
          simp only [exp4Deg, Finsupp.add_apply]; omega
        rw [huv] at ha; omega
      · simp
      · simp
      · simp
  have hmax_eq : MvPolynomial.homogeneousComponent (pMax + rMax) (p * r) =
      MvPolynomial.homogeneousComponent pMax p * MvPolynomial.homogeneousComponent rMax r := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hdeg
    · refine Finset.sum_congr rfl fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hp1 : p.coeff uv.1 = 0
      · simp [hp1, MvPolynomial.coeff_homogeneousComponent]
      · by_cases hr1 : r.coeff uv.2 = 0
        · simp [hr1, MvPolynomial.coeff_homogeneousComponent]
        · have h1 : exp4Deg uv.1 ≤ pMax := hle_max hDp hp1
          have h2 : exp4Deg uv.2 ≤ rMax := hle_max hDr hr1
          have hsum : exp4Deg uv.1 + exp4Deg uv.2 = pMax + rMax := by
            have ha : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
              simp only [exp4Deg, Finsupp.add_apply]; omega
            rw [huv, ← finsupp_degree_eq_exp4Deg] at ha; omega
          have hu1 : uv.1.degree = pMax := by rw [finsupp_degree_eq_exp4Deg]; omega
          have hu2 : uv.2.degree = rMax := by rw [finsupp_degree_eq_exp4Deg]; omega
          simp only [MvPolynomial.coeff_homogeneousComponent, hu1, hu2, ↓reduceIte]
    · symm
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      simp only [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hu1 hu2
      · exfalso; apply hdeg
        rw [finsupp_degree_eq_exp4Deg] at hu1 hu2 ⊢
        have ha : exp4Deg (uv.1 + uv.2) = exp4Deg uv.1 + exp4Deg uv.2 := by
          simp only [exp4Deg, Finsupp.add_apply]; omega
        rw [huv] at ha; omega
      · simp
      · simp
      · simp
  have hmin_ne : MvPolynomial.homogeneousComponent (pMin + rMin) (p * r) ≠ 0 := by
    rw [hmin_eq]
    exact mul_ne_zero (hcomp_ne (Finset.min'_mem Dp hDp)) (hcomp_ne (Finset.min'_mem Dr hDr))
  have hmax_ne : MvPolynomial.homogeneousComponent (pMax + rMax) (p * r) ≠ 0 := by
    rw [hmax_eq]
    exact mul_ne_zero (hcomp_ne (Finset.max'_mem Dp hDp)) (hcomp_ne (Finset.max'_mem Dr hDr))
  have hmin_m : pMin + rMin = m := by
    by_contra hne
    have h0 := MvPolynomial.homogeneousComponent_of_mem (m := pMin + rMin) (n := m)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hg)
    simp only [hne, ↓reduceIte] at h0
    exact hmin_ne h0
  have hmax_m : pMax + rMax = m := by
    by_contra hne
    have h0 := MvPolynomial.homogeneousComponent_of_mem (m := pMax + rMax) (n := m)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hg)
    simp only [hne, ↓reduceIte] at h0
    exact hmax_ne h0
  have hp_le : pMin ≤ pMax := Finset.min'_le Dp pMax (Finset.max'_mem Dp hDp)
  have hr_le : rMin ≤ rMax := Finset.min'_le Dr rMax (Finset.max'_mem Dr hDr)
  have hp_eq : pMin = pMax := by omega
  refine ⟨pMin, isHomogeneous_iff_exp4Deg.mpr fun e he => ?_⟩
  have h1 : pMin ≤ exp4Deg e := hmin_le hDp he
  have h2 : exp4Deg e ≤ pMax := hle_max hDp he
  omega

/-- A nonzero homogeneous polynomial of degree 0 over a field is a unit. -/
private lemma isUnit_of_homog_zero_ne_zero {k : Type*} [Field k]
    {q : MvPolynomial (Fin 4) k} (hq : q.IsHomogeneous 0) (hq0 : q ≠ 0) : IsUnit q := by
  have hqC : q = MvPolynomial.C (q.coeff 0) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hne
      have hd : exp4Deg m = 0 := isHomogeneous_iff_exp4Deg.mp hq m hne
      apply hm
      ext i; unfold exp4Deg at hd; fin_cases i <;> simp <;> omega
  have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, map_zero])
  rw [hqC]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- An irreducible homogeneous polynomial over a field has degree at least 1. -/
private lemma deg_pos_of_irreducible_homog {k : Type*} [Field k]
    {q : MvPolynomial (Fin 4) k} {e : ℕ}
    (hq : q.IsHomogeneous e) (hirr : Irreducible q) : 1 ≤ e := by
  by_contra hlt
  have he0 : e = 0 := by omega
  subst he0
  exact hirr.not_isUnit (isUnit_of_homog_zero_ne_zero hq hirr.ne_zero)

/-- A homogeneous polynomial of positive degree is never a unit in a nontrivial ring. -/
private lemma not_isUnit_of_homog_pos {R : Type*} [CommRing R] [Nontrivial R]
    {q : MvPolynomial (Fin 4) R} {d : ℕ} (hq : q.IsHomogeneous d) (hd : 1 ≤ d) :
    ¬ IsUnit q := by
  intro hu
  obtain ⟨u, hu'⟩ := hu
  have hmul : q * u⁻¹.1 = 1 := by rw [← hu']; exact u.mul_inv
  have hc := congrArg (fun p : MvPolynomial (Fin 4) R => p.coeff 0) hmul
  simp only [MvPolynomial.coeff_one, ↓reduceIte, MvPolynomial.coeff_mul] at hc
  have h0 : q.coeff 0 = 0 := by
    by_contra hne
    have hdeg := isHomogeneous_iff_exp4Deg.mp hq 0 hne
    simp [exp4Deg] at hdeg; omega
  have hsum : ∑ uv ∈ Finset.antidiagonal (0 : Fin 4 →₀ ℕ), q.coeff uv.1 * u⁻¹.1.coeff uv.2 = 0 := by
    refine Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal, add_eq_zero] at huv
    rw [huv.1, h0, zero_mul]
  rw [hsum] at hc
  exact zero_ne_one hc

/-- `X 0` is irreducible in `k[x₀,x₁,x₂,x₃]` over any field `k`. -/
private lemma irreducible_X0 (k : Type*) [Field k] :
    Irreducible (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k) := by
  have hX_hom : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X k (0 : Fin 4)
  have hX_ne : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k) ≠ 0 :=
    MvPolynomial.X_ne_zero (0 : Fin 4)
  refine ⟨not_isUnit_of_homog_pos hX_hom le_rfl, fun a b hab => ?_⟩
  have ha_ne : a ≠ 0 := fun h0 => hX_ne (by rw [hab, h0, zero_mul])
  have hb_ne : b ≠ 0 := fun h0 => hX_ne (by rw [hab, h0, mul_zero])
  obtain ⟨da, hda⟩ := isHomogeneous_of_dvd_homog hX_hom hX_ne ⟨b, hab⟩
  obtain ⟨db, hdb⟩ := isHomogeneous_of_dvd_homog hX_hom hX_ne ⟨a, hab.trans (mul_comm a b)⟩
  have hab_hom : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k).IsHomogeneous (da + db) := by
    rw [hab]; exact hda.mul hdb
  have hdeg : da + db = 1 := by
    have hne : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) k).coeff (Finsupp.single 0 1) ≠ 0 := by
      simp
    have h1 := isHomogeneous_iff_exp4Deg.mp hX_hom _ hne
    have h2 := isHomogeneous_iff_exp4Deg.mp hab_hom _ hne
    omega
  by_cases ha0 : da = 0
  · left; exact isUnit_of_homog_zero_ne_zero (ha0 ▸ hda) ha_ne
  · right; have hb0 : db = 0 := by omega
    exact isUnit_of_homog_zero_ne_zero (hb0 ▸ hdb) hb_ne

end HomogToolkit

section NormPolyAtPrime

private lemma charZero_of_ringHom_injective {R S : Type*} [Semiring R] [Semiring S]
    [CharZero R] (f : R →+* S) (hf : Function.Injective f) : CharZero S :=
  ⟨fun m n h => Nat.cast_injective (hf (by simpa only [map_natCast] using h))⟩

/-- `K = FptSymbols.GenericField` has characteristic zero. -/
private instance instCharZeroK : CharZero K :=
  charZero_of_ringHom_injective (algebraMap ℂ K)
    ((IsFractionRing.injective FptSymbols.ParamPoly K).comp (MvPolynomial.C_injective (Fin 44) ℂ))

/-- For any domain `A` finite over `Polynomial K` and nonzero prime ideal `p`,
the quotient `A ⧸ p` is finite-dimensional over `K`. -/
theorem finiteDimensional_quotient_of_finite_poly {A : Type*} [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    FiniteDimensional K (A ⧸ p) := by
  classical
  -- Step 1: Pick nonzero `a ∈ p` and obtain a nonzero `c₀ ∈ Polynomial K` with `algebraMap c₀ ∈ p`.
  obtain ⟨a, ha_mem, ha_ne⟩ := p.ne_bot_iff.mp hp0
  have ha_int : IsIntegral (Polynomial K) a := Algebra.IsIntegral.isIntegral a
  obtain ⟨f, hf_monic, hf_eval⟩ := ha_int
  have hex_c0 : ∃ g : Polynomial (Polynomial K), g.coeff 0 ≠ 0 ∧ Polynomial.aeval a g = 0 := by
    have haux : ∀ n : ℕ, ∀ g : Polynomial (Polynomial K),
        g.natDegree ≤ n → g ≠ 0 → Polynomial.aeval a g = 0 →
        ∃ g' : Polynomial (Polynomial K), g'.coeff 0 ≠ 0 ∧ Polynomial.aeval a g' = 0 := by
      intro n
      induction n with
      | zero =>
        intro g hg_deg hg_ne hg_ev
        refine ⟨g, ?_, hg_ev⟩
        intro h0
        apply hg_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hg_deg), h0, map_zero]
      | succ n ih =>
        intro g hg_deg hg_ne hg_ev
        by_cases h0 : g.coeff 0 = 0
        · obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
          have hq_ne : q ≠ 0 := fun h => hg_ne (by rw [hq, h, mul_zero])
          have hq_deg : q.natDegree ≤ n := by
            have hd : g.natDegree = 1 + q.natDegree := by
              rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne, Polynomial.natDegree_X]
            omega
          have hq_ev : Polynomial.aeval a q = 0 := by
            rw [hq, map_mul, Polynomial.aeval_X] at hg_ev
            exact (mul_eq_zero.mp hg_ev).resolve_left ha_ne
          exact ih q hq_deg hq_ne hq_ev
        · exact ⟨g, h0, hg_ev⟩
    exact haux f.natDegree f le_rfl hf_monic.ne_zero hf_eval
  obtain ⟨g, hg0, hg_ev⟩ := hex_c0
  let c₀ : Polynomial K := g.coeff 0
  have hc0_mem : algebraMap (Polynomial K) A c₀ ∈ p := by
    have hsum := Polynomial.aeval_eq_sum_range (p := g) a
    rw [hg_ev] at hsum
    have hsplit : ∑ i ∈ Finset.range (g.natDegree + 1),
        (g.coeff i) • a ^ i = algebraMap (Polynomial K) A c₀ +
        ∑ i ∈ Finset.range g.natDegree, (g.coeff (i + 1)) • a ^ (i + 1) := by
      rw [Finset.sum_range_succ']
      simp [c₀, Algebra.smul_def, add_comm]
    rw [hsplit] at hsum
    have hneg : algebraMap (Polynomial K) A c₀ =
        -(∑ i ∈ Finset.range g.natDegree, (g.coeff (i + 1)) • a ^ (i + 1)) :=
      eq_neg_of_add_eq_zero_left hsum.symm
    rw [hneg]
    apply p.neg_mem
    apply p.sum_mem
    intro i _
    rw [pow_succ', Algebra.smul_def, ← mul_assoc]
    exact p.mul_mem_right (a ^ i) (p.mul_mem_left _ ha_mem)
  -- Step 2: Normalize `c₀` to a monic polynomial `cM` of degree `d = c₀.natDegree`.
  let cM : Polynomial K := Polynomial.C c₀.leadingCoeff⁻¹ * c₀
  have hcM_monic : cM.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0)
  have hcM_mem : algebraMap (Polynomial K) A cM ∈ p := by
    rw [map_mul]; exact p.mul_mem_left _ hc0_mem
  have hd_pos : 1 ≤ cM.natDegree := by
    by_contra hlt
    have hd0 : cM.natDegree = 0 := by omega
    have h1 : cM = 1 := Polynomial.eq_one_of_monic_natDegree_zero hcM_monic hd0
    rw [h1, map_one] at hcM_mem
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hcM_mem isUnit_one)
  -- Step 3: Span `A ⧸ p` over `K` by `{mk p (X^i • b) | i < cM.natDegree, b ∈ Bfin}`.
  have hfg : (⊤ : Submodule (Polynomial K) A).FG := Module.Finite.fg_top
  obtain ⟨Bfin, hBfin⟩ := hfg
  let gen : Finset (A ⧸ p) :=
    (Finset.univ (α := Fin cM.natDegree)).biUnion fun i =>
      Bfin.image fun b => Ideal.Quotient.mk p ((Polynomial.X ^ i.1 : Polynomial K) • b)
  refine Module.Finite.of_fg_top ⟨gen, ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : x ∈ Submodule.span (Polynomial K) (Bfin : Set A) := by rw [hBfin]; trivial
  rw [Submodule.mem_span_finset] at hx
  obtain ⟨f, _, hfx⟩ := hx
  rw [← hfx, map_sum]
  apply Submodule.sum_mem
  intro b hb
  let q := f b /ₘ cM
  let r := f b %ₘ cM
  have hdiv : f b = r + cM * q := (Polynomial.modByMonic_add_div (f b) cM).symm
  have hmod_eq : Ideal.Quotient.mk p (f b • b) = Ideal.Quotient.mk p (r • b) := by
    rw [hdiv, Algebra.smul_def, map_add, add_mul, map_add, ← Algebra.smul_def]
    have h0 : Ideal.Quotient.mk p (algebraMap (Polynomial K) A (cM * q) * b) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, mul_assoc]
      exact p.mul_mem_right _ hcM_mem
    rw [h0, add_zero]
  rw [hmod_eq]
  have hr_sum : r = ∑ i : Fin cM.natDegree, Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1 := by
    ext k
    change r.coeff k = Polynomial.lcoeff K k (∑ i : Fin cM.natDegree, Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1)
    rw [map_sum]
    by_cases hk : k < cM.natDegree
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin cM.natDegree)]
      · simp
      · intro i _ hne
        have hne' : k ≠ i.1 := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt (f b) hcM_monic)
            (by rw [Polynomial.degree_eq_natDegree hcM_monic.ne_zero]; exact_mod_cast (not_lt.mp hk)))
      · intro i _
        have hne' : k ≠ i.1 := by omega
        simp [hne']
  rw [hr_sum, Algebra.smul_def, map_sum, Finset.sum_mul, map_sum]
  apply Submodule.sum_mem
  intro i _
  have hsm : Ideal.Quotient.mk p (algebraMap (Polynomial K) A (Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1) * b) =
      (r.coeff i.1) • Ideal.Quotient.mk p ((Polynomial.X ^ i.1 : Polynomial K) • b) := by
    rw [map_mul, map_mul, map_mul, mul_assoc, Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) A]
    rfl
  rw [hsm]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  simp only [gen, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨i, b, hb, rfl⟩

/-- The `L`-subspace of degree-9 homogeneous polynomials lying in `Ideal.span {Q2, h}`. -/
private def idealDeg9Submodule {L : Type*} [Field L]
    (Q2 h : MvPolynomial (Fin 4) L) : Submodule L (MvPolynomial (Fin 4) L) where
  carrier := {P | P.IsHomogeneous 9 ∧ P ∈ Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L))}
  add_mem' ha hb := ⟨ha.1.add hb.1, Ideal.add_mem _ ha.2 hb.2⟩
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ _, Ideal.zero_mem _⟩
  smul_mem' c _ hx := by
    refine ⟨?_, ?_⟩
    · rw [smul_eq_C_mul]
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul hx.1
    · rw [smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hx.2

/-- Over any field `L`, if `Q2` (deg 2) and `h` (deg 3) are homogeneous and coprime, then the
degree-9 piece of `(Q2, h)` has `L`-dimension `169 = C(10,3) + C(9,3) - C(7,3)`. -/
private lemma finrank_ideal_Q2_h_deg9 {L : Type*} [Field L]
    {Q2 h : MvPolynomial (Fin 4) L}
    (hQ2 : Q2.IsHomogeneous 2) (hh : h.IsHomogeneous 3) (hcop : IsRelPrime Q2 h) :
    Module.finrank L (idealDeg9Submodule Q2 h) = 169 := by
  let S7 := MvPolynomial.homogeneousSubmodule (Fin 4) L 7
  let S6 := MvPolynomial.homogeneousSubmodule (Fin 4) L 6
  let S4 := MvPolynomial.homogeneousSubmodule (Fin 4) L 4
  have : FiniteDimensional L S7 := Module.Finite.of_basis (homogBasis L 7)
  have : FiniteDimensional L S6 := Module.Finite.of_basis (homogBasis L 6)
  have : FiniteDimensional L S4 := Module.Finite.of_basis (homogBasis L 4)
  have hQ2_ne : Q2 ≠ 0 := by
    intro h0
    have hd1 : h ∣ Q2 := by rw [h0]; exact dvd_zero _
    exact not_isUnit_of_homog_pos hh (by omega) (hcop hd1 dvd_rfl)
  let Φ : S7 × S6 →ₗ[L] MvPolynomial (Fin 4) L :=
    { toFun := fun AB => AB.1.1 * Q2 + AB.2.1 * h
      map_add' := fun x y => by dsimp; ring
      map_smul' := fun c x => by dsimp; simp only [smul_eq_C_mul]; ring }
  have hΦ_range : LinearMap.range Φ = idealDeg9Submodule Q2 h := by
    ext P
    constructor
    · rintro ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hA).mul hQ2
        have h2 := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hB).mul hh
        exact h1.add h2
      · rw [Ideal.mem_span_pair]; exact ⟨A, B, rfl⟩
    · rintro ⟨hP_hom, hP_mem⟩
      obtain ⟨A, B, hA, hB, hPeq⟩ := (homog_mem_span_pair_iff hP_hom hQ2 hh).mp hP_mem
      exact ⟨(⟨A, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hA⟩,
        ⟨B, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hB⟩), hPeq.symm⟩
  let Ψ : S4 →ₗ[L] LinearMap.ker Φ :=
    { toFun := fun C =>
        ⟨(⟨C.1 * h, by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            exact ((MvPolynomial.mem_homogeneousSubmodule _ _).mp C.2).mul hh⟩,
          ⟨-(C.1 * Q2), by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            exact (((MvPolynomial.mem_homogeneousSubmodule _ _).mp C.2).mul hQ2).neg⟩), by
          change (C.1 * h) * Q2 + (-(C.1 * Q2)) * h = 0; ring⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
      map_smul' := fun c x => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> dsimp <;>
          simp only [smul_eq_C_mul] <;> ring }
  have hΨ_bij : Function.Bijective Ψ := by
    constructor
    · intro x y hxy
      have h1 : -(x.1 * Q2) = -(y.1 * Q2) := congrArg (fun z => z.1.2.1) hxy
      exact Subtype.ext (mul_right_cancel₀ hQ2_ne (neg_inj.mp h1))
    · rintro ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, hker⟩
      have hAB : A * Q2 + B * h = 0 := hker
      have hdvd_Bh : Q2 ∣ B * h := ⟨-A, by
        have := eq_neg_of_add_eq_zero_right hAB; rw [this]; ring⟩
      obtain ⟨C₀, hC₀⟩ := hcop.dvd_of_dvd_mul_right hdvd_Bh
      let C := -(MvPolynomial.homogeneousComponent 4 C₀)
      have hB_hom : B.IsHomogeneous 6 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hB
      have hB_eq : B = -(C * Q2) := by
        have h1 := congrArg (MvPolynomial.homogeneousComponent 6) (hC₀.trans (mul_comm Q2 C₀))
        rw [MvPolynomial.homogeneousComponent_eq_self hB_hom,
          homogeneousComponent_mul_of_homog hQ2] at h1
        simp only [show (2 : ℕ) ≤ 6 by omega, ↓reduceIte] at h1
        change B = -(-(MvPolynomial.homogeneousComponent 4 C₀) * Q2)
        rw [neg_mul, neg_neg]; exact h1
      have hA_eq : A = C * h := by
        have hmul : (A - C * h) * Q2 = 0 := by
          calc (A - C * h) * Q2 = A * Q2 + (-(C * Q2)) * h := by ring
            _ = A * Q2 + B * h := by rw [← hB_eq]
            _ = 0 := hAB
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hQ2_ne)
      refine ⟨⟨C, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.homogeneousComponent_isHomogeneous 4 C₀).neg⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · exact hA_eq.symm
      · exact hB_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hΦ_range, Module.finrank_prod,
    ← (LinearEquiv.ofBijective Ψ hΨ_bij).finrank_eq,
    finrank_homogeneousSubmodule L 7, finrank_homogeneousSubmodule L 6,
    finrank_homogeneousSubmodule L 4] at hrn
  have h7 : Nat.choose (7 + 3) 3 = 120 := by decide
  have h6 : Nat.choose (6 + 3) 3 = 84 := by decide
  have h4 : Nat.choose (4 + 3) 3 = 35 := by decide
  omega

/-- Over an infinite field `κ`, a vector space is not covered by finitely many proper subspaces. -/
private lemma exists_notMem_finset_submodules {κ W : Type*} [Field κ] [Infinite κ]
    [AddCommGroup W] [Module κ W] {ι : Type*} (s : Finset ι)
    (U : ι → Submodule κ W) (hU : ∀ i ∈ s, U i ≠ ⊤) :
    ∃ w : W, ∀ i ∈ s, w ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨w, hw⟩ := ih (fun i hi => hU i (Finset.mem_insert_of_mem hi))
    have hex_v : ∃ v : W, v ∉ U a := by
      by_contra hall; push Not at hall
      exact hU a (Finset.mem_insert_self a s) (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨v, hv⟩ := hex_v
    let bad : Finset κ := (insert a s).biUnion fun i =>
      if h : ∃ c : κ, w + c • v ∈ U i then {Classical.choose h} else ∅
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
    refine ⟨w + c • v, fun i hi hmem => ?_⟩
    have hex : ∃ c' : κ, w + c' • v ∈ U i := ⟨c, hmem⟩
    let c₀ := Classical.choose hex
    have hc₀ : w + c₀ • v ∈ U i := Classical.choose_spec hex
    have hce : c = c₀ := by
      by_contra hne
      have hdiff : (c - c₀) • v ∈ U i := by
        have := (U i).sub_mem hmem hc₀
        rwa [show (w + c • v) - (w + c₀ • v) = (c - c₀) • v by rw [sub_smul]; abel] at this
      have hvU : v ∈ U i := by
        have := (U i).smul_mem (c - c₀)⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hv hvU
      · have hwU : w ∈ U i := by
          have := (U i).sub_mem hmem ((U i).smul_mem c hvU)
          rwa [add_sub_cancel_right] at this
        exact hw i his hwU
    apply hc
    simp only [bad, Finset.mem_biUnion, Finset.mem_insert]
    exact ⟨i, Finset.mem_insert.mp hi, by simp only [hex, ↓reduceDIte, Finset.mem_singleton]; exact hce⟩

private lemma coeff_sum_monomial_map {κ : Type*} [Field κ] [Algebra K κ] (φ : κ →ₗ[K] K)
    (p : MvPolynomial (Fin 4) κ) (e : Fin 4 →₀ ℕ) :
    (∑ m ∈ p.support, MvPolynomial.monomial m (φ (p.coeff m))).coeff e = φ (p.coeff e) := by
  classical
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro m _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd he hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
    · intro m hm
      have hne : m ≠ e := fun h => he (h ▸ hm)
      simp [MvPolynomial.coeff_monomial, hne]

/-- Coefficientwise application of a `K`-linear functional `φ : κ →ₗ[K] K` to `κ[x] → K[x]`. -/
private def mapCoeff {κ : Type*} [Field κ] [Algebra K κ] (φ : κ →ₗ[K] K) :
    MvPolynomial (Fin 4) κ →ₗ[K] MvPolynomial (Fin 4) K where
  toFun f := ∑ m ∈ f.support, MvPolynomial.monomial m (φ (f.coeff m))
  map_add' f g := by
    ext e
    change (∑ m ∈ (f + g).support, MvPolynomial.monomial m (φ ((f + g).coeff m))).coeff e =
      ((∑ m ∈ f.support, MvPolynomial.monomial m (φ (f.coeff m))) +
       (∑ m ∈ g.support, MvPolynomial.monomial m (φ (g.coeff m)))).coeff e
    conv_rhs => rw [MvPolynomial.coeff_add]
    rw [coeff_sum_monomial_map, coeff_sum_monomial_map, coeff_sum_monomial_map,
      MvPolynomial.coeff_add, map_add]
  map_smul' c f := by
    ext e
    change (∑ m ∈ (c • f).support, MvPolynomial.monomial m (φ ((c • f).coeff m))).coeff e =
      (c • ∑ m ∈ f.support, MvPolynomial.monomial m (φ (f.coeff m))).coeff e
    conv_rhs => rw [MvPolynomial.coeff_smul]
    rw [coeff_sum_monomial_map, coeff_sum_monomial_map, MvPolynomial.coeff_smul, map_smul]

private lemma coeff_mapCoeff {κ : Type*} [Field κ] [Algebra K κ] (φ : κ →ₗ[K] K)
    (f : MvPolynomial (Fin 4) κ) (e : Fin 4 →₀ ℕ) :
    (mapCoeff φ f).coeff e = φ (f.coeff e) :=
  coeff_sum_monomial_map φ f e

private lemma mapCoeff_map_mul {κ : Type*} [Field κ] [Algebra K κ] (φ : κ →ₗ[K] K)
    (r : MvPolynomial (Fin 4) K) (f : MvPolynomial (Fin 4) κ) :
    mapCoeff φ (MvPolynomial.map (algebraMap K κ) r * f) = r * mapCoeff φ f := by
  ext e
  rw [coeff_mapCoeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, coeff_mapCoeff]

private lemma mapCoeff_isHomogeneous {κ : Type*} [Field κ] [Algebra K κ] (φ : κ →ₗ[K] K)
    {f : MvPolynomial (Fin 4) κ} {d : ℕ} (hf : f.IsHomogeneous d) :
    (mapCoeff φ f).IsHomogeneous d := by
  rw [isHomogeneous_iff_exp4Deg]
  intro e he
  rw [coeff_mapCoeff] at he
  have hne : f.coeff e ≠ 0 := fun h0 => he (by rw [h0, map_zero])
  exact isHomogeneous_iff_exp4Deg.mp hf e hne

/-- Helper 1 for `exists_norm_poly_at_prime`: Given a finite-dimensional field extension `κ / K`
and a degree-9 homogeneous polynomial `Pbar ∈ κ[x]_9` avoiding every irreducible factor of
`map (genericH * F_Z)`, its norm `G_v = det(left-mul by Pbar on κ[x]) ∈ K[x]` is homogeneous of
degree `9 * finrank K κ > 0`, coprime to `genericH` and `F_Z`, and divisible by `Pbar` in `κ[x]`. -/
private lemma exists_norm_poly_of_avoid {κ : Type*} [Field κ] [Algebra K κ]
    [FiniteDimensional K κ]
    (Pbar : MvPolynomial (Fin 4) κ) (hPbar_hom : Pbar.IsHomogeneous 9)
    (hPbar_no_fac : ∀ q : MvPolynomial (Fin 4) κ, Irreducible q →
      q ∣ MvPolynomial.map (algebraMap K κ) (FptSymbols.genericH * F_Z) → ¬ (q ∣ Pbar)) :
    ∃ (d : ℕ) (G_v : MvPolynomial (Fin 4) K),
      9 ≤ d ∧ 0 < d ∧ G_v ≠ 0 ∧ G_v.IsHomogeneous d ∧
      IsRelPrime FptSymbols.genericH G_v ∧ IsRelPrime F_Z G_v ∧
      Pbar ∣ MvPolynomial.map (algebraMap K κ) G_v := by
  classical
  let dκ : ℕ := Module.finrank K κ
  have hdκ_pos : 0 < dκ := Module.finrank_pos
  let bκ : Module.Basis (Fin dκ) K κ := Module.finBasis K κ
  let MP : Matrix (Fin dκ) (Fin dκ) (MvPolynomial (Fin 4) K) :=
    fun i j => mapCoeff (bκ.coord i) (Pbar * MvPolynomial.C (bκ j))
  let G_v : MvPolynomial (Fin 4) K := MP.det
  let d : ℕ := 9 * dκ
  have hd_ge : 9 ≤ d := by dsimp [d]; omega
  have hd_pos : 0 < d := by omega
  have hMP_hom : ∀ i j : Fin dκ, (MP i j).IsHomogeneous 9 := fun i j =>
    mapCoeff_isHomogeneous (bκ.coord i)
      (by simpa [add_zero] using hPbar_hom.mul (MvPolynomial.isHomogeneous_C (Fin 4) (bκ j)))
  have hGv_hom : G_v.IsHomogeneous d := by
    rw [show G_v = MP.det from rfl, Matrix.det_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro σ _
    have hprod : (∏ i : Fin dκ, MP (σ i) i).IsHomogeneous d := by
      have haux : ∀ s : Finset (Fin dκ),
          (∏ i ∈ s, MP (σ i) i).IsHomogeneous (9 * s.card) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 4) K
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_succ, add_comm]
          exact (hMP_hom (σ a) a).mul ih
      simpa [d] using haux Finset.univ
    rw [Units.smul_def, zsmul_eq_mul]
    have hC : (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : K) : MvPolynomial (Fin 4) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 4) _
    simpa [zero_add] using hC.mul hprod
  have hrepr_poly : ∀ f : MvPolynomial (Fin 4) κ,
      f = ∑ i : Fin dκ, MvPolynomial.map (algebraMap K κ) (mapCoeff (bκ.coord i) f) *
        MvPolynomial.C (bκ i) := by
    intro f
    ext e
    rw [MvPolynomial.coeff_sum]
    conv_lhs => rw [← bκ.sum_repr (f.coeff e)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm (MvPolynomial.map _ _), MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, coeff_mapCoeff, Module.Basis.coord_apply, mul_comm]
  have hMP_id : ∀ j : Fin dκ,
      Pbar * MvPolynomial.C (bκ j) =
        ∑ i : Fin dκ, MvPolynomial.map (algebraMap K κ) (MP i j) * MvPolynomial.C (bκ i) :=
    fun j => hrepr_poly (Pbar * MvPolynomial.C (bκ j))
  -- Adjugate identity `Pbar ∣ map G_v`:
  have hGv_dvd : Pbar ∣ MvPolynomial.map (algebraMap K κ) G_v := by
    let MPκ : Matrix (Fin dκ) (Fin dκ) (MvPolynomial (Fin 4) κ) :=
      MP.map (MvPolynomial.map (algebraMap K κ))
    let v : Fin dκ → MvPolynomial (Fin 4) κ := fun i => MvPolynomial.C (bκ i)
    have hrow : Matrix.vecMul v MPκ = Pbar • v := by
      funext j
      simp only [Matrix.vecMul, dotProduct, MPκ, Matrix.map_apply, v, Pi.smul_apply, smul_eq_mul]
      rw [hMP_id j]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hadj := congrArg (fun u => Matrix.vecMul u MPκ.adjugate) hrow
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.smul_vecMul] at hadj
    have hdet : MPκ.det = MvPolynomial.map (algebraMap K κ) G_v :=
      (RingHom.map_det (MvPolynomial.map (algebraMap K κ)) MP).symm
    let c1 : Fin dκ → K := fun j => bκ.repr 1 j
    have hc1 : ∑ j : Fin dκ, MvPolynomial.C (algebraMap K κ (c1 j)) * v j = 1 := by
      have h2 : MvPolynomial.C (∑ j : Fin dκ, bκ.repr (1 : κ) j • bκ j) =
          (1 : MvPolynomial (Fin 4) κ) := by
        rw [bκ.sum_repr, map_one]
      rw [map_sum] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [v, c1, Algebra.smul_def, map_mul]
    refine ⟨∑ j : Fin dκ, MvPolynomial.C (algebraMap K κ (c1 j)) *
        (Matrix.vecMul v MPκ.adjugate j), ?_⟩
    calc MvPolynomial.map (algebraMap K κ) G_v
        = MvPolynomial.map (algebraMap K κ) G_v * 1 := (mul_one _).symm
      _ = ∑ j : Fin dκ, MvPolynomial.C (algebraMap K κ (c1 j)) * (MPκ.det * v j) := by
          rw [← hc1, Finset.mul_sum, hdet]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin dκ, MvPolynomial.C (algebraMap K κ (c1 j)) *
            (Pbar * Matrix.vecMul v MPκ.adjugate j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := congrFun hadj j
          simpa [Pi.smul_apply, smul_eq_mul] using
            congrArg (MvPolynomial.C (algebraMap K κ (c1 j)) * ·) hj
      _ = Pbar * ∑ j : Fin dκ, MvPolynomial.C (algebraMap K κ (c1 j)) *
            Matrix.vecMul v MPκ.adjugate j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  -- Coprimality: no irreducible factor `r ∣ genericH * F_Z` divides `G_v`.
  have hGv_no_fac : ∀ r : MvPolynomial (Fin 4) K,
      Irreducible r → r ∣ FptSymbols.genericH * F_Z → ¬ (r ∣ G_v) := by
    intro r hr_irr hr_dvd hr_Gv
    let Jr : Ideal (MvPolynomial (Fin 4) K) := Ideal.span {r}
    have hr_prime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irr
    have : Jr.IsPrime := (Ideal.span_singleton_prime hr_irr.ne_zero).mpr hr_prime
    let Dr := MvPolynomial (Fin 4) K ⧸ Jr
    let πr : MvPolynomial (Fin 4) K →+* Dr := Ideal.Quotient.mk Jr
    have hdet0 : (MP.map πr).det = 0 := by
      have hmap_det : (MP.map πr).det = πr MP.det := by
        rw [Matrix.det_apply, Matrix.det_apply, map_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast,
          map_prod]
        rfl
      rw [hmap_det]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hr_Gv)
    obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    choose u hu using fun j : Fin dκ => Ideal.Quotient.mk_surjective (w j)
    have hex_j0 : ∃ j0 : Fin dκ, ¬ (r ∣ u j0) := by
      by_contra hall; push Not at hall
      apply hw_ne
      funext j
      rw [← hu j]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hall j))
    obtain ⟨j0, hj0⟩ := hex_j0
    have hrow_dvd : ∀ i : Fin dκ, r ∣ ∑ j : Fin dκ, MP i j * u j := by
      intro i
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      have hi := congrFun hMw i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi
      rw [map_sum, ← hi]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, hu j]
    choose t ht using hrow_dvd
    let U : MvPolynomial (Fin 4) κ :=
      ∑ j : Fin dκ, MvPolynomial.map (algebraMap K κ) (u j) * MvPolynomial.C (bκ j)
    have hPU_dvd : MvPolynomial.map (algebraMap K κ) r ∣ Pbar * U := by
      refine ⟨∑ i : Fin dκ, MvPolynomial.map (algebraMap K κ) (t i) * MvPolynomial.C (bκ i), ?_⟩
      calc Pbar * U
          = ∑ j : Fin dκ, MvPolynomial.map (algebraMap K κ) (u j) * (Pbar * MvPolynomial.C (bκ j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin dκ, MvPolynomial.map (algebraMap K κ) (u j) *
              (∑ i : Fin dκ, MvPolynomial.map (algebraMap K κ) (MP i j) * MvPolynomial.C (bκ i)) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hMP_id j]
        _ = ∑ i : Fin dκ, MvPolynomial.map (algebraMap K κ) (∑ j : Fin dκ, MP i j * u j) *
              MvPolynomial.C (bκ i) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = MvPolynomial.map (algebraMap K κ) r *
              ∑ i : Fin dκ, MvPolynomial.map (algebraMap K κ) (t i) * MvPolynomial.C (bκ i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [ht i, map_mul]; ring
    have hrκ_cop : IsRelPrime (MvPolynomial.map (algebraMap K κ) r) Pbar := by
      intro q hqr hqP
      by_contra hq_nu
      have hq_ne : q ≠ 0 := by
        rintro rfl
        have hrκ0 : MvPolynomial.map (algebraMap K κ) r = 0 := zero_dvd_iff.mp hqr
        have hinj : Function.Injective (MvPolynomial.map (σ := Fin 4) (algebraMap K κ)) :=
          MvPolynomial.map_injective _ (RingHom.injective (algebraMap K κ))
        exact hr_irr.ne_zero (hinj (hrκ0.trans (map_zero _).symm))
      obtain ⟨q₁, hq₁_irr, hq₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hq_nu hq_ne
      have hq₁_H0 : q₁ ∣ MvPolynomial.map (algebraMap K κ) (FptSymbols.genericH * F_Z) :=
        (hq₁_dvd.trans hqr).trans (map_dvd (MvPolynomial.map (algebraMap K κ)) hr_dvd)
      exact hPbar_no_fac q₁ hq₁_irr hq₁_H0 (hq₁_dvd.trans hqP)
    obtain ⟨V, hUV⟩ := hrκ_cop.dvd_of_dvd_mul_left hPU_dvd
    have hu_j0 : mapCoeff (bκ.coord j0) U = u j0 := by
      rw [map_sum, Finset.sum_eq_single j0]
      · rw [mapCoeff_map_mul]
        have h1 : mapCoeff (bκ.coord j0) (MvPolynomial.C (bκ j0)) = 1 := by
          ext e
          rw [coeff_mapCoeff, MvPolynomial.coeff_C, MvPolynomial.coeff_one]
          split_ifs with he
          · simp
          · rw [map_zero]
        rw [h1, mul_one]
      · intro j _ hne
        rw [mapCoeff_map_mul]
        have h0 : mapCoeff (bκ.coord j0) (MvPolynomial.C (bκ j)) = 0 := by
          ext e
          rw [coeff_mapCoeff, MvPolynomial.coeff_C, MvPolynomial.coeff_zero]
          split_ifs with he
          · exact (bκ.repr_self_apply j j0).trans (by simp [hne])
          · rw [map_zero]
        rw [h0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hcoeff_V := congrArg (mapCoeff (bκ.coord j0)) hUV
    rw [hu_j0, mapCoeff_map_mul] at hcoeff_V
    exact hj0 ⟨mapCoeff (bκ.coord j0) V, hcoeff_V⟩
  have hGv_ne : G_v ≠ 0 := by
    intro h0
    have hHF_nu : ¬ IsUnit (FptSymbols.genericH * F_Z) :=
      not_isUnit_of_homog_pos (genericH_isHomogeneous.mul F_Z_isHomogeneous) (by omega)
    obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hHF_nu
      (mul_ne_zero FptNormContactMap.genericH_ne_zero F_Z_ne_zero)
    exact hGv_no_fac r hr_irr hr_dvd (by rw [h0]; exact dvd_zero r)
  have hcop_H : IsRelPrime FptSymbols.genericH G_v := by
    intro r hrH hrG
    by_contra hr_nu
    have hr0 : r ≠ 0 := fun h0 => hGv_ne (zero_dvd_iff.mp (h0 ▸ hrG))
    obtain ⟨r₁, hr₁_irr, hr₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0
    exact hGv_no_fac r₁ hr₁_irr ((hr₁_dvd.trans hrH).trans (dvd_mul_right _ _)) (hr₁_dvd.trans hrG)
  have hcop_FZ : IsRelPrime F_Z G_v := by
    intro r hrF hrG
    by_contra hr_nu
    have hr0 : r ≠ 0 := fun h0 => hGv_ne (zero_dvd_iff.mp (h0 ▸ hrG))
    obtain ⟨r₁, hr₁_irr, hr₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0
    exact hGv_no_fac r₁ hr₁_irr ((hr₁_dvd.trans hrF).trans (dvd_mul_left _ _)) (hr₁_dvd.trans hrG)
  exact ⟨d, G_v, hd_ge, hd_pos, hGv_ne, hGv_hom, hcop_H, hcop_FZ, hGv_dvd⟩

/-- Extract a finite `Ov`-basis of `{P ∈ Ov[x]_9 | map ovToL P ∈ (Q2, h)}` as plain polynomials
in `MvPolynomial (Fin 4) Ov`, isolating `Submodule.basisOfPid` from nested submodule coercions. -/
private lemma exists_saturated_deg9_basis {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    {Q2 h : MvPolynomial (Fin 4) L}
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (ovToL : Localization.AtPrime p →+* L) :
    ∃ (r : ℕ) (b : Fin r → MvPolynomial (Fin 4) (Localization.AtPrime p)),
      (∀ i, (b i).IsHomogeneous 9) ∧
      (∀ i, MvPolynomial.map ovToL (b i) ∈ Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L))) ∧
      (∀ c : Fin r → Localization.AtPrime p, (∑ i, c i • b i = 0) → ∀ i, c i = 0) ∧
      (∀ P : MvPolynomial (Fin 4) (Localization.AtPrime p), P.IsHomogeneous 9 →
        MvPolynomial.map ovToL P ∈ Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L)) →
        ∃ c : Fin r → Localization.AtPrime p, P = ∑ i, c i • b i) := by
  have : p.IsPrime := hp
  let Ov := Localization.AtPrime p
  have : IsDiscreteValuationRing Ov :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp0 Ov
  let Vv := MvPolynomial.homogeneousSubmodule (Fin 4) Ov 9
  let IL : Ideal (MvPolynomial (Fin 4) L) := Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L))
  let Mv : Submodule Ov Vv :=
    { carrier := {P | MvPolynomial.map ovToL P.1 ∈ IL}
      add_mem' := fun {x y} hx hy => by
        show MvPolynomial.map ovToL (x.1 + y.1) ∈ IL
        rw [map_add]; exact IL.add_mem hx hy
      zero_mem' := by show MvPolynomial.map ovToL 0 ∈ IL; simp
      smul_mem' := fun c {x} hx => by
        show MvPolynomial.map ovToL (c • x.1) ∈ IL
        rw [smul_eq_C_mul, map_mul]; exact IL.mul_mem_left _ hx }
  obtain ⟨r, bM⟩ := Submodule.basisOfPid (homogBasis Ov 9) Mv
  refine ⟨r, fun i => (bM i).1.1,
    fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mp (bM i).1.2,
    fun i => (bM i).2, ?_, ?_⟩
  · intro c hc i
    have hM0 : ∑ j : Fin r, c j • bM j = 0 := by
      apply Subtype.ext; apply Subtype.ext
      have hval : (∑ j : Fin r, c j • bM j).1.1 = ∑ j : Fin r, c j • (bM j).1.1 := by
        simp [SetLike.val_smul]
      rw [hval, hc]; rfl
    have hrep := congrArg (bM.coord i) hM0
    rw [map_zero, map_sum] at hrep
    have hev : ∑ j : Fin r, bM.coord i (c j • bM j) = c i := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, Module.Basis.coord_apply, bM.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_smul, Module.Basis.coord_apply, bM.repr_self, Finsupp.single_eq_of_ne' hji,
          smul_eq_mul, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    exact hev.symm.trans hrep
  · intro P hP_hom hP_IL
    let Pv : Mv := ⟨⟨P, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hP_hom⟩, hP_IL⟩
    refine ⟨fun i => bM.repr Pv i, ?_⟩
    have h1 : (∑ i : Fin r, bM.repr Pv i • bM i).1.1 = P :=
      congrArg (fun z : Mv => z.1.1) (bM.sum_repr Pv)
    simp only [Submodule.coe_sum, SetLike.val_smul] at h1
    exact h1.symm

/-- The rank of the saturated degree-9 `Ov`-module is `169`. -/
private lemma exists_saturated_deg9_rank {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    {Q2 h : MvPolynomial (Fin 4) L}
    (hQ2 : Q2.IsHomogeneous 2) (hh : h.IsHomogeneous 3) (hcop : IsRelPrime Q2 h)
    (p : Ideal A) (hp : p.IsPrime)
    (ovToL : Localization.AtPrime p →+* L)
    (hovToL_comp : ∀ a : A, ovToL (algebraMap A (Localization.AtPrime p) a) = algebraMap A L a)
    (hovToL_inj : Function.Injective ovToL)
    {r : ℕ} (b : Fin r → MvPolynomial (Fin 4) (Localization.AtPrime p))
    (hb_hom : ∀ i, (b i).IsHomogeneous 9)
    (hb_IL : ∀ i, MvPolynomial.map ovToL (b i) ∈ Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L)))
    (hb_indep : ∀ c : Fin r → Localization.AtPrime p, (∑ i, c i • b i = 0) → ∀ i, c i = 0)
    (hb_span : ∀ P : MvPolynomial (Fin 4) (Localization.AtPrime p), P.IsHomogeneous 9 →
      MvPolynomial.map ovToL P ∈ Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L)) →
      ∃ c : Fin r → Localization.AtPrime p, P = ∑ i, c i • b i) :
    r = 169 := by
  classical
  have : p.IsPrime := hp
  let Ov := Localization.AtPrime p
  let IL : Ideal (MvPolynomial (Fin 4) L) := Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L))
  let I9L := idealDeg9Submodule Q2 h
  have hI9L_dim : Module.finrank L I9L = 169 := finrank_ideal_Q2_h_deg9 hQ2 hh hcop
  let mapL : Fin r → I9L := fun i => ⟨MvPolynomial.map ovToL (b i), (hb_hom i).map ovToL, hb_IL i⟩
  have hclear_L : ∀ x : L, ∃ (n d : Ov), d ≠ 0 ∧ ovToL d * x = ovToL n := by
    intro x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    dsimp only
    refine ⟨algebraMap A Ov a, algebraMap A Ov s.1, fun h0 => ?_, ?_⟩
    · have : algebraMap A L s.1 = 0 := by
        rw [← hovToL_comp s.1, show algebraMap A Ov s.1 = 0 from h0, map_zero]
      exact (nonZeroDivisors.ne_zero s.2) (IsFractionRing.injective A L (this.trans (map_zero _).symm))
    · rw [hovToL_comp, hovToL_comp]
      exact IsLocalization.mk'_spec' L a s
  have hbL_indep : LinearIndependent L mapL := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose n d hd hEq using fun i : Fin r => hclear_L (c i)
    let dAll : Ov := ∏ i : Fin r, d i
    have hsum0 : ∑ i : Fin r, ((∏ j ∈ Finset.univ.erase i, d j) * n i) • b i = 0 := by
      apply MvPolynomial.map_injective ovToL hovToL_inj
      rw [map_zero]
      have hhc : ∑ i : Fin r, MvPolynomial.C (c i) * MvPolynomial.map ovToL (b i) = 0 := by
        have h1 := congrArg Subtype.val hc
        rw [Submodule.coe_sum] at h1
        simpa [mapL, smul_eq_C_mul] using h1
      have hmul := congrArg (MvPolynomial.C (ovToL dAll) * ·) hhc
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
      congr 2
      have hsplit : dAll = d i * ∏ j ∈ Finset.univ.erase i, d j :=
        (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
      rw [hsplit, map_mul, map_mul]
      calc ovToL (∏ j ∈ Finset.univ.erase i, d j) * ovToL (n i)
          = ovToL (∏ j ∈ Finset.univ.erase i, d j) * (ovToL (d i) * c i) := by rw [← hEq i]
        _ = ovToL (d i) * ovToL (∏ j ∈ Finset.univ.erase i, d j) * c i := by ring
    have hcoords := hb_indep _ hsum0
    intro i
    have hi0 : (∏ j ∈ Finset.univ.erase i, d j) * n i = 0 := hcoords i
    have hprod_ne : ∏ j ∈ Finset.univ.erase i, d j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hd j
    have hni0 : n i = 0 := (mul_eq_zero.mp hi0).resolve_left hprod_ne
    have hdiL_ne : ovToL (d i) ≠ 0 := fun h0 => hd i (hovToL_inj (h0.trans (map_zero _).symm))
    have hmul0 := hEq i
    rw [hni0, map_zero] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left hdiL_ne
  have hbL_span : ⊤ ≤ Submodule.span L (Set.range mapL) := by
    intro P _
    let S := P.1.support
    choose n d hd hEq using fun e : S => hclear_L (P.1.coeff e.1)
    let dAll : Ov := ∏ e : S, d e
    have hdAll_ne : dAll ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hd e
    let PvPoly : MvPolynomial (Fin 4) Ov :=
      ∑ e : S, MvPolynomial.monomial e.1 ((∏ j ∈ Finset.univ.erase e, d j) * n e)
    have hPv_map : MvPolynomial.map ovToL PvPoly = MvPolynomial.C (ovToL dAll) * P.1 := by
      ext e
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_C_mul]
      by_cases he : e ∈ S
      · let e' : S := ⟨e, he⟩
        rw [Finset.sum_eq_single e']
        · simp only [MvPolynomial.coeff_monomial, show e'.1 = e from rfl, ↓reduceIte]
          have hsplit : dAll = d e' * ∏ j ∈ Finset.univ.erase e', d j :=
            (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ e')).symm
          rw [hsplit, map_mul, map_mul]
          calc ovToL (∏ j ∈ Finset.univ.erase e', d j) * ovToL (n e')
              = ovToL (∏ j ∈ Finset.univ.erase e', d j) * (ovToL (d e') * P.1.coeff e) := by
                rw [← hEq e']
            _ = ovToL (d e') * ovToL (∏ j ∈ Finset.univ.erase e', d j) * P.1.coeff e := by ring
        · intro j _ hne
          have hne' : j.1 ≠ e := fun h => hne (Subtype.ext h)
          simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]
        · intro j _
          have hne' : j.1 ≠ e := fun h => he (h ▸ j.2)
          simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
    have hPv_hom : PvPoly.IsHomogeneous 9 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro e _
      rw [isHomogeneous_iff_exp4Deg]
      intro m hm
      rw [MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hme
      · subst hme
        exact isHomogeneous_iff_exp4Deg.mp P.2.1 e.1 (MvPolynomial.mem_support_iff.mp e.2)
      · exact absurd rfl hm
    have hPv_IL : MvPolynomial.map ovToL PvPoly ∈ IL := by
      rw [hPv_map]; exact IL.mul_mem_left _ P.2.2
    obtain ⟨cPv, hcPv⟩ := hb_span PvPoly hPv_hom hPv_IL
    have hdL_ne : ovToL dAll ≠ 0 := fun h0 => hdAll_ne (hovToL_inj (h0.trans (map_zero _).symm))
    have hPeq : P = ∑ i : Fin r, ((ovToL dAll)⁻¹ * ovToL (cPv i)) • mapL i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      have h1 := congrArg (MvPolynomial.map ovToL) hcPv
      rw [hPv_map, map_sum] at h1
      have h2 := congrArg (MvPolynomial.C (ovToL dAll)⁻¹ * ·) h1
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdL_ne, map_one, one_mul, Finset.mul_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      change MvPolynomial.C (ovToL dAll)⁻¹ * MvPolynomial.map ovToL (cPv i • b i) =
        ((ovToL dAll)⁻¹ * ovToL (cPv i)) • MvPolynomial.map ovToL (b i)
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
    rw [hPeq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bL : Module.Basis (Fin r) L I9L := Module.Basis.mk hbL_indep hbL_span
  rw [← hI9L_dim, Module.finrank_eq_card_basis bL, Fintype.card_fin]

/-- Helper 2 for `exists_norm_poly_at_prime`: DVR saturation at degree 9 produces `Pv ∈ Ov[x]_9`
lying in `(Q2, h)` over `L` whose reduction mod `p` avoids every irreducible factor of
`map (genericH * F_Z)`. Parameterized over an abstract residue field `κ` to avoid quotient-field
typeclass diamonds. -/
private lemma exists_saturated_deg9_avoid {A L κ : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    [Field κ] [Algebra K κ] [FiniteDimensional K κ] [CharZero κ]
    {Q2 h : MvPolynomial (Fin 4) L}
    (hQ2 : Q2.IsHomogeneous 2) (hh : h.IsHomogeneous 3) (hcop : IsRelPrime Q2 h)
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (mkp : A →+* κ) (hmkp_surj : Function.Surjective mkp)
    (hmkp_ker : ∀ a : A, mkp a = 0 ↔ a ∈ p)
    (ovToL : Localization.AtPrime p →+* L)
    (hovToL_comp : ∀ a : A, ovToL (algebraMap A (Localization.AtPrime p) a) = algebraMap A L a)
    (redRing : Localization.AtPrime p →+* κ)
    (hred_comp : ∀ a : A, redRing (algebraMap A (Localization.AtPrime p) a) = mkp a) :
    ∃ Pv : MvPolynomial (Fin 4) (Localization.AtPrime p),
      Pv.IsHomogeneous 9 ∧
      MvPolynomial.map ovToL Pv ∈ Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L)) ∧
      ∀ q : MvPolynomial (Fin 4) κ, Irreducible q →
        q ∣ MvPolynomial.map (algebraMap K κ) (FptSymbols.genericH * F_Z) →
        ¬ (q ∣ MvPolynomial.map redRing Pv) := by
  classical
  have : p.IsPrime := hp
  let Ov := Localization.AtPrime p
  have : IsDiscreteValuationRing Ov :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp0 Ov
  let IL : Ideal (MvPolynomial (Fin 4) L) := Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L))
  have hovToL_inj : Function.Injective ovToL := by
    intro x y hxy
    obtain ⟨⟨a1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    obtain ⟨⟨a2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
    dsimp only at hxy ⊢
    have h1 := congrArg ovToL (IsLocalization.mk'_spec' Ov a1 s1)
    have h2 := congrArg ovToL (IsLocalization.mk'_spec' Ov a2 s2)
    rw [map_mul, hovToL_comp, hovToL_comp] at h1 h2
    have heq : algebraMap A L (a1 * s2.1) = algebraMap A L (a2 * s1.1) := by
      rw [map_mul, map_mul, ← h1, ← h2, hxy]; ring
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap A Ov) (by
      have := IsFractionRing.injective A L heq
      change s2.1 * a1 = s1.1 * a2
      rw [mul_comm, mul_comm s1.1, this])
  have hred_surj : Function.Surjective redRing := fun c => by
    obtain ⟨a, rfl⟩ := hmkp_surj c
    exact ⟨algebraMap A Ov a, hred_comp a⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
  have hker_red : ∀ x : Ov, redRing x = 0 ↔ ϖ ∣ x := by
    intro x
    have hmax : IsLocalRing.maximalIdeal Ov = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
    have hmem_max : redRing x = 0 ↔ x ∈ IsLocalRing.maximalIdeal Ov := by
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
      dsimp only
      have hspec := congrArg redRing (IsLocalization.mk'_spec' Ov a s)
      rw [map_mul, hred_comp, hred_comp] at hspec
      have hs_ne : mkp s.1 ≠ 0 := fun h0 => s.2 ((hmkp_ker s.1).mp h0)
      constructor
      · intro hx0
        rw [hx0, mul_zero] at hspec
        have hap : a ∈ p := (hmkp_ker a).mp hspec.symm
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Ov) (p := p)]
        have hmk : IsLocalization.mk' Ov a s =
            IsLocalization.mk' Ov 1 s * algebraMap A Ov a := by
          have h1 : IsLocalization.mk' Ov 1 s * algebraMap A Ov s.1 = 1 := by
            rw [mul_comm, IsLocalization.mk'_spec', map_one]
          calc IsLocalization.mk' Ov a s
              = (IsLocalization.mk' Ov 1 s * algebraMap A Ov s.1) * IsLocalization.mk' Ov a s := by
                rw [h1, one_mul]
            _ = IsLocalization.mk' Ov 1 s * (algebraMap A Ov s.1 * IsLocalization.mk' Ov a s) := by ring
            _ = IsLocalization.mk' Ov 1 s * algebraMap A Ov a := by rw [IsLocalization.mk'_spec']
        rw [hmk]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hap)
      · intro hxM
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Ov) (p := p)] at hxM
        have hap : a ∈ p := by
          have ha_mem : algebraMap A Ov a ∈ Ideal.map (algebraMap A Ov) p := by
            rw [← IsLocalization.mk'_spec' Ov a s]
            exact Ideal.mul_mem_left _ _ hxM
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Ov p a).mp
            (by rwa [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Ov) (p := p)])
        rw [(hmkp_ker a).mpr hap] at hspec
        exact (mul_eq_zero.mp hspec).resolve_left hs_ne
    rw [hmem_max, hmax, Ideal.mem_span_singleton]
  obtain ⟨r, b, hb_hom, hb_IL, hb_indep, hb_span⟩ := exists_saturated_deg9_basis (Q2 := Q2) (h := h) p hp hp0 ovToL
  have hr_eq : r = 169 :=
    exists_saturated_deg9_rank hQ2 hh hcop p hp ovToL hovToL_comp hovToL_inj b hb_hom hb_IL hb_indep hb_span
  -- Reduction mod `p` of `{b i}` is `κ`-linearly independent in `κ[x]_9`:
  let redVec : Fin r → MvPolynomial (Fin 4) κ := fun i => MvPolynomial.map redRing (b i)
  have hred_indep : ∀ c : Fin r → κ, (∑ i : Fin r, c i • redVec i = 0) → ∀ i, c i = 0 := by
    intro c hc
    choose a ha using fun i : Fin r => hred_surj (c i)
    let w : MvPolynomial (Fin 4) Ov := ∑ i : Fin r, a i • b i
    have hw_hom : w.IsHomogeneous 9 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      rw [smul_eq_C_mul]
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (a i)).mul (hb_hom i)
    have hw_IL : MvPolynomial.map ovToL w ∈ IL := by
      rw [map_sum]
      apply IL.sum_mem
      intro i _
      rw [smul_eq_C_mul, map_mul]
      exact IL.mul_mem_left _ (hb_IL i)
    have hw_mod : MvPolynomial.map redRing w = 0 := by
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      change MvPolynomial.map redRing (a i • b i) = c i • MvPolynomial.map redRing (b i)
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, MvPolynomial.map_C, ha i]
    have hcoeff_dvd : ∀ e, ∃ t : Ov, w.coeff e = ϖ * t := fun e =>
      (hker_red (w.coeff e)).mp (by
        have := congrArg (fun q : MvPolynomial (Fin 4) κ => q.coeff e) hw_mod
        simpa [MvPolynomial.coeff_map] using this)
    choose t ht using hcoeff_dvd
    let w'Poly : MvPolynomial (Fin 4) Ov := ∑ e ∈ w.support, MvPolynomial.monomial e (t e)
    have hw_eq : w = ϖ • w'Poly := by
      rw [smul_eq_C_mul]
      ext e
      conv_rhs =>
        rw [MvPolynomial.coeff_C_mul,
          show w'Poly = ∑ x ∈ w.support, MvPolynomial.monomial x (t x) from rfl,
          MvPolynomial.coeff_sum]
      by_cases he : e ∈ w.support
      · rw [Finset.sum_eq_single e]
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, ht e]
        · intro e' _ hne; simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
        · intro hnot; exact absurd he hnot
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]; exact MvPolynomial.notMem_support_iff.mp he
        · intro e' he'
          have hne : e' ≠ e := fun h => he (h ▸ he')
          simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
    have hw'_hom : w'Poly.IsHomogeneous 9 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro e he
      rw [isHomogeneous_iff_exp4Deg]
      intro m hm
      rw [MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hme
      · subst hme
        exact isHomogeneous_iff_exp4Deg.mp hw_hom e (MvPolynomial.mem_support_iff.mp he)
      · exact absurd rfl hm
    have hw'_mem : MvPolynomial.map ovToL w'Poly ∈ IL := by
      have hϖL_ne : ovToL ϖ ≠ 0 := fun h0 => hϖ.ne_zero (hovToL_inj (h0.trans (map_zero _).symm))
      have h1 : MvPolynomial.C (ovToL ϖ) * MvPolynomial.map ovToL w'Poly ∈ IL := by
        rw [← MvPolynomial.map_C, ← map_mul, ← smul_eq_C_mul, ← hw_eq]
        exact hw_IL
      have h2 := IL.mul_mem_left (MvPolynomial.C (ovToL ϖ)⁻¹) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hϖL_ne, map_one, one_mul] at h2
    obtain ⟨c', hc'⟩ := hb_span w'Poly hw'_hom hw'_mem
    have hsum_eq : ∑ i : Fin r, a i • b i = ∑ i : Fin r, (ϖ * c' i) • b i := by
      calc ∑ i : Fin r, a i • b i = w := rfl
        _ = ϖ • w'Poly := hw_eq
        _ = ϖ • ∑ i : Fin r, c' i • b i := by rw [hc']
        _ = ∑ i : Fin r, (ϖ * c' i) • b i := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_smul]
    have hdiff0 : ∑ i : Fin r, (a i - ϖ * c' i) • b i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hcoords := hb_indep _ hdiff0
    intro i
    have hai : a i = ϖ * c' i := sub_eq_zero.mp (hcoords i)
    rw [← ha i]
    exact (hker_red (a i)).mpr ⟨c' i, hai⟩
  -- Pick `cP : Fin r → κ` whose image `Φred cP` avoids every irreducible factor of `H0`.
  let Φred : (Fin r → κ) →ₗ[κ] MvPolynomial (Fin 4) κ :=
    { toFun := fun c => ∑ i : Fin r, c i • redVec i
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hΦred_inj : Function.Injective Φred := by
    intro c₁ c₂ h
    funext i
    apply sub_eq_zero.mp
    refine hred_indep (c₁ - c₂) ?_ i
    change Φred (c₁ - c₂) = 0
    rw [map_sub, h, sub_self]
  have hΦred_hom : ∀ c : Fin r → κ, (Φred c).IsHomogeneous 9 := by
    intro c
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    rw [smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (c i)).mul ((hb_hom i).map redRing)
  have hΦred_dim : Module.finrank κ (LinearMap.range Φred) = 169 := by
    rw [LinearMap.finrank_range_of_inj hΦred_inj, Module.finrank_fin_fun, hr_eq]
  let : StrongNormalizationMonoid (MvPolynomial (Fin 4) κ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let H0 : MvPolynomial (Fin 4) κ :=
    MvPolynomial.map (algebraMap K κ) (FptSymbols.genericH * F_Z)
  have hH0_ne : H0 ≠ 0 := by
    intro h0
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin 4) (algebraMap K κ)) :=
      MvPolynomial.map_injective _ (RingHom.injective (algebraMap K κ))
    exact mul_ne_zero FptNormContactMap.genericH_ne_zero F_Z_ne_zero (hinj (h0.trans (map_zero _).symm))
  have hH0_hom : H0.IsHomogeneous (6 + F_Z_deg) :=
    (genericH_isHomogeneous.mul F_Z_isHomogeneous).map (algebraMap K κ)
  let facs : Finset (MvPolynomial (Fin 4) κ) :=
    (UniqueFactorizationMonoid.normalizedFactors H0).toFinset
  let Uq : MvPolynomial (Fin 4) κ → Submodule κ (Fin r → κ) := fun q =>
    { carrier := {c | q ∣ Φred c}
      add_mem' := fun ha hb => by show q ∣ Φred _; rw [map_add]; exact dvd_add ha hb
      zero_mem' := by show q ∣ Φred 0; rw [map_zero]; exact dvd_zero q
      smul_mem' := fun k _ hx => by
        show q ∣ Φred _
        rw [map_smul, smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hx _ }
  have hUq_ne_top : ∀ q ∈ facs, Uq q ≠ ⊤ := by
    intro q hq htop
    have hq_mem : q ∈ UniqueFactorizationMonoid.normalizedFactors H0 := Multiset.mem_toFinset.mp hq
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
    have hq_dvd : q ∣ H0 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq_mem
    obtain ⟨e, hq_hom⟩ := isHomogeneous_of_dvd_homog hH0_hom hH0_ne hq_dvd
    have he1 : 1 ≤ e := deg_pos_of_irreducible_homog hq_hom hq_irr
    have hdim_le : Module.finrank κ (LinearMap.range Φred) ≤ 165 := by
      by_cases he9 : e ≤ 9
      · have : FiniteDimensional κ (MvPolynomial.homogeneousSubmodule (Fin 4) κ (9 - e)) :=
          Module.Finite.of_basis (homogBasis κ (9 - e))
        let μ : MvPolynomial.homogeneousSubmodule (Fin 4) κ (9 - e) →ₗ[κ] MvPolynomial (Fin 4) κ :=
          { toFun := fun g => g.1 * q
            map_add' := fun a b => by dsimp; ring
            map_smul' := fun k a => by dsimp; simp only [smul_eq_C_mul]; ring }
        have : FiniteDimensional κ (LinearMap.range μ) := Module.Finite.range μ
        have hW_le : LinearMap.range Φred ≤ LinearMap.range μ := by
          rintro _ ⟨c, rfl⟩
          have hq_c : q ∣ Φred c := by
            have : c ∈ Uq q := by rw [htop]; trivial
            exact this
          obtain ⟨u, hu⟩ := hq_c
          let u' := MvPolynomial.homogeneousComponent (9 - e) u
          have hu' : Φred c = u' * q := by
            have h1 := congrArg (MvPolynomial.homogeneousComponent 9) (hu.trans (mul_comm q u))
            rw [MvPolynomial.homogeneousComponent_eq_self (hΦred_hom c),
              homogeneousComponent_mul_of_homog hq_hom] at h1
            simp only [he9, ↓reduceIte] at h1
            exact h1
          exact ⟨⟨u', (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous _ _)⟩, hu'.symm⟩
        have h1 : Module.finrank κ (LinearMap.range Φred) ≤ Module.finrank κ (LinearMap.range μ) :=
          Submodule.finrank_mono hW_le
        have h2 : Module.finrank κ (LinearMap.range μ) ≤
            Module.finrank κ (MvPolynomial.homogeneousSubmodule (Fin 4) κ (9 - e)) :=
          LinearMap.finrank_range_le μ
        rw [finrank_homogeneousSubmodule] at h2
        have h3 : Nat.choose (9 - e + 3) 3 ≤ Nat.choose 11 3 :=
          Nat.choose_le_choose 3 (by omega)
        have h4 : Nat.choose 11 3 = 165 := by decide
        omega
      · have hW_bot : LinearMap.range Φred = ⊥ := by
          rw [eq_bot_iff]
          rintro _ ⟨c, rfl⟩
          have hq_c : q ∣ Φred c := by
            have : c ∈ Uq q := by rw [htop]; trivial
            exact this
          obtain ⟨u, hu⟩ := hq_c
          have h1 := congrArg (MvPolynomial.homogeneousComponent 9) (hu.trans (mul_comm q u))
          rw [MvPolynomial.homogeneousComponent_eq_self (hΦred_hom c),
            homogeneousComponent_mul_of_homog hq_hom] at h1
          simp only [he9, ↓reduceIte] at h1
          exact h1
        rw [hW_bot, finrank_bot]; omega
    omega
  have : Infinite κ := Infinite.of_injective (Nat.cast : ℕ → κ) Nat.cast_injective
  obtain ⟨cP, hcP_avoid⟩ := exists_notMem_finset_submodules facs Uq hUq_ne_top
  choose aP haP using fun i : Fin r => hred_surj (cP i)
  let Pv : MvPolynomial (Fin 4) Ov := ∑ i : Fin r, aP i • b i
  have hPv_hom : Pv.IsHomogeneous 9 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    rw [smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (aP i)).mul (hb_hom i)
  have hPv_IL : MvPolynomial.map ovToL Pv ∈ IL := by
    rw [map_sum]
    apply IL.sum_mem
    intro i _
    rw [smul_eq_C_mul, map_mul]
    exact IL.mul_mem_left _ (hb_IL i)
  have hPv_red : MvPolynomial.map redRing Pv = Φred cP := by
    change MvPolynomial.map redRing (∑ i : Fin r, aP i • b i) = ∑ i : Fin r, cP i • redVec i
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change MvPolynomial.map redRing (aP i • b i) = cP i • MvPolynomial.map redRing (b i)
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, MvPolynomial.map_C, haP i]
  refine ⟨Pv, hPv_hom, hPv_IL, ?_⟩
  intro q hq_irr hq_H0 hq_Pv
  rw [hPv_red] at hq_Pv
  obtain ⟨q', hq'_mem, hq'_assoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hH0_ne hq_irr hq_H0
  exact hcP_avoid q' (Multiset.mem_toFinset.mpr hq'_mem) (hq'_assoc.symm.dvd.trans hq_Pv)

/-- Abstract-residue-field core of `exists_norm_poly_at_prime`. -/
private lemma exists_norm_poly_at_prime_field {A L κ : Type*} [CommRing A] [IsDedekindDomain A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    [Field κ] [Algebra K κ] [FiniteDimensional K κ] [CharZero κ]
    {Q2 h : MvPolynomial (Fin 4) L}
    (hQ2 : Q2.IsHomogeneous 2) (hh : h.IsHomogeneous 3) (hcop : IsRelPrime Q2 h)
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (mkp : A →+* κ) (hmkp_surj : Function.Surjective mkp)
    (hmkp_ker : ∀ a : A, mkp a = 0 ↔ a ∈ p) :
    ∃ (d : ℕ) (G_v : MvPolynomial (Fin 4) K) (s_v : A) (tildeG_v : MvPolynomial (Fin 4) A),
      0 < d ∧ G_v ≠ 0 ∧ G_v.IsHomogeneous d ∧
      IsRelPrime FptSymbols.genericH G_v ∧ IsRelPrime F_Z G_v ∧
      s_v ∉ p ∧ tildeG_v.IsHomogeneous d ∧
      MvPolynomial.map (algebraMap A L) tildeG_v ∈
        Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L)) ∧
      MvPolynomial.map mkp tildeG_v =
        MvPolynomial.C (mkp s_v) * MvPolynomial.map (algebraMap K κ) G_v := by
  classical
  have : p.IsPrime := hp
  let Ov := Localization.AtPrime p
  have huL : ∀ y : p.primeCompl, IsUnit (algebraMap A L y.1) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      (nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors y.2))
        (IsFractionRing.injective A L (h0.trans (map_zero _).symm))
  let ovToL : Ov →+* L := IsLocalization.lift huL
  have huκ : ∀ y : p.primeCompl, IsUnit (mkp y.1) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 => y.2 ((hmkp_ker y.1).mp h0)
  let redRing : Ov →+* κ := IsLocalization.lift huκ
  have hred_surj : Function.Surjective redRing := fun c => by
    obtain ⟨a, rfl⟩ := hmkp_surj c
    exact ⟨algebraMap A Ov a, IsLocalization.lift_eq huκ a⟩
  obtain ⟨Pv, hPv_hom, hPv_IL, hPv_avoid⟩ := exists_saturated_deg9_avoid hQ2 hh hcop p hp hp0
    mkp hmkp_surj hmkp_ker ovToL (fun a => IsLocalization.lift_eq huL a)
    redRing (fun a => IsLocalization.lift_eq huκ a)
  let Pbar : MvPolynomial (Fin 4) κ := MvPolynomial.map redRing Pv
  have hPbar_hom : Pbar.IsHomogeneous 9 := hPv_hom.map redRing
  obtain ⟨d, G_v, hd9, hd_pos, hGv_ne, hGv_hom, hcop_H, hcop_FZ, hGv_dvd⟩ :=
    exists_norm_poly_of_avoid Pbar hPbar_hom hPv_avoid
  -- Lift `G_v = Pbar * Q'` to `Glift ∈ Ov[x]_d ∩ IL`, then clear denominators to `tildeG_v ∈ A[x]_d`.
  obtain ⟨Qκ, hQκ⟩ := hGv_dvd
  let Qκ' : MvPolynomial (Fin 4) κ := MvPolynomial.homogeneousComponent (d - 9) Qκ
  have hQκ'_eq : MvPolynomial.map (algebraMap K κ) G_v = Pbar * Qκ' := by
    have h1 := congrArg (MvPolynomial.homogeneousComponent d) (hQκ.trans (mul_comm Pbar Qκ))
    rw [MvPolynomial.homogeneousComponent_eq_self (hGv_hom.map (algebraMap K κ)),
      homogeneousComponent_mul_of_homog hPbar_hom] at h1
    simp only [hd9, ↓reduceIte] at h1
    rw [h1, mul_comm]
  choose liftQ hliftQ using fun e : Qκ'.support => hred_surj (Qκ'.coeff e.1)
  let Qv : MvPolynomial (Fin 4) Ov :=
    ∑ e : Qκ'.support, MvPolynomial.monomial e.1 (liftQ e)
  have hQv_hom : Qv.IsHomogeneous (d - 9) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro e _
    rw [isHomogeneous_iff_exp4Deg]
    intro m hm
    rw [MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with hme
    · subst hme
      exact isHomogeneous_iff_exp4Deg.mp (MvPolynomial.homogeneousComponent_isHomogeneous (d - 9) Qκ)
        e.1 (MvPolynomial.mem_support_iff.mp e.2)
    · exact absurd rfl hm
  have hQv_red : MvPolynomial.map redRing Qv = Qκ' := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, map_sum]
    by_cases he : e ∈ Qκ'.support
    · rw [Finset.sum_eq_single (⟨e, he⟩ : Qκ'.support)]
      · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, hliftQ ⟨e, he⟩]
      · intro j _ hne
        have hne' : j.1 ≠ e := fun h => hne (Subtype.ext h)
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp he).symm
      · intro j _
        have hne' : j.1 ≠ e := fun h => he (h ▸ j.2)
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
  let Glift : MvPolynomial (Fin 4) Ov := Pv * Qv
  have hGlift_hom : Glift.IsHomogeneous d := by
    have h1 := hPv_hom.mul hQv_hom
    rwa [show 9 + (d - 9) = d by omega] at h1
  have hGlift_red : MvPolynomial.map redRing Glift = MvPolynomial.map (algebraMap K κ) G_v := by
    rw [map_mul, hQv_red, hQκ'_eq]
  have hGlift_IL : MvPolynomial.map ovToL Glift ∈ Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L)) := by
    rw [map_mul]; exact Ideal.mul_mem_right _ _ hPv_IL
  have hmk : ∀ x : Ov, ∃ (n : A) (s : p.primeCompl),
      algebraMap A Ov s.1 * x = algebraMap A Ov n := by
    intro x
    obtain ⟨⟨n, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    exact ⟨n, s, IsLocalization.mk'_spec' Ov n s⟩
  let SG := Glift.support
  choose nG dG hEqG using fun e : SG => hmk (Glift.coeff e.1)
  let sSub : p.primeCompl := ∏ e : SG, dG e
  let tildeG_v : MvPolynomial (Fin 4) A :=
    ∑ e : SG, MvPolynomial.monomial e.1 ((∏ j ∈ Finset.univ.erase e, (dG j).1) * nG e)
  have htilde_hom : tildeG_v.IsHomogeneous d := by
    apply MvPolynomial.IsHomogeneous.sum
    intro e _
    rw [isHomogeneous_iff_exp4Deg]
    intro m hm
    rw [MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with hme
    · subst hme
      exact isHomogeneous_iff_exp4Deg.mp hGlift_hom e.1 (MvPolynomial.mem_support_iff.mp e.2)
    · exact absurd rfl hm
  have htilde_Ov : MvPolynomial.map (algebraMap A Ov) tildeG_v =
      MvPolynomial.C (algebraMap A Ov sSub.1) * Glift := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ SG
    · let e' : SG := ⟨e, he⟩
      rw [Finset.sum_eq_single e']
      · simp only [MvPolynomial.coeff_monomial, show e'.1 = e from rfl, ↓reduceIte]
        have hs1 : sSub.1 = ∏ j : SG, (dG j).1 := by simp [sSub]
        have hsplit : ∏ j : SG, (dG j).1 = (dG e').1 * ∏ j ∈ Finset.univ.erase e', (dG j).1 :=
          (Finset.mul_prod_erase Finset.univ (fun j => (dG j).1) (Finset.mem_univ e')).symm
        rw [hs1, hsplit, map_mul, map_mul]
        calc algebraMap A Ov (∏ j ∈ Finset.univ.erase e', (dG j).1) * algebraMap A Ov (nG e')
            = algebraMap A Ov (∏ j ∈ Finset.univ.erase e', (dG j).1) *
              (algebraMap A Ov (dG e').1 * Glift.coeff e) := by rw [← hEqG e']
          _ = algebraMap A Ov (dG e').1 *
              algebraMap A Ov (∏ j ∈ Finset.univ.erase e', (dG j).1) * Glift.coeff e := by ring
      · intro j _ hne
        have hne' : j.1 ≠ e := fun h => hne (Subtype.ext h)
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]
      · intro j _
        have hne' : j.1 ≠ e := fun h => he (h ▸ j.2)
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte, map_zero]
  have htilde_IL : MvPolynomial.map (algebraMap A L) tildeG_v ∈
      Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L)) := by
    have hcomp : ovToL.comp (algebraMap A Ov) = algebraMap A L := by
      ext a; exact IsLocalization.lift_eq huL a
    rw [← hcomp, ← MvPolynomial.map_map, htilde_Ov, map_mul]
    exact Ideal.mul_mem_left _ _ hGlift_IL
  have htilde_mod : MvPolynomial.map mkp tildeG_v =
      MvPolynomial.C (mkp sSub.1) * MvPolynomial.map (algebraMap K κ) G_v := by
    have hcomp : redRing.comp (algebraMap A Ov) = mkp := by
      ext a; exact IsLocalization.lift_eq huκ a
    conv_lhs => rw [← hcomp]
    rw [← MvPolynomial.map_map, htilde_Ov, map_mul, MvPolynomial.map_C,
      IsLocalization.lift_eq huκ sSub.1, hGlift_red]
  exact ⟨d, G_v, sSub.1, tildeG_v, hd_pos, hGv_ne, hGv_hom, hcop_H, hcop_FZ,
    sSub.2, htilde_hom, htilde_IL, htilde_mod⟩

/-- **Norm Polynomial & Global Chart Lift at a Single Bad Prime Ideal:**
For any Dedekind domain `A` finite over `Polynomial K` with fraction field `L`, coprime
homogeneous generators `Q2` (deg 2) and `h` (deg 3) over `L`, and any nonzero prime ideal `p` of `A`,
there exist:
- degree `d > 0` and homogeneous `G_v ∈ K[x]_d` coprime to `genericH` and `F_Z`,
- `s_v ∈ A \ p` and homogeneous `tildeG_v ∈ A[x]_d` lying in `(Q2, h)` over `L`,
- such that `tildeG_v ≡ s_v • G_v (mod p)`. -/
theorem exists_norm_poly_at_prime {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    {Q2 h : MvPolynomial (Fin 4) L}
    (hQ2 : Q2.IsHomogeneous 2) (hh : h.IsHomogeneous 3) (hcop : IsRelPrime Q2 h)
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    ∃ (d : ℕ) (G_v : MvPolynomial (Fin 4) K) (s_v : A) (tildeG_v : MvPolynomial (Fin 4) A),
      0 < d ∧ G_v ≠ 0 ∧ G_v.IsHomogeneous d ∧
      IsRelPrime FptSymbols.genericH G_v ∧ IsRelPrime F_Z G_v ∧
      s_v ∉ p ∧ tildeG_v.IsHomogeneous d ∧
      MvPolynomial.map (algebraMap A L) tildeG_v ∈
        Ideal.span ({Q2, h} : Set (MvPolynomial (Fin 4) L)) ∧
      MvPolynomial.map (Ideal.Quotient.mk p) tildeG_v =
        MvPolynomial.C (Ideal.Quotient.mk p s_v) *
          MvPolynomial.map (algebraMap K (A ⧸ p)) G_v := by
  have : p.IsPrime := hp
  have : p.IsMaximal := hp.isMaximal hp0
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  have : FiniteDimensional K (A ⧸ p) := finiteDimensional_quotient_of_finite_poly p hp hp0
  have : CharZero (A ⧸ p) :=
    charZero_of_ringHom_injective (algebraMap K (A ⧸ p))
      (RingHom.injective (algebraMap K (A ⧸ p)))
  exact exists_norm_poly_at_prime_field hQ2 hh hcop p hp hp0
    (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    (fun _ => Ideal.Quotient.eq_zero_iff_mem)

end NormPolyAtPrime

section BadLocusPackageProof

/-- In any integral domain `A` integral over `Polynomial K` (with injective structure map),
the image of `Polynomial.X` is not a unit. -/
private lemma not_isUnit_algebraMap_X {A : Type*} [CommRing A] [IsDomain A]
    [Algebra (Polynomial K) A] [Module.Finite (Polynomial K) A]
    (hinj : Function.Injective (algebraMap (Polynomial K) A)) :
    ¬ IsUnit (algebraMap (Polynomial K) A Polynomial.X) := by
  rintro ⟨u, hu⟩
  let y : A := u⁻¹.1
  have hXy : algebraMap (Polynomial K) A Polynomial.X * y = 1 := by
    rw [← hu]; exact u.mul_inv
  obtain ⟨f, hf_monic, hf_eval⟩ := Algebra.IsIntegral.isIntegral (R := Polynomial K) y
  let d := f.natDegree
  have hsum := Polynomial.aeval_eq_sum_range (p := f) y
  have hf_aeval : Polynomial.aeval y f = 0 := hf_eval
  rw [hf_aeval] at hsum
  have hmul := congrArg (algebraMap (Polynomial K) A (Polynomial.X ^ d) * ·) hsum.symm
  rw [mul_zero, Finset.mul_sum, Finset.sum_range_succ] at hmul
  have hlead : algebraMap (Polynomial K) A (Polynomial.X ^ d) * (f.coeff d • y ^ d) = 1 := by
    rw [show f.coeff d = 1 from hf_monic.leadingCoeff, Algebra.smul_def, map_one, one_mul,
      map_pow, ← mul_pow, hXy, one_pow]
  rw [hlead] at hmul
  have htail : ∑ i ∈ Finset.range d,
      algebraMap (Polynomial K) A (Polynomial.X ^ d) * (f.coeff i • y ^ i) =
      algebraMap (Polynomial K) A (Polynomial.X *
        ∑ i ∈ Finset.range d, f.coeff i * Polynomial.X ^ (d - 1 - i)) := by
    rw [map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    rw [Algebra.smul_def, map_mul]
    have hsplit : (Polynomial.X : Polynomial K) ^ d =
        Polynomial.X * Polynomial.X ^ (d - 1 - i) * Polynomial.X ^ i := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    calc algebraMap (Polynomial K) A (Polynomial.X ^ d) *
          (algebraMap (Polynomial K) A (f.coeff i) * y ^ i)
        = algebraMap (Polynomial K) A Polynomial.X *
            algebraMap (Polynomial K) A (Polynomial.X ^ (d - 1 - i)) *
            algebraMap (Polynomial K) A (f.coeff i) *
            ((algebraMap (Polynomial K) A Polynomial.X * y) ^ i) := by
            rw [hsplit, map_mul, map_mul, map_pow _ Polynomial.X i, mul_pow]; ring
      _ = algebraMap (Polynomial K) A Polynomial.X *
            (algebraMap (Polynomial K) A (f.coeff i) *
              algebraMap (Polynomial K) A (Polynomial.X ^ (d - 1 - i))) := by
            rw [hXy, one_pow, mul_one]; ring
  rw [htail] at hmul
  have hpoly : Polynomial.X * (∑ i ∈ Finset.range d, f.coeff i * Polynomial.X ^ (d - 1 - i)) + 1 = 0 := by
    apply hinj
    rw [map_add, map_one, map_zero]
    exact hmul
  have h0 := congrArg (Polynomial.eval (0 : K)) hpoly
  simp at h0

private lemma not_isUnit_tO0 : ¬ IsUnit tO0 := by
  have hinj : Function.Injective (algebraMap (Polynomial K) O0Ring) := by
    intro f g hfg
    have h1 := congrArg (algebraMap O0Ring LGamma) hfg
    rw [← IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma,
      ← IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma] at h1
    exact tParamL_transcendental h1
  exact not_isUnit_algebraMap_X hinj

private lemma not_isUnit_sOpen : ¬ IsUnit sOpen := by
  intro hu
  obtain ⟨a, ha⟩ := sOpen_div_tParam
  have hs_eq : sOpen = a * tO0 := by
    apply o0_algebraMap_injective
    rw [map_mul, algebraMap_tO0, ha]
  rw [hs_eq] at hu
  exact not_isUnit_tO0 (isUnit_of_mul_isUnit_right hu)

/-- Finite set of prime ideals of a Dedekind domain `A` containing a nonzero element `x`. -/
private def primesContaining {A : Type*} [CommRing A] [IsDedekindDomain A]
    (x : A) : Finset (Ideal A) :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).toFinset

private lemma mem_primesContaining_iff {A : Type*} [CommRing A] [IsDedekindDomain A]
    {x : A} (hx : x ≠ 0) (p : Ideal A) :
    p ∈ primesContaining x ↔ p.IsPrime ∧ x ∈ p := by
  have hsp_ne : Ideal.span ({x} : Set A) ≠ 0 := by
    rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hx
  constructor
  · intro hp
    have hmem := Multiset.mem_toFinset.mp hp
    have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem
    have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hdvd : p ∣ Ideal.span {x} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    have hle : Ideal.span {x} ≤ p := Ideal.dvd_iff_le.mp hdvd
    exact ⟨Ideal.isPrime_of_prime hprime, hle (Ideal.subset_span rfl)⟩
  · rintro ⟨hp_prime, hx_mem⟩
    have hp_ne : p ≠ ⊥ := fun h0 => hx (Ideal.mem_bot.mp (h0 ▸ hx_mem))
    have hprime : Prime p := Ideal.prime_of_isPrime hp_ne hp_prime
    have hdvd : p ∣ Ideal.span {x} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hsp_ne hprime.irreducible hdvd
    have hqp : q = p := by
      obtain ⟨u, hu⟩ := hq_assoc
      have hu1 : (u : Ideal A) = 1 := by
        rw [Ideal.one_eq_top]
        exact Ideal.isUnit_iff.mp u.isUnit
      rw [← hu, hu1, mul_one]
    rw [← hqp]
    exact Multiset.mem_toFinset.mpr hq_mem

private lemma primesContaining_nonempty {A : Type*} [CommRing A] [IsDedekindDomain A]
    {x : A} (hx : x ≠ 0) (hnu : ¬ IsUnit x) :
    (primesContaining x).Nonempty := by
  have hne : Ideal.span ({x} : Set A) ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hnu
  obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨m, (mem_primesContaining_iff hx m).mpr ⟨hm_max.isPrime, hle (Ideal.subset_span rfl)⟩⟩

private lemma prod_isHomogeneous {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) R) (d : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (d i)) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 4) R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma prod_isRelPrime {k ι : Type*} [Field k] (s : Finset ι)
    {a : MvPolynomial (Fin 4) k} (f : ι → MvPolynomial (Fin 4) k)
    (hf : ∀ i ∈ s, IsRelPrime a (f i)) :
    IsRelPrime a (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRelPrime_one_right
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul_right
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private def Q2_LInf : MvPolynomial (Fin 4) LGammaInf :=
  MvPolynomial.map lGammaEquivInf.toRingHom Q2_L

private def h_LInf : MvPolynomial (Fin 4) LGammaInf :=
  MvPolynomial.map lGammaEquivInf.toRingHom h_L

private lemma lGammaEquivInf_symm_comp :
    lGammaEquivInf.symm.toRingHom.comp lGammaEquivInf.toRingHom = RingHom.id LGamma := by
  ext x; exact lGammaEquivInf.symm_apply_apply x

private lemma lGammaEquivInf_comp_symm :
    lGammaEquivInf.toRingHom.comp lGammaEquivInf.symm.toRingHom = RingHom.id LGammaInf := by
  ext x; exact lGammaEquivInf.apply_symm_apply x

private lemma isRelPrime_Q2_LInf_h_LInf : IsRelPrime Q2_LInf h_LInf := by
  intro r hrQ hrh
  have hrQ' : MvPolynomial.map lGammaEquivInf.symm.toRingHom r ∣ Q2_L := by
    have h1 := map_dvd (MvPolynomial.map lGammaEquivInf.symm.toRingHom) hrQ
    rwa [Q2_LInf, MvPolynomial.map_map, lGammaEquivInf_symm_comp, MvPolynomial.map_id] at h1
  have hrh' : MvPolynomial.map lGammaEquivInf.symm.toRingHom r ∣ h_L := by
    have h1 := map_dvd (MvPolynomial.map lGammaEquivInf.symm.toRingHom) hrh
    rwa [h_LInf, MvPolynomial.map_map, lGammaEquivInf_symm_comp, MvPolynomial.map_id] at h1
  have h1 : IsUnit (MvPolynomial.map lGammaEquivInf.symm.toRingHom r) :=
    isRelPrime_Q2_L_h_L hrQ' hrh'
  have h2 := h1.map (MvPolynomial.map lGammaEquivInf.toRingHom)
  rwa [MvPolynomial.map_map, lGammaEquivInf_comp_symm, MvPolynomial.map_id] at h2

private lemma mod_eq_congr {A : Type*} [CommRing A] [Algebra K A]
    {I₁ I₂ : Ideal A} (hI : I₁ = I₂) (P : MvPolynomial (Fin 4) A)
    (s : A) (G' : MvPolynomial (Fin 4) K)
    (h : MvPolynomial.map (Ideal.Quotient.mk I₁) P =
      MvPolynomial.C (Ideal.Quotient.mk I₁ s) * MvPolynomial.map (algebraMap K (A ⧸ I₁)) G') :
    MvPolynomial.map (Ideal.Quotient.mk I₂) P =
      MvPolynomial.C (Ideal.Quotient.mk I₂ s) * MvPolynomial.map (algebraMap K (A ⧸ I₂)) G' := by
  subst hI; exact h

private def blP0 : Finset (Ideal O0Ring) := primesContaining sOpen
private def blPInf : Finset (Ideal OInfRing) := primesContaining tOInf
private def blN0 : ℕ := blP0.card
private def blNInf : ℕ := blPInf.card

private def blE0 : Fin blN0 ≃ blP0 :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe blP0)).symm

private def blEInf : Fin blNInf ≃ blPInf :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe blPInf)).symm

private lemma blHp0_spec (i : Fin blN0) : (blE0 i).1.IsPrime ∧ (blE0 i).1 ≠ ⊥ := by
  have h := (mem_primesContaining_iff sOpen_ne_zero (blE0 i).1).mp (blE0 i).2
  exact ⟨h.1, fun hb => sOpen_ne_zero (Ideal.mem_bot.mp (hb ▸ h.2))⟩

private lemma blHpInf_spec (j : Fin blNInf) : (blEInf j).1.IsPrime ∧ (blEInf j).1 ≠ ⊥ := by
  have h := (mem_primesContaining_iff tOInf_ne_zero (blEInf j).1).mp (blEInf j).2
  exact ⟨h.1, fun hb => tOInf_ne_zero (Ideal.mem_bot.mp (hb ▸ h.2))⟩

private lemma blHex0 (i : Fin blN0) :
    ∃ (d : ℕ) (G_v : MvPolynomial (Fin 4) K) (s_v : O0Ring) (tildeG_v : MvPolynomial (Fin 4) O0Ring),
      0 < d ∧ G_v ≠ 0 ∧ G_v.IsHomogeneous d ∧
      IsRelPrime FptSymbols.genericH G_v ∧ IsRelPrime F_Z G_v ∧
      s_v ∉ (blE0 i).1 ∧ tildeG_v.IsHomogeneous d ∧
      MvPolynomial.map (algebraMap O0Ring LGamma) tildeG_v ∈
        Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) ∧
      MvPolynomial.map (Ideal.Quotient.mk (blE0 i).1) tildeG_v =
        MvPolynomial.C (Ideal.Quotient.mk (blE0 i).1 s_v) *
          MvPolynomial.map (algebraMap K (O0Ring ⧸ (blE0 i).1)) G_v :=
  exists_norm_poly_at_prime (A := O0Ring) (L := LGamma)
    (polyQ2_isHomogeneous _) (polyCurveH_isHomogeneous _) isRelPrime_Q2_L_h_L
    (blE0 i).1 (blHp0_spec i).1 (blHp0_spec i).2

private lemma blHexInf (j : Fin blNInf) :
    ∃ (d : ℕ) (G_v : MvPolynomial (Fin 4) K) (s_v : OInfRing) (tildeG_v : MvPolynomial (Fin 4) OInfRing),
      0 < d ∧ G_v ≠ 0 ∧ G_v.IsHomogeneous d ∧
      IsRelPrime FptSymbols.genericH G_v ∧ IsRelPrime F_Z G_v ∧
      s_v ∉ (blEInf j).1 ∧ tildeG_v.IsHomogeneous d ∧
      MvPolynomial.map (algebraMap OInfRing LGammaInf) tildeG_v ∈
        Ideal.span ({Q2_LInf, h_LInf} : Set (MvPolynomial (Fin 4) LGammaInf)) ∧
      MvPolynomial.map (Ideal.Quotient.mk (blEInf j).1) tildeG_v =
        MvPolynomial.C (Ideal.Quotient.mk (blEInf j).1 s_v) *
          MvPolynomial.map (algebraMap K (OInfRing ⧸ (blEInf j).1)) G_v :=
  exists_norm_poly_at_prime (A := OInfRing) (L := LGammaInf)
    ((polyQ2_isHomogeneous _).map _) ((polyCurveH_isHomogeneous _).map _)
    isRelPrime_Q2_LInf_h_LInf (blEInf j).1 (blHpInf_spec j).1 (blHpInf_spec j).2

private def blDeg0 (i : Fin blN0) : ℕ := Classical.choose (blHex0 i)
private def blG0 (i : Fin blN0) : MvPolynomial (Fin 4) K :=
  Classical.choose (Classical.choose_spec (blHex0 i))
private def blS0 (i : Fin blN0) : O0Ring :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (blHex0 i)))
private def blTildeG0 (i : Fin blN0) : MvPolynomial (Fin 4) O0Ring :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (blHex0 i))))

private lemma blHspec0 (i : Fin blN0) :
    0 < blDeg0 i ∧ blG0 i ≠ 0 ∧ (blG0 i).IsHomogeneous (blDeg0 i) ∧
    IsRelPrime FptSymbols.genericH (blG0 i) ∧ IsRelPrime F_Z (blG0 i) ∧
    blS0 i ∉ (blE0 i).1 ∧ (blTildeG0 i).IsHomogeneous (blDeg0 i) ∧
    MvPolynomial.map (algebraMap O0Ring LGamma) (blTildeG0 i) ∈
      Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) ∧
    MvPolynomial.map (Ideal.Quotient.mk (blE0 i).1) (blTildeG0 i) =
      MvPolynomial.C (Ideal.Quotient.mk (blE0 i).1 (blS0 i)) *
        MvPolynomial.map (algebraMap K (O0Ring ⧸ (blE0 i).1)) (blG0 i) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (blHex0 i))))

private def blDegInf (j : Fin blNInf) : ℕ := Classical.choose (blHexInf j)
private def blGInf (j : Fin blNInf) : MvPolynomial (Fin 4) K :=
  Classical.choose (Classical.choose_spec (blHexInf j))
private def blSInf (j : Fin blNInf) : OInfRing :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (blHexInf j)))
private def blTildeGInf (j : Fin blNInf) : MvPolynomial (Fin 4) OInfRing :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (blHexInf j))))

private lemma blHspecInf (j : Fin blNInf) :
    0 < blDegInf j ∧ blGInf j ≠ 0 ∧ (blGInf j).IsHomogeneous (blDegInf j) ∧
    IsRelPrime FptSymbols.genericH (blGInf j) ∧ IsRelPrime F_Z (blGInf j) ∧
    blSInf j ∉ (blEInf j).1 ∧ (blTildeGInf j).IsHomogeneous (blDegInf j) ∧
    MvPolynomial.map (algebraMap OInfRing LGammaInf) (blTildeGInf j) ∈
      Ideal.span ({Q2_LInf, h_LInf} : Set (MvPolynomial (Fin 4) LGammaInf)) ∧
    MvPolynomial.map (Ideal.Quotient.mk (blEInf j).1) (blTildeGInf j) =
      MvPolynomial.C (Ideal.Quotient.mk (blEInf j).1 (blSInf j)) *
        MvPolynomial.map (algebraMap K (OInfRing ⧸ (blEInf j).1)) (blGInf j) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (blHexInf j))))

private def blG : MvPolynomial (Fin 4) K := (∏ i : Fin blN0, blG0 i) * (∏ j : Fin blNInf, blGInf j)
private def blGDeg : ℕ := (∑ i : Fin blN0, blDeg0 i) + (∑ j : Fin blNInf, blDegInf j)

private lemma blGDeg_pos : 0 < blGDeg := by
  have hP0_ne : blP0.Nonempty := primesContaining_nonempty sOpen_ne_zero not_isUnit_sOpen
  have hn0_pos : 0 < blN0 := Finset.card_pos.mpr hP0_ne
  let i0 : Fin blN0 := ⟨0, hn0_pos⟩
  have h1 : blDeg0 i0 ≤ ∑ i : Fin blN0, blDeg0 i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
  have h2 : 0 < blDeg0 i0 := (blHspec0 i0).1
  dsimp [blGDeg]; omega

private lemma blTildeG0_mem_ideal_R1 (i : Fin blN0) :
    MvPolynomial.map (algebraMap O0Ring R1) (blTildeG0 i) ∈
      Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1)) := by
  obtain ⟨A, B, _, _, hAB⟩ := mem_ideal_Q2_h_R1_of_mem_ideal_L
    (MvPolynomial.map (algebraMap O0Ring R1) (blTildeG0 i))
    ((blHspec0 i).2.2.2.2.2.2.1.map _) (by
      rw [MvPolynomial.map_map]
      have hcomp : r1ToLGamma.comp (algebraMap O0Ring R1) = algebraMap O0Ring LGamma := by
        ext a; exact r1ToLGamma_algebraMap a
      rw [hcomp]
      exact (blHspec0 i).2.2.2.2.2.2.2.1)
  rw [Ideal.mem_span_pair]; exact ⟨A, B, hAB.symm⟩

private lemma blTildeGInf_mem_ideal_R1 (j : Fin blNInf) :
    MvPolynomial.map oInfToR1.toRingHom (blTildeGInf j) ∈
      Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1)) := by
  obtain ⟨A, B, _, _, hAB⟩ := mem_ideal_Q2_h_R1_of_mem_ideal_L
    (MvPolynomial.map oInfToR1.toRingHom (blTildeGInf j))
    ((blHspecInf j).2.2.2.2.2.2.1.map _) (by
      rw [MvPolynomial.map_map]
      have hcomp : r1ToLGamma.comp oInfToR1.toRingHom =
          lGammaEquivInf.symm.toRingHom.comp (algebraMap OInfRing LGammaInf) := by
        ext y; exact r1ToLGamma_oInfToR1 y
      rw [hcomp, ← MvPolynomial.map_map]
      have hmem := (blHspecInf j).2.2.2.2.2.2.2.1
      rw [Ideal.mem_span_pair] at hmem ⊢
      obtain ⟨AL, BL, hALBL⟩ := hmem
      refine ⟨MvPolynomial.map lGammaEquivInf.symm.toRingHom AL,
        MvPolynomial.map lGammaEquivInf.symm.toRingHom BL, ?_⟩
      have hmap := congrArg (MvPolynomial.map lGammaEquivInf.symm.toRingHom) hALBL
      have hQ2' : MvPolynomial.map lGammaEquivInf.symm.toRingHom Q2_LInf = Q2_L := by
        rw [Q2_LInf, MvPolynomial.map_map, lGammaEquivInf_symm_comp, MvPolynomial.map_id]
      have hh' : MvPolynomial.map lGammaEquivInf.symm.toRingHom h_LInf = h_L := by
        rw [h_LInf, MvPolynomial.map_map, lGammaEquivInf_symm_comp, MvPolynomial.map_id]
      rw [map_add, map_mul, map_mul, hQ2', hh'] at hmap
      exact hmap)
  rw [Ideal.mem_span_pair]; exact ⟨A, B, hAB.symm⟩

private lemma blExists_tildeG0_at_prime (p : PrimeSpectrum O0Ring) (hp : sOpen ∈ p.asIdeal) :
    ∃ (i : Fin blN0) (s_p : O0Ring) (R : MvPolynomial (Fin 4) K),
      s_p ∉ p.asIdeal ∧
      MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) (blTildeG0 i) *
        MvPolynomial.map (algebraMap K (O0Ring ⧸ p.asIdeal)) R =
      MvPolynomial.C (Ideal.Quotient.mk p.asIdeal s_p) *
        MvPolynomial.map (algebraMap K (O0Ring ⧸ p.asIdeal)) blG := by
  classical
  have hp_mem : p.asIdeal ∈ blP0 :=
    (mem_primesContaining_iff sOpen_ne_zero p.asIdeal).mpr ⟨p.isPrime, hp⟩
  let i : Fin blN0 := blE0.symm ⟨p.asIdeal, hp_mem⟩
  have hei : (blE0 i).1 = p.asIdeal := congrArg Subtype.val (blE0.apply_symm_apply ⟨p.asIdeal, hp_mem⟩)
  let R : MvPolynomial (Fin 4) K :=
    (∏ i' ∈ Finset.univ.erase i, blG0 i') * (∏ j : Fin blNInf, blGInf j)
  have hG_split : blG = blG0 i * R := by
    dsimp [blG, R]
    rw [← Finset.mul_prod_erase Finset.univ blG0 (Finset.mem_univ i), mul_assoc]
  refine ⟨i, blS0 i, R, by rw [← hei]; exact (blHspec0 i).2.2.2.2.2.1, ?_⟩
  have hmod' := mod_eq_congr hei (blTildeG0 i) (blS0 i) (blG0 i) (blHspec0 i).2.2.2.2.2.2.2.2
  rw [hmod', mul_assoc, ← map_mul, ← hG_split]

private lemma blExists_tildeGInf_at_prime (q : PrimeSpectrum OInfRing) (hq : tOInf ∈ q.asIdeal) :
    ∃ (j : Fin blNInf) (s_q : OInfRing) (R : MvPolynomial (Fin 4) K),
      s_q ∉ q.asIdeal ∧
      MvPolynomial.map (Ideal.Quotient.mk q.asIdeal) (blTildeGInf j) *
        MvPolynomial.map (algebraMap K (OInfRing ⧸ q.asIdeal)) R =
      MvPolynomial.C (Ideal.Quotient.mk q.asIdeal s_q) *
        MvPolynomial.map (algebraMap K (OInfRing ⧸ q.asIdeal)) blG := by
  classical
  have hq_mem : q.asIdeal ∈ blPInf :=
    (mem_primesContaining_iff tOInf_ne_zero q.asIdeal).mpr ⟨q.isPrime, hq⟩
  let j : Fin blNInf := blEInf.symm ⟨q.asIdeal, hq_mem⟩
  have hej : (blEInf j).1 = q.asIdeal :=
    congrArg Subtype.val (blEInf.apply_symm_apply ⟨q.asIdeal, hq_mem⟩)
  let R : MvPolynomial (Fin 4) K :=
    (∏ i : Fin blN0, blG0 i) * (∏ j' ∈ Finset.univ.erase j, blGInf j')
  have hG_split : blG = blGInf j * R := by
    dsimp [blG, R]
    rw [← Finset.mul_prod_erase Finset.univ blGInf (Finset.mem_univ j)]
    ring
  refine ⟨j, blSInf j, R, by rw [← hej]; exact (blHspecInf j).2.2.2.2.2.1, ?_⟩
  have hmod' := mod_eq_congr hej (blTildeGInf j) (blSInf j) (blGInf j) (blHspecInf j).2.2.2.2.2.2.2.2
  rw [hmod', mul_assoc, ← map_mul, ← hG_split]

def badLocus : BadLocusData where
  G := blG
  G_deg := blGDeg
  G_deg_pos := blGDeg_pos
  G_ne_zero :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (blHspec0 i).2.1)
      (Finset.prod_ne_zero_iff.mpr fun j _ => (blHspecInf j).2.1)
  G_isHomogeneous :=
    (prod_isHomogeneous Finset.univ blG0 blDeg0 fun i _ => (blHspec0 i).2.2.1).mul
      (prod_isHomogeneous Finset.univ blGInf blDegInf fun j _ => (blHspecInf j).2.2.1)
  isRelPrime_genericH_G :=
    (prod_isRelPrime Finset.univ blG0 fun i _ => (blHspec0 i).2.2.2.1).mul_right
      (prod_isRelPrime Finset.univ blGInf fun j _ => (blHspecInf j).2.2.2.1)
  isRelPrime_F_Z_G :=
    (prod_isRelPrime Finset.univ blG0 fun i _ => (blHspec0 i).2.2.2.2.1).mul_right
      (prod_isRelPrime Finset.univ blGInf fun j _ => (blHspecInf j).2.2.2.2.1)
  n0 := blN0
  nInf := blNInf
  deg0 := blDeg0
  degInf := blDegInf
  deg0_pos := fun i => (blHspec0 i).1
  degInf_pos := fun j => (blHspecInf j).1
  tildeG0 := blTildeG0
  tildeGInf := blTildeGInf
  tildeG0_isHomogeneous := fun i => (blHspec0 i).2.2.2.2.2.2.1
  tildeGInf_isHomogeneous := fun j => (blHspecInf j).2.2.2.2.2.2.1
  tildeG0_mem_ideal_R1 := blTildeG0_mem_ideal_R1
  tildeGInf_mem_ideal_R1 := blTildeGInf_mem_ideal_R1
  exists_tildeG0_at_prime := blExists_tildeG0_at_prime
  exists_tildeGInf_at_prime := blExists_tildeGInf_at_prime

end BadLocusPackageProof

end FptPurityBadLocus

end

theorem solution : FptPurityBadLocus.PackageBundle where
  finiteDimensional_quotient_of_finite_poly := fun {_} _ _ _ _ _ _ p hp hp0 =>
    FptPurityBadLocus.finiteDimensional_quotient_of_finite_poly p hp hp0
  exists_badLocus := ⟨FptPurityBadLocus.badLocus⟩
