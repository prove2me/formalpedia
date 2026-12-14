-- Prove2me | solution 1 for TrDegJac.Supplement.theorem_3_41
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:50:06.113115+00:00
-- url     : https://prove2.me/submissions/b0fd6150-7d16-4349-b9df-9b3a1d440711

import Mathlib
import Definitions.hex_24.hex_97.Def_TrDegJac_Supplement_IsNonRigid

set_option autoImplicit false

universe u

open TrDegJac.Supplement

namespace P2M_ae07a787

open MvPolynomial

/-- rank factorization: a matrix of rank `≤ r` is a product through `Fin r`. -/
lemma rank_factor {F : Type*} [Field F] {m n : ℕ} (L : Matrix (Fin m) (Fin n) F) (r : ℕ)
    (h : L.rank ≤ r) :
    ∃ (X : Matrix (Fin m) (Fin r) F) (Y : Matrix (Fin r) (Fin n) F), L = X * Y := by
  classical
  set W := Submodule.span F (Set.range L.col) with hW
  have hd : Module.finrank F W ≤ r := by rw [← Matrix.rank_eq_finrank_span_cols]; exact h
  set d := Module.finrank F W with hd_def
  let b : Module.Basis (Fin d) F W := Module.finBasis F W
  have hmem : ∀ j, L.col j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  let X : Matrix (Fin m) (Fin r) F := fun i a =>
    if h : (a : ℕ) < d then (b ⟨a, h⟩ : Fin m → F) i else 0
  let Y : Matrix (Fin r) (Fin n) F := fun a j =>
    if h : (a : ℕ) < d then b.repr ⟨L.col j, hmem j⟩ ⟨a, h⟩ else 0
  refine ⟨X, Y, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have key : L i j = ∑ a' : Fin d, (b a' : Fin m → F) i * b.repr ⟨L.col j, hmem j⟩ a' := by
    have h1 := b.sum_repr ⟨L.col j, hmem j⟩
    have h2 := congrArg (fun w : W => (w : Fin m → F) i) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [← Matrix.col_apply L j i, ← h2]
    apply Finset.sum_congr rfl
    intro a' _
    ring
  rw [key]
  apply Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd)
  · intro a ha
    have : ¬ ((a : ℕ) < d) := by
      intro hlt
      exact ha ⟨⟨a, hlt⟩, rfl⟩
    simp [X, Y, this]
  · intro a'
    simp [X, Y, a'.isLt]

/-- degree of a substitution -/
lemma totalDegree_aeval_le {σ τ R : Type*} [CommRing R] (g : σ → MvPolynomial τ R)
    (A : MvPolynomial σ R) (k : ℕ) (hg : ∀ i, (g i).totalDegree ≤ k) :
    (aeval g A).totalDegree ≤ k * A.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  calc (algebraMap R (MvPolynomial τ R) (coeff d A) * ∏ i ∈ d.support, g i ^ d i).totalDegree
      ≤ (algebraMap R (MvPolynomial τ R) (coeff d A)).totalDegree +
          (∏ i ∈ d.support, g i ^ d i).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ d.support, (g i ^ d i).totalDegree := by
        gcongr
        · rw [algebraMap_eq, totalDegree_C]
        · exact totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, k * d i := by
        rw [zero_add]
        apply Finset.sum_le_sum
        intro i _
        calc (g i ^ d i).totalDegree ≤ d i * (g i).totalDegree := totalDegree_pow _ _
          _ ≤ d i * k := Nat.mul_le_mul_left _ (hg i)
          _ = k * d i := mul_comm _ _
    _ = k * (d.sum fun _ e => e) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ k * A.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

/-- evaluation of a substitution -/
lemma eval_aeval_eq {σ τ R : Type*} [CommRing R] (x : τ → R) (g : σ → MvPolynomial τ R)
    (A : MvPolynomial σ R) :
    eval x (aeval g A) = eval (fun i => eval x (g i)) A :=
  eval₂Hom_bind₁ _ _ _ _

section Count

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- exponent vectors of degree `≤ N` -/
noncomputable def EN (N : ℕ) : Finset (V →₀ ℕ) :=
  (Finset.range (N + 1)).biUnion (fun t => Finset.univ.finsuppAntidiag t)

variable {V}

lemma mem_EN {N : ℕ} {q : V →₀ ℕ} : q ∈ EN V N ↔ ∑ v, q v ≤ N := by
  simp only [EN, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨t, ht, h1, -⟩
    have h2 : ∑ v, q v = t := h1
    omega
  · intro h; exact ⟨∑ v, q v, by omega, rfl, Finset.subset_univ _⟩

lemma card_EN_le (N : ℕ) : (EN V N).card ≤ 2 ^ (Fintype.card V + 2 * N) := by
  calc (EN V N).card ≤ ∑ t ∈ Finset.range (N + 1), (Finset.univ.finsuppAntidiag t : Finset (V →₀ ℕ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.range (N + 1), 2 ^ (Fintype.card V + N) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]
        refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [Finset.mem_range] at ht
        omega
    _ = (N + 1) * 2 ^ (Fintype.card V + N) := by simp
    _ ≤ 2 ^ N * 2 ^ (Fintype.card V + N) := by
        gcongr
        exact Nat.lt_two_pow_self
    _ = 2 ^ (Fintype.card V + 2 * N) := by rw [← pow_add]; ring_nf

variable (V) in
/-- exponent vectors of the form `128 q + ρ` with `deg q ≤ N`, `ρ < 128` -/
noncomputable def Ebig (N : ℕ) : Finset (V →₀ ℕ) :=
  ((Finset.univ : Finset (V → Fin 128)) ×ˢ EN V N).image
    (fun p => 128 • p.2 + Finsupp.equivFunOnFinite.symm (fun v => ((p.1 v : Fin 128) : ℕ)))

lemma card_Ebig_le (N : ℕ) : (Ebig V N).card ≤ 2 ^ (8 * Fintype.card V + 2 * N) := by
  calc (Ebig V N).card ≤ ((Finset.univ : Finset (V → Fin 128)) ×ˢ EN V N).card :=
        Finset.card_image_le
    _ = 128 ^ Fintype.card V * (EN V N).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    _ ≤ 128 ^ Fintype.card V * 2 ^ (Fintype.card V + 2 * N) := by
        gcongr; exact card_EN_le N
    _ = 2 ^ (8 * Fintype.card V + 2 * N) := by
        rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, ← pow_add]; ring_nf

lemma mem_Ebig_of_deg {N : ℕ} (e : V →₀ ℕ) (he : ∑ v, e v ≤ 126 * N) : e ∈ Ebig V N := by
  rw [Ebig, Finset.mem_image]
  refine ⟨(fun v => ⟨e v % 128, Nat.mod_lt _ (by norm_num)⟩,
    Finsupp.mapRange (· / 128) (Nat.zero_div 128) e), ?_, ?_⟩
  · rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_EN]
    simp only [Finsupp.mapRange_apply]
    have h1 : ∑ v, 128 * (e v / 128) ≤ ∑ v, e v :=
      Finset.sum_le_sum (fun v _ => Nat.mul_div_le (e v) 128)
    rw [← Finset.mul_sum] at h1
    omega
  · ext v
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.mapRange_apply, smul_eq_mul, Finsupp.coe_equivFunOnFinite_symm]
    exact Nat.div_add_mod (e v) 128

end Count

section Setup

/-- variables of the parametrization: `X` (`n × r`), `Y` (`r × n`), `Z` (`s` sparse entries) -/
abbrev Vars (n r s : ℕ) := (Fin n × Fin r) ⊕ ((Fin r × Fin n) ⊕ Fin s)

/-- sparsity patterns of size exactly `s` -/
abbrev Pat (n s : ℕ) := {Q : Finset (Fin n × Fin n) // Q.card = s}

/-- an enumeration of a pattern -/
noncomputable def pe {n s : ℕ} (Q : Pat n s) (l : Fin s) : Fin n × Fin n :=
  (Q.1.equivFin.symm (Fin.cast Q.2.symm l)).1

lemma pe_inj {n s : ℕ} (Q : Pat n s) : Function.Injective (pe Q) := by
  intro l l' h
  have := Subtype.ext h
  simpa using this

lemma pe_mem {n s : ℕ} (Q : Pat n s) (l : Fin s) : pe Q l ∈ Q.1 :=
  (Q.1.equivFin.symm (Fin.cast Q.2.symm l)).2

lemma exists_pe {n s : ℕ} (Q : Pat n s) (ij : Fin n × Fin n) (h : ij ∈ Q.1) :
    ∃ l, pe Q l = ij :=
  ⟨Fin.cast Q.2 (Q.1.equivFin ⟨ij, h⟩), by simp [pe]⟩

/-- the substitution `x_{ij} ↦ (XY)_{ij} + Z_{ij}` for a pattern -/
noncomputable def subst (F : Type*) [Field F] {n r s : ℕ} (Q : Pat n s) (ij : Fin n × Fin n) :
    MvPolynomial (Vars n r s) F :=
  ∑ a : Fin r, MvPolynomial.X (Sum.inl (ij.1, a)) * MvPolynomial.X (Sum.inr (Sum.inl (a, ij.2))) +
    ∑ l : Fin s, if pe Q l = ij then MvPolynomial.X (Sum.inr (Sum.inr l)) else 0

lemma subst_deg (F : Type*) [Field F] {n r s : ℕ} (Q : Pat n s) (ij : Fin n × Fin n) :
    (subst F (r := r) Q ij).totalDegree ≤ 2 := by
  unfold subst
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · apply totalDegree_finsetSum_le
    intro a _
    refine (totalDegree_mul _ _).trans ?_
    simp
  · apply totalDegree_finsetSum_le
    intro l _
    split_ifs
    · simp
    · simp

/-- the point of parameter space -/
noncomputable def zpt {F : Type*} {n r s : ℕ} (X : Matrix (Fin n) (Fin r) F) (Y : Matrix (Fin r) (Fin n) F)
    (S : Matrix (Fin n) (Fin n) F) (Q : Pat n s) : Vars n r s → F :=
  Sum.elim (fun p => X p.1 p.2) (Sum.elim (fun p => Y p.1 p.2) (fun l => S (pe Q l).1 (pe Q l).2))

lemma eval_subst {F : Type*} [Field F] {n r s : ℕ} (X : Matrix (Fin n) (Fin r) F)
    (Y : Matrix (Fin r) (Fin n) F) (S : Matrix (Fin n) (Fin n) F) (Q : Pat n s)
    (hS : ∀ ij : Fin n × Fin n, S ij.1 ij.2 ≠ 0 → ij ∈ Q.1) (ij : Fin n × Fin n) :
    eval (zpt X Y S Q) (subst F Q ij) = (X * Y + S) ij.1 ij.2 := by
  classical
  simp only [subst, map_add, map_sum, map_mul, eval_X, zpt, Sum.elim_inl, Sum.elim_inr,
    Matrix.add_apply, Matrix.mul_apply]
  congr 1
  have hite : ∀ l, eval (Sum.elim (fun p : Fin n × Fin r => X p.1 p.2)
      (Sum.elim (fun p : Fin r × Fin n => Y p.1 p.2) fun l => S (pe Q l).1 (pe Q l).2))
      (if pe Q l = ij then MvPolynomial.X (Sum.inr (Sum.inr l)) else 0) =
      if pe Q l = ij then S ij.1 ij.2 else 0 := by
    intro l
    split_ifs with h
    · simp [h]
    · simp
  simp only [hite]
  by_cases hij : ij ∈ Q.1
  · obtain ⟨l₀, hl₀⟩ := exists_pe Q ij hij
    rw [Finset.sum_eq_single l₀]
    · simp [hl₀]
    · intro l _ hl
      rw [if_neg]
      intro h
      exact hl (pe_inj Q (h.trans hl₀.symm))
    · intro h; exact absurd (Finset.mem_univ l₀) h
  · have hS0 : S ij.1 ij.2 = 0 := by
      by_contra h
      exact hij (hS ij h)
    rw [hS0]
    apply Finset.sum_eq_zero
    intro l _
    rw [if_neg]
    intro h
    exact hij (h ▸ pe_mem Q l)

/-- source monomials: individual degree `< 64` -/
abbrev Src (n : ℕ) := Fin n × Fin n → Fin 64

/-- the exponent vector of a source monomial -/
noncomputable def mono {n : ℕ} (a : Src n) : Fin n × Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun ij => ((a ij : Fin 64) : ℕ))

lemma mono_inj {n : ℕ} : Function.Injective (mono (n := n)) := by
  intro a b h
  funext ij
  have := congrArg (fun e : Fin n × Fin n →₀ ℕ => e ij) h
  simp only [mono, Finsupp.coe_equivFunOnFinite_symm] at this
  exact Fin.ext this

/-- the polynomial with coefficient vector `c` on the source monomials -/
noncomputable def Mono (F : Type*) [Field F] (n : ℕ) :
    (Src n → F) →ₗ[F] MvPolynomial (Fin n × Fin n) F :=
  Fintype.linearCombination F (fun a => monomial (mono a) (1 : F))

lemma coeff_Mono (F : Type*) [Field F] {n : ℕ} (c : Src n → F) (a : Src n) :
    coeff (mono a) (Mono F n c) = c a := by
  classical
  rw [Mono, Fintype.linearCombination_apply, coeff_sum]
  rw [Finset.sum_eq_single a]
  · simp [coeff_smul, coeff_monomial]
  · intro b _ hb
    rw [coeff_smul, coeff_monomial, if_neg (fun h => hb (mono_inj h)), smul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma deg_Mono (F : Type*) [Field F] {n : ℕ} (c : Src n → F) :
    (Mono F n c).totalDegree ≤ 63 * n ^ 2 := by
  rw [Mono, Fintype.linearCombination_apply]
  apply totalDegree_finsetSum_le
  intro a _
  refine (totalDegree_smul_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ ij, id ((mono a) ij) = ∑ ij : Fin n × Fin n, ((a ij : Fin 64) : ℕ) := by
        simp [mono]
    _ ≤ ∑ _ij : Fin n × Fin n, 63 := by
        apply Finset.sum_le_sum
        intro ij _
        have := (a ij).isLt
        omega
    _ = 63 * n ^ 2 := by simp [Finset.card_univ]; ring

end Setup

/-- the main algebraic statement -/
theorem main (F : Type u) [Field F] (n r s : ℕ) (hn : 1 ≤ n) (hr : 8 * r < n)
    (hs : 8 * s < n ^ 2) :
    ∃ A : MvPolynomial (Fin n × Fin n) F, A ≠ 0 ∧ A.totalDegree ≤ 63 * n ^ 2 ∧
      ∀ (X : Matrix (Fin n) (Fin r) F) (Y : Matrix (Fin r) (Fin n) F)
        (S : Matrix (Fin n) (Fin n) F),
        ({ij : Fin n × Fin n | S ij.1 ij.2 ≠ 0}.ncard ≤ s) →
        eval (fun ij : Fin n × Fin n => (X * Y + S) ij.1 ij.2) A = 0 := by
  classical
  let E := Ebig (Vars n r s) (n ^ 2)
  let Φ : (Src n → F) →ₗ[F] (Pat n s → E → F) :=
    LinearMap.pi (fun Q => LinearMap.pi (fun e =>
      (lcoeff F e.1) ∘ₗ (aeval (subst F (r := r) Q)).toLinearMap ∘ₗ Mono F n))
  have hcardV : Fintype.card (Vars n r s) = n * r + (r * n + s) := by simp
  have hcardP : Fintype.card (Pat n s) ≤ 2 ^ (n ^ 2) := by
    calc Fintype.card (Pat n s) ≤ Fintype.card (Finset (Fin n × Fin n)) :=
          Fintype.card_subtype_le _
      _ = 2 ^ (n ^ 2) := by simp [Fintype.card_finset, sq]
  have hdim : Module.finrank F (Pat n s → E → F) < Module.finrank F (Src n → F) := by
    rw [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
    simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_coe]
    have hE := card_Ebig_le (V := Vars n r s) (n ^ 2)
    rw [hcardV] at hE
    have hsrc : Fintype.card (Src n) = 2 ^ (6 * n ^ 2) := by
      simp [Fintype.card_prod, Fintype.card_fin, pow_mul, sq]
    rw [hsrc]
    have hV : 8 * (n * r + (r * n + s)) < 3 * n ^ 2 := by nlinarith
    calc Fintype.card (Pat n s) * (Ebig (Vars n r s) (n ^ 2)).card
        ≤ 2 ^ (n ^ 2) * 2 ^ (8 * (n * r + (r * n + s)) + 2 * n ^ 2) := Nat.mul_le_mul hcardP hE
      _ = 2 ^ (n ^ 2 + (8 * (n * r + (r * n + s)) + 2 * n ^ 2)) := by rw [← pow_add]
      _ < 2 ^ (6 * n ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim
  obtain ⟨c, hcker, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨Mono F n c, ?_, deg_Mono F c, ?_⟩
  · intro h0
    apply hc0
    funext a
    have := coeff_Mono F c a
    rw [h0, coeff_zero] at this
    exact this.symm
  · intro X Y S hS
    -- pad the support of `S` to a pattern
    let T : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => S ij.1 ij.2 ≠ 0)
    have hT : T.card ≤ s := by
      rw [← Set.ncard_coe_finset]
      convert hS using 2
      ext ij
      simp [T]
    have hsN : s ≤ Fintype.card (Fin n × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
    obtain ⟨Q, hTQ, hQ⟩ := Finset.exists_superset_card_eq hT hsN
    let Q' : Pat n s := ⟨Q, hQ⟩
    have hSQ : ∀ ij : Fin n × Fin n, S ij.1 ij.2 ≠ 0 → ij ∈ Q'.1 := by
      intro ij h
      exact hTQ (by simp [T, h])
    -- the substituted polynomial vanishes
    have hP : aeval (subst F (r := r) Q') (Mono F n c) = 0 := by
      ext e
      rw [coeff_zero]
      by_cases he : e ∈ (aeval (subst F (r := r) Q') (Mono F n c)).support
      · have hdeg : (aeval (subst F (r := r) Q') (Mono F n c)).totalDegree ≤ 126 * n ^ 2 := by
          refine (totalDegree_aeval_le _ _ 2 (subst_deg F Q')).trans ?_
          have := deg_Mono F c
          omega
        have hdeg' : ∑ v, e v ≤ 126 * n ^ 2 := by
          have := le_totalDegree he
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          omega
        have heE : e ∈ E := mem_Ebig_of_deg e hdeg'
        have := congrFun (congrFun (LinearMap.mem_ker.1 hcker) Q') ⟨e, heE⟩
        simpa [Φ] using this
      · exact MvPolynomial.notMem_support_iff.1 he
    calc eval (fun ij : Fin n × Fin n => (X * Y + S) ij.1 ij.2) (Mono F n c)
        = eval (fun ij => eval (zpt X Y S Q') (subst F Q' ij)) (Mono F n c) := by
          have hfun : (fun ij : Fin n × Fin n => (X * Y + S) ij.1 ij.2) =
              (fun ij => eval (zpt X Y S Q') (subst F (r := r) Q' ij)) := by
            funext ij
            rw [eval_subst X Y S Q' hSQ ij]
          rw [hfun]
      _ = eval (zpt X Y S Q') (aeval (subst F (r := r) Q') (Mono F n c)) :=
          (eval_aeval_eq _ _ _).symm
      _ = 0 := by rw [hP, map_zero]

end P2M_ae07a787

open P2M_ae07a787 in
theorem solution :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] (ε : ℝ), ε < 1 / 8 → ∀ n : ℕ, 1 ≤ n →
      ∃ A : MvPolynomial (Fin n × Fin n) F, A ≠ 0 ∧ A.totalDegree ≤ C * n ^ 2 ∧
        ∀ M : Matrix (Fin n) (Fin n) F, IsNonRigid (ε * n) (ε * n ^ 2) M →
          MvPolynomial.eval (fun ij : Fin n × Fin n => M ij.1 ij.2) A = 0 := by
  refine ⟨63, ?_⟩
  intro F _ ε hε n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 8 * ⌊ε * n⌋₊ < n := by
    rcases le_or_gt (ε * n) 0 with h | h
    · rw [Nat.floor_of_nonpos h]; omega
    · have h1 : (⌊ε * n⌋₊ : ℝ) ≤ ε * n := Nat.floor_le h.le
      have h2 : ε * n < (1 / 8) * n := mul_lt_mul_of_pos_right hε hnpos
      have h3 : ((8 * ⌊ε * n⌋₊ : ℕ) : ℝ) < n := by push_cast; linarith
      exact_mod_cast h3
  have hs : 8 * ⌊ε * n ^ 2⌋₊ < n ^ 2 := by
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rcases le_or_gt (ε * n ^ 2) 0 with h | h
    · rw [Nat.floor_of_nonpos h]; positivity
    · have h1 : (⌊ε * n ^ 2⌋₊ : ℝ) ≤ ε * n ^ 2 := Nat.floor_le h.le
      have h2 : ε * n ^ 2 < (1 / 8) * n ^ 2 := mul_lt_mul_of_pos_right hε hn2
      have h3 : ((8 * ⌊ε * n ^ 2⌋₊ : ℕ) : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
  obtain ⟨A, hA0, hAdeg, hAvan⟩ := main F n ⌊ε * n⌋₊ ⌊ε * n ^ 2⌋₊ hn hr hs
  refine ⟨A, hA0, hAdeg, ?_⟩
  rintro M ⟨L, S, hM, hL, hS⟩
  have hLr : L.rank ≤ ⌊ε * n⌋₊ := Nat.le_floor hL
  have hSs : {ij : Fin n × Fin n | S ij.1 ij.2 ≠ 0}.ncard ≤ ⌊ε * n ^ 2⌋₊ := Nat.le_floor hS
  obtain ⟨X, Y, hXY⟩ := rank_factor L _ hLr
  have := hAvan X Y S hSs
  rw [hM, hXY]
  exact this
