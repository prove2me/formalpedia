-- Prove2me | solution 1 for PCNonBool.proposition_5_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:32:44.878255+00:00
-- url     : https://prove2.me/submissions/c2790811-5b6f-49fb-bcbd-0f35ad2b80f1

import Mathlib
import Definitions.hex_f3.hex_f1.Def_PCNonBool_BipGraph
import Definitions.hex_87.hex_cd.Def_PCNonBool_nbrOn
import Definitions.hex_40.hex_a0.Def_PCNonBool_Var
import Definitions.hex_48.hex_c7.Def_PCNonBool_xv
import Definitions.hex_02.hex_73.Def_PCNonBool_edgeExp
import Definitions.hex_92.hex_b6.Def_PCNonBool_localAxioms
import Definitions.hex_00.hex_89.Def_PCNonBool_parityAxioms
import Definitions.hex_ac.hex_1d.Def_PCNonBool_qdegFPHP
import Definitions.hex_99.hex_01.Def_PCNonBool_ppdegOn

section
namespace PCNonBool.Dev.P56

open MvPolynomial

theorem prod_aux {R V : Type*} [CommRing R] (N : Finset V) (a : V → R)
    (hy : ∀ j ∈ N, ∀ j' ∈ N, j ≠ j' → (a j - 1) * (a j' - 1) = 0)
    (hprod : ∏ j ∈ N, (a j + 1) = 0) (u : R) (hu : 2 * u = 1) [DecidableEq V] :
    ∏ j ∈ N, a j + 1 = 0 := by
  have claim : ∀ T : Finset V, T ⊆ N →
      ∏ j ∈ T, a j = 1 + ∑ j ∈ T, (a j - 1) ∧
      2 * ∏ j ∈ T, (a j + 1) = 2 ^ T.card * (2 + ∑ j ∈ T, (a j - 1)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert b T hb ih =>
      intro hT
      have hTN : T ⊆ N := fun x hx => hT (Finset.mem_insert_of_mem hx)
      have hbN : b ∈ N := hT (Finset.mem_insert_self _ _)
      obtain ⟨ih1, ih2⟩ := ih hTN
      have hz : (a b - 1) * ∑ j ∈ T, (a j - 1) = 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro t ht
        exact hy b hbN t (hTN ht) (fun h => hb (h ▸ ht))
      rw [Finset.prod_insert hb, Finset.prod_insert hb, Finset.sum_insert hb, Finset.card_insert_of_notMem hb]
      constructor
      · rw [ih1]
        have : a b * (1 + ∑ j ∈ T, (a j - 1)) = 1 + ((a b - 1) + ∑ j ∈ T, (a j - 1)) + (a b - 1) * ∑ j ∈ T, (a j - 1) := by ring
        rw [this, hz]; ring
      · have : 2 * ((a b + 1) * ∏ j ∈ T, (a j + 1)) = (a b + 1) * (2 * ∏ j ∈ T, (a j + 1)) := by ring
        rw [this, ih2]
        have : (a b + 1) * (2 ^ T.card * (2 + ∑ j ∈ T, (a j - 1))) =
          2 ^ T.card * (2 + (a b - 1)) * (2 + ∑ j ∈ T, (a j - 1)) := by ring
        rw [this]
        have : (2 + (a b - 1)) * (2 + ∑ j ∈ T, (a j - 1)) =
            2 * (2 + ((a b - 1) + ∑ j ∈ T, (a j - 1))) + (a b - 1) * ∑ j ∈ T, (a j - 1) := by ring
        rw [mul_assoc, this, hz]; ring
  obtain ⟨h1, h2⟩ := claim N (Finset.Subset.refl _)
  rw [hprod, mul_zero] at h2
  have h3 : 2 + ∑ j ∈ N, (a j - 1) = 0 := by
    have e : (2 + ∑ j ∈ N, (a j - 1)) = u ^ N.card * (2 ^ N.card * (2 + ∑ j ∈ N, (a j - 1))) := by
      rw [← mul_assoc, ← mul_pow, mul_comm u 2, hu, one_pow, one_mul]
    rw [e, ← h2, mul_zero]
  rw [h1]; linear_combination h3

section
variable {F : Type*} [Field F] {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  (G : BipGraph U V) (i : U)

theorem xv_adj (j : V) (h : G.Adj i j) : xv (F := F) G i j = X ⟨(i, j), h⟩ := by
  simp [xv, h]

theorem local_sq_mem (j : V) (hj : j ∈ nbrOn G Finset.univ i) :
    xv (F := F) G i j ^ 2 - 1 ∈ Ideal.span (localAxioms G i) :=
  Ideal.subset_span (Or.inl ⟨j, hj, rfl⟩)

theorem local_prod_mem (hF : ringChar F ≠ 2) :
    (∏ j ∈ nbrOn G Finset.univ i, xv (F := F) G i j) + 1 ∈ Ideal.span (localAxioms G i) := by
  set I := Ideal.span (localAxioms (F := F) G i) with hI
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_prod, map_one]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  refine prod_aux (nbrOn G Finset.univ i) (fun j => Ideal.Quotient.mk I (xv G i j)) ?_ ?_
    (Ideal.Quotient.mk I (C (2⁻¹ : F))) ?_
  · intro j hj j' hj' hne
    rw [← map_one (Ideal.Quotient.mk I), ← map_sub, ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr (Or.inr ⟨j, hj, j', hj', hne, rfl⟩))
  · rw [← map_one (Ideal.Quotient.mk I)]
    simp only [← map_add, ← map_prod]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr (Or.inl rfl))
  · have : (2 : MvPolynomial (Var G) F ⧸ I) = Ideal.Quotient.mk I (C 2) := by
      rw [show (C (2 : F) : MvPolynomial (Var G) F) = 2 from map_ofNat C 2, map_ofNat]
    rw [this, ← map_mul, ← C_mul, mul_inv_cancel₀ h2, C_1, map_one]

theorem mono_eq_prod (m : Var G →₀ ℕ) (hm : ∀ e ∈ m.support, e.1.1 = i) :
    monomial m (1 : F) = ∏ j ∈ nbrOn G Finset.univ i, xv (F := F) G i j ^ edgeExp G m i j := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  set E : Finset (Var G) := Finset.univ.filter (fun e => e.1.1 = i) with hE
  have h1 : ∏ e ∈ m.support, (X e : MvPolynomial (Var G) F) ^ m e = ∏ e ∈ E, X e ^ m e := by
    apply Finset.prod_subset
    · intro e he; simp [hE, hm e he]
    · intro e _ he
      have : m e = 0 := by simpa using he
      simp [this]
  rw [h1]
  refine Finset.prod_bij (fun e _ => e.1.2) ?_ ?_ ?_ ?_
  · intro e he
    have h' : e.1.1 = i := by simpa [hE] using he
    have := e.2
    rw [h'] at this
    simp [nbrOn, this]
  · intro e he e' he' h
    have h1 : e.1.1 = i := by simpa [hE] using he
    have h2 : e'.1.1 = i := by simpa [hE] using he'
    apply Subtype.ext
    exact Prod.ext (h1.trans h2.symm) h
  · intro j hj
    have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
    exact ⟨⟨(i, j), hadj⟩, by simp [hE], rfl⟩
  · intro e he
    have h' : e.1.1 = i := by simpa [hE] using he
    have hadj : G.Adj i e.1.2 := by have := e.2; rw [h'] at this; exact this
    have : e = ⟨(i, e.1.2), hadj⟩ := Subtype.ext (Prod.ext h' rfl)
    rw [xv_adj G i _ hadj, edgeExp, dif_pos hadj]
    rw [← this]

theorem mono_cases (I : Ideal (MvPolynomial (Var G) F)) (m : Var G →₀ ℕ)
    (hm : ∀ e ∈ m.support, e.1.1 = i)
    (hsq0 : ∀ j ∈ nbrOn G Finset.univ i, xv (F := F) G i j ^ 2 - 1 ∈ I)
    (hprod0 : (∏ j ∈ nbrOn G Finset.univ i, xv (F := F) G i j) + 1 ∈ I) :
    ((∀ j ∈ nbrOn G Finset.univ i, Even (edgeExp G m i j)) → monomial m (1 : F) - 1 ∈ I) ∧
    ((∀ j ∈ nbrOn G Finset.univ i, Odd (edgeExp G m i j)) → monomial m (1 : F) + 1 ∈ I) := by
  have hsq : ∀ j ∈ nbrOn G Finset.univ i, (Ideal.Quotient.mk I (xv (F := F) G i j)) ^ 2 = 1 := by
    intro j hj
    have := hsq0 j hj
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero] at this
    exact this
  have hprod := hprod0
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_prod, map_one, add_eq_zero_iff_eq_neg] at hprod
  constructor
  · intro hev
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one (Ideal.Quotient.mk I), sub_eq_zero, mono_eq_prod G i m hm, map_prod]
    apply Finset.prod_eq_one
    intro j hj
    obtain ⟨k, hk⟩ := hev j hj
    rw [map_pow, hk, ← two_mul, pow_mul, hsq j hj, one_pow]
  · intro hod
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_one (Ideal.Quotient.mk I), add_eq_zero_iff_eq_neg, mono_eq_prod G i m hm, map_prod]
    rw [← hprod]
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨k, hk⟩ := hod j hj
    rw [map_pow, hk, pow_succ, pow_mul, hsq j hj, one_pow, one_mul]

end

end PCNonBool.Dev.P56
end

section
namespace PCNonBool.Dev.P56

open MvPolynomial

section
variable {F : Type*} [Field F] {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  (G : BipGraph U V) (i : U)

theorem prod_ite_single' {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (v0 : σ) (c : F) :
    m.prod (fun v k => if v = v0 then c ^ k else (1 : F)) = c ^ (m v0) := by
  unfold Finsupp.prod
  rw [Finset.prod_ite_eq']
  by_cases h : v0 ∈ m.support
  · simp [h]
  · have : m v0 = 0 := by simpa using h
    simp [h, this]

theorem parity_of_signs (hF : ringChar F ≠ 2) (N : Finset V) (e : V → ℕ) (a : F)
    (h : ∀ j ∈ N, (-1 : F) ^ (e j) = a) : (∀ j ∈ N, Even (e j)) ∨ (∀ j ∈ N, Odd (e j)) := by
  have hne : (-1 : F) ≠ 1 := by
    intro h1
    have : (2 : F) = 0 := by linear_combination -h1
    exact Ring.two_ne_zero hF this
  by_cases hN : N = ∅
  · left; simp [hN]
  obtain ⟨j1, hj1⟩ := Finset.nonempty_iff_ne_empty.mpr hN
  rcases Nat.even_or_odd (e j1) with h1 | h1
  · left
    intro j hj
    rcases Nat.even_or_odd (e j) with h2 | h2
    · exact h2
    · exfalso
      have := (h j hj).trans (h j1 hj1).symm
      rw [h1.neg_one_pow, h2.neg_one_pow] at this
      exact hne this
  · right
    intro j hj
    rcases Nat.even_or_odd (e j) with h2 | h2
    · exfalso
      have := (h j hj).trans (h j1 hj1).symm
      rw [h1.neg_one_pow, h2.neg_one_pow] at this
      exact hne this.symm
    · exact h2

noncomputable def pointL (j0 : V) : Var G → F := fun e => if e.1.1 = i ∧ e.1.2 = j0 then -1 else 1

theorem eval_xv (f : Var G → F) (j : V) (h : G.Adj i j) :
    eval f (xv (F := F) G i j) = f ⟨(i, j), h⟩ := by
  rw [xv_adj G i j h, eval_X]

theorem eval_mono_pointL (j0 : V) (hj0 : G.Adj i j0) (m : Var G →₀ ℕ) :
    eval (pointL (F := F) G i j0) (monomial m (1 : F)) = (-1) ^ (m ⟨(i, j0), hj0⟩) := by
  rw [eval_monomial, one_mul]
  have : ∀ e : Var G, pointL (F := F) G i j0 e = if e = ⟨(i, j0), hj0⟩ then -1 else 1 := by
    intro e
    simp only [pointL]
    have : (e.1.1 = i ∧ e.1.2 = j0) ↔ e = ⟨(i, j0), hj0⟩ :=
      ⟨fun h => Subtype.ext (Prod.ext h.1 h.2), fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    simp only [this]
  simp only [this]
  rw [← prod_ite_single' m ⟨(i, j0), hj0⟩ (-1 : F)]
  apply Finsupp.prod_congr
  intro e _
  split_ifs <;> simp

theorem pointL_kills (j0 : V) (hj0 : j0 ∈ nbrOn G Finset.univ i) :
    ∀ p ∈ Ideal.span (localAxioms (F := F) G i), eval (pointL (F := F) G i j0) p = 0 := by
  have hadj0 : G.Adj i j0 := (Finset.mem_filter.mp hj0).2
  have hle : Ideal.span (localAxioms (F := F) G i) ≤ RingHom.ker (eval (pointL (F := F) G i j0)) := by
    rw [Ideal.span_le]
    intro p hp
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hv : ∀ j, j ∈ nbrOn G Finset.univ i → eval (pointL (F := F) G i j0) (xv G i j) =
        if j = j0 then -1 else 1 := by
      intro j hj
      have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
      rw [eval_xv G i _ j hadj]
      simp [pointL]
    rcases hp with ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, j', hj', hne, rfl⟩
    · simp only [map_sub, map_pow, map_one, hv j hj]
      split_ifs <;> simp
    · simp only [map_prod, map_add, map_one]
      apply Finset.prod_eq_zero hj0
      rw [hv j0 hj0]; simp
    · simp only [map_sub, map_mul, map_one, hv j hj, hv j' hj']
      by_cases h : j = j0
      · have : j' ≠ j0 := fun h' => hne (h.trans h'.symm)
        simp [this]
      · simp [h]
  intro p hp
  exact hle hp

theorem localConst_iff (hF : ringChar F ≠ 2) (m : Var G →₀ ℕ) (hm : ∀ e ∈ m.support, e.1.1 = i) :
    (∃ a : F, monomial m (1 : F) - C a ∈ Ideal.span (localAxioms G i)) ↔
      ((∀ j ∈ nbrOn G Finset.univ i, Even (edgeExp G m i j)) ∨
       (∀ j ∈ nbrOn G Finset.univ i, Odd (edgeExp G m i j))) := by
  have hmc := mono_cases G i (Ideal.span (localAxioms (F := F) G i)) m hm
    (fun j hj => local_sq_mem G i j hj) (local_prod_mem G i hF)
  constructor
  · rintro ⟨a, ha⟩
    apply parity_of_signs hF _ (fun j => edgeExp G m i j) a
    intro j hj
    have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
    have := pointL_kills G i j hj _ ha
    rw [map_sub, eval_mono_pointL G i j hadj, eval_C, sub_eq_zero] at this
    simpa [edgeExp, hadj] using this
  · rintro (h | h)
    · exact ⟨1, by rw [C_1]; exact hmc.1 h⟩
    · exact ⟨-1, by
        have e : (C (-1 : F) : MvPolynomial (Var G) F) = -1 := by simp
        rw [e, sub_neg_eq_add]; exact hmc.2 h⟩

noncomputable def pointQ (j0 : V) (h : U → V) : Var G → F := fun e =>
  if e.1.1 = i then (if e.1.2 = j0 then -1 else 1) else (if e.1.2 = h e.1.1 then -1 else 1)

theorem pointQ_kills (j0 : V) (hj0 : j0 ∈ nbrOn G Finset.univ i) (h : U → V)
    (hh : ∀ i', h i' ∈ nbrOn G Finset.univ i') :
    ∀ p ∈ Ideal.span (parityAxioms (F := F) G ∪ Set.range (fun e : Var G => (X e : MvPolynomial (Var G) F) ^ 2 - 1)),
      eval (pointQ (F := F) G i j0 h) p = 0 := by
  set cc : U → V := fun i' => if i' = i then j0 else h i' with hcc
  have hccN : ∀ i', cc i' ∈ nbrOn G Finset.univ i' := by
    intro i'; by_cases hi : i' = i
    · subst hi; simpa [hcc] using hj0
    · simpa [hcc, hi] using hh i'
  have hQ : ∀ e : Var G, pointQ (F := F) G i j0 h e = if e.1.2 = cc e.1.1 then -1 else 1 := by
    intro e; simp only [pointQ, hcc]; split_ifs <;> simp_all
  have hle : Ideal.span (parityAxioms (F := F) G ∪ Set.range (fun e : Var G => (X e : MvPolynomial (Var G) F) ^ 2 - 1))
      ≤ RingHom.ker (eval (pointQ (F := F) G i j0 h)) := by
    rw [Ideal.span_le]
    intro p hp
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hp with ⟨i', rfl⟩ | ⟨e, rfl⟩
    · simp only [map_add, map_prod, map_one]
      have : ∀ j ∈ nbrOn G Finset.univ i', eval (pointQ (F := F) G i j0 h) (xv G i' j) =
          if j = cc i' then -1 else 1 := by
        intro j hj
        have hadj : G.Adj i' j := (Finset.mem_filter.mp hj).2
        rw [eval_xv G i' _ j hadj, hQ]
      rw [Finset.prod_congr rfl this, Finset.prod_eq_single (cc i')]
      · simp
      · intro j _ hj; simp [hj]
      · intro hn; exact absurd (hccN i') hn
    · simp only [map_sub, map_pow, eval_X, map_one, hQ]
      split_ifs <;> simp
  intro p hp
  exact hle hp

theorem globalConst_iff (hF : ringChar F ≠ 2) (hne : ∀ i' : U, (nbrOn G Finset.univ i').Nonempty)
    (m : Var G →₀ ℕ) (hm : ∀ e ∈ m.support, e.1.1 = i) :
    (∃ a : F, monomial m (1 : F) - C a ∈ Ideal.span (parityAxioms G ∪ Set.range (fun e : Var G => (X e : MvPolynomial (Var G) F) ^ 2 - 1))) ↔
      ((∀ j ∈ nbrOn G Finset.univ i, Even (edgeExp G m i j)) ∨
       (∀ j ∈ nbrOn G Finset.univ i, Odd (edgeExp G m i j))) := by
  have hmc := mono_cases G i (Ideal.span (parityAxioms (F := F) G ∪ Set.range (fun e : Var G => (X e : MvPolynomial (Var G) F) ^ 2 - 1))) m hm
    (fun j hj => by
      have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
      rw [xv_adj G i j hadj]
      exact Ideal.subset_span (Or.inr ⟨_, rfl⟩))
    (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  constructor
  · rintro ⟨a, ha⟩
    choose h hh using hne
    apply parity_of_signs hF _ (fun j => edgeExp G m i j) a
    intro j hj
    have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
    have := pointQ_kills G i j hj h hh _ ha
    rw [map_sub, eval_C, sub_eq_zero] at this
    have e : eval (pointQ (F := F) G i j h) (monomial m (1 : F)) =
        eval (pointL (F := F) G i j) (monomial m (1 : F)) := by
      rw [eval_monomial, eval_monomial]
      congr 1
      apply Finsupp.prod_congr
      intro e he
      have := hm e he
      have : pointQ (F := F) G i j h e = pointL (F := F) G i j e := by
        simp [pointQ, pointL, this]
      rw [this]
    rw [e, eval_mono_pointL G i j hadj] at this
    simpa [edgeExp, hadj] using this
  · rintro (h | h)
    · exact ⟨1, by rw [C_1]; exact hmc.1 h⟩
    · exact ⟨-1, by
        have e : (C (-1 : F) : MvPolynomial (Var G) F) = -1 := by simp
        rw [e, sub_neg_eq_add]; exact hmc.2 h⟩

end

end PCNonBool.Dev.P56
end

section
namespace PCNonBool

open Dev.P56 MvPolynomial in
theorem chk_proposition_5_6 {F : Type*} [Field F] {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] (hF : ringChar F ≠ 2) (G : BipGraph U V) :
    ((∀ i' : U, (nbrOn G Finset.univ i').Nonempty) →
      ∀ (i : U) (m : Var G →₀ ℕ), (∀ e ∈ m.support, e.1.1 = i) →
        ((∃ a : F, MvPolynomial.monomial m 1 - MvPolynomial.C a ∈ Ideal.span (localAxioms G i)) ↔
         (∃ a : F, MvPolynomial.monomial m 1 - MvPolynomial.C a ∈
            Ideal.span (parityAxioms G ∪ Set.range (fun e : Var G => MvPolynomial.X e ^ 2 - 1))))) ∧
    ∀ m₁ m₂ : Var G →₀ ℕ, qdegFPHP F G m₁ m₂ = ppdegOn G Finset.univ Finset.univ s(m₁, m₂) := by
  constructor
  · intro hne i m hm
    rw [localConst_iff G i hF m hm, globalConst_iff G i hF hne m hm]
  · intro m₁ m₂
    classical
    simp only [qdegFPHP, ppdegOn, Sym2.lift_mk]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    set M := m₁ + m₂ with hM
    set mf : Var G →₀ ℕ := @Finsupp.filter _ _ _ (fun e : Var G => e.1.1 = i) (fun e => Classical.propDecidable _) M with hmf
    have hsupp : ∀ e ∈ mf.support, e.1.1 = i := by
      intro e he
      rw [Finsupp.mem_support_iff, hmf, Finsupp.filter_apply] at he
      by_contra h
      exact he (if_neg h)
    have hedge : ∀ j, edgeExp G mf i j = edgeExp G M i j := by
      intro j
      unfold edgeExp
      split_ifs with h
      · rw [hmf, Finsupp.filter_apply]; simp
      · rfl
    change (¬ ∃ a : F, monomial mf (1 : F) - C a ∈ Ideal.span (localAxioms G i)) ↔ _
    rw [localConst_iff G i hF mf hsupp]
    simp only [hedge]
    unfold oddHolesOn
    rw [Ne, Ne, Finset.filter_eq_empty_iff, Finset.filter_eq_self]
    simp only [Nat.not_odd_iff_even]
    tauto

end PCNonBool
end

theorem solution : type_of% @PCNonBool.chk_proposition_5_6 := @PCNonBool.chk_proposition_5_6
