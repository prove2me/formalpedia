-- Prove2me | solution 1 for AlMaktryGunay2026.theorem_6_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:55:25.871149+00:00
-- url     : https://prove2.me/submissions/c2742221-5566-4b4d-8042-6c738a13d9b9

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

open AlMaktryGunay2026

namespace P2M_8555edad

open AlMaktryGunay2026 MvPolynomial

variable {F : Type*} [Field F] {n k : ℕ}

noncomputable def mon (r : Fin k → Matrix (Fin n) (Fin n) F) (m : Fin k →₀ ℕ) :
    Matrix (Fin n) (Fin n) F :=
  (List.ofFn fun i => r i ^ m i).prod

noncomputable def Lr (r : Fin k → Matrix (Fin n) (Fin n) F) :
    MvPolynomial (Fin k) F →ₗ[F] Matrix (Fin n) (Fin n) F :=
  (MvPolynomial.basisMonomials (Fin k) F).constr F (mon r)

lemma Lr_monomial (r : Fin k → Matrix (Fin n) (Fin n) F) (m : Fin k →₀ ℕ) (c : F) :
    Lr r (monomial m c) = c • mon r m := by
  have : (monomial m c : MvPolynomial (Fin k) F) = c • monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul]
  congr 1
  unfold Lr
  have h := (MvPolynomial.basisMonomials (Fin k) F).constr_basis F (mon r) m
  rw [MvPolynomial.coe_basisMonomials] at h
  exact h

lemma ordEval_eq (f : MvPolynomial (Fin k) F) (r : Fin k → Matrix (Fin n) (Fin n) F) :
    ordEval f r = Lr r f := by
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum]
  unfold ordEval
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Lr_monomial, Algebra.smul_def]
  rfl

lemma prod_X_pow (v : Fin k → ℕ) :
    (∏ i, (X i : MvPolynomial (Fin k) F) ^ v i) = monomial (Finsupp.equivFunOnFinite.symm v) 1 := by
  rw [MvPolynomial.monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
  · simp
  · intro i; simp

lemma sep (r : Fin k → Matrix (Fin n) (Fin n) F) (p : Fin k → Polynomial F) :
    Lr r (∏ i, Polynomial.aeval (X i : MvPolynomial (Fin k) F) (p i)) =
      (List.ofFn fun i => Polynomial.aeval (r i) (p i)).prod := by
  let M1 : MultilinearMap F (fun _ : Fin k => Polynomial F) (Matrix (Fin n) (Fin n) F) :=
    (Lr r).compMultilinearMap
      ((MultilinearMap.mkPiAlgebra F (Fin k) (MvPolynomial (Fin k) F)).compLinearMap
        (fun i => (Polynomial.aeval (X i : MvPolynomial (Fin k) F)).toLinearMap))
  let M2 : MultilinearMap F (fun _ : Fin k => Polynomial F) (Matrix (Fin n) (Fin n) F) :=
    (MultilinearMap.mkPiAlgebraFin F k (Matrix (Fin n) (Fin n) F)).compLinearMap
      (fun i => (Polynomial.aeval (r i)).toLinearMap)
  have hM : M1 = M2 := by
    apply Module.Basis.ext_multilinear (fun _ => Polynomial.basisMonomials F)
    intro v
    simp only [M1, M2, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, MultilinearMap.mkPiAlgebraFin_apply,
      Polynomial.coe_basisMonomials, AlgHom.toLinearMap_apply, Polynomial.aeval_monomial,
      map_one, one_mul, prod_X_pow, Lr_monomial, one_smul, mon]
    rfl
  have := congrArg (fun M : MultilinearMap F (fun _ : Fin k => Polynomial F)
    (Matrix (Fin n) (Fin n) F) => M p) hM
  simpa [M1, M2] using this


def Nf (n d : ℕ) (F : Type*) [Field F] : Set (Matrix (Fin n) (Fin n) F) :=
  {A | ∀ i j : Fin n, (j : ℕ) < i + d → A i j = 0}

lemma Nf_mul {d e : ℕ} {A B : Matrix (Fin n) (Fin n) F} (hA : A ∈ Nf n d F) (hB : B ∈ Nf n e F) :
    A * B ∈ Nf n (d + e) F := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) < i + d
  · rw [hA i l hl, zero_mul]
  · rw [hB l j (by omega), mul_zero]

lemma Nf_one : (1 : Matrix (Fin n) (Fin n) F) ∈ Nf n 0 F := by
  intro i j hij
  rw [Matrix.one_apply_ne]
  intro h; subst h; omega

lemma Nf_sub {d : ℕ} {A B : Matrix (Fin n) (Fin n) F} (hA : A ∈ Nf n d F) (hB : B ∈ Nf n d F) :
    A - B ∈ Nf n d F := by
  intro i j hij
  rw [Matrix.sub_apply, hA i j hij, hB i j hij, sub_zero]

lemma Nf_pow {d : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : A ∈ Nf n d F) (m : ℕ) :
    A ^ m ∈ Nf n (d * m) F := by
  induction m with
  | zero => rw [pow_zero, mul_zero]; exact Nf_one
  | succ m ih => rw [pow_succ, show d * (m + 1) = d * m + d by ring]; exact Nf_mul ih hA

lemma Nf_mono {d e : ℕ} (hde : d ≤ e) {A : Matrix (Fin n) (Fin n) F} (hA : A ∈ Nf n e F) :
    A ∈ Nf n d F := fun i j h => hA i j (by omega)

lemma Nf_top {A : Matrix (Fin n) (Fin n) F} (hA : A ∈ Nf n n F) : A = 0 := by
  ext i j
  exact hA i j (by omega)

lemma Ut_iff {A : Matrix (Fin n) (Fin n) F} : A ∈ Ut n F ↔ A ∈ Nf n 0 F := by
  constructor
  · intro h i j hij
    exact h (show j < i from Fin.lt_def.mpr (by omega))
  · intro h i j hij
    exact h i j (by simpa using Fin.lt_def.mp hij)

lemma diag_pow {A : Matrix (Fin n) (Fin n) F} (hA : A ∈ Nf n 0 F) (m : ℕ) (i : Fin n) :
    (A ^ m) i i = (A i i) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ih, pow_succ]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [Nf_pow hA m i l (by simp; exact Fin.lt_def.mp h), zero_mul]
      · rw [hA l i (by simp; exact Fin.lt_def.mp h), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

lemma frob_mem [Fintype F] {A : Matrix (Fin n) (Fin n) F} (hA : A ∈ Nf n 0 F) :
    A ^ Fintype.card F - A ∈ Nf n 1 F := by
  intro i j hij
  rcases Nat.lt_or_ge (j : ℕ) i with h | h
  · rw [Matrix.sub_apply, Nf_pow hA _ i j (by simpa using h), hA i j (by simpa using h),
      sub_zero]
  · have : j = i := Fin.ext (by omega)
    subst this
    rw [Matrix.sub_apply, diag_pow hA, FiniteField.pow_card, sub_self]

lemma ofFn_prod_mem : ∀ {k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) F) (d : Fin k → ℕ),
    (∀ i, M i ∈ Nf n (d i) F) → (List.ofFn M).prod ∈ Nf n (∑ i, d i) F
  | 0, M, d, _ => by simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty,
      Finset.sum_empty]; exact Nf_one
  | k + 1, M, d, h => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact Nf_mul (h 0) (ofFn_prod_mem (fun i => M i.succ) (fun i => d i.succ) (fun i => h i.succ))


open scoped Pointwise

lemma key_prod [Fintype F] (r : Fin k → Matrix (Fin n) (Fin n) F) (hr : ∀ i, r i ∈ Nf n 0 F)
    (b : Fin k →₀ ℕ) (c : Fin n → Fin k) :
    Lr r ((monomial b 1 : MvPolynomial (Fin k) F) *
      ∏ j, ((X (c j) : MvPolynomial (Fin k) F) ^ Fintype.card F - X (c j))) = 0 := by
  classical
  set m : Fin k → ℕ := fun i => (Finset.univ.filter (fun j => c j = i)).card with hm
  have h1 : (monomial b 1 : MvPolynomial (Fin k) F) *
      ∏ j, ((X (c j) : MvPolynomial (Fin k) F) ^ Fintype.card F - X (c j)) =
      ∏ i, Polynomial.aeval (X i : MvPolynomial (Fin k) F)
        ((Polynomial.X : Polynomial F) ^ b i *
          ((Polynomial.X : Polynomial F) ^ Fintype.card F - Polynomial.X) ^ m i) := by
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [MvPolynomial.monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
      intro i; simp
    · rw [← Finset.prod_fiberwise Finset.univ c
        (fun j => (X (c j) : MvPolynomial (Fin k) F) ^ Fintype.card F - X (c j))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.prod_const]
  rw [h1, sep]
  apply Nf_top
  have hsum : ∑ i, m i = n := by
    simp only [hm]
    rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (c j))]
    simp
  refine Nf_mono (d := n) (e := ∑ i, m i) (by rw [hsum]) ?_
  apply ofFn_prod_mem
  intro i
  simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X]
  have := Nf_mul (Nf_pow (hr i) (b i)) (Nf_pow (frob_mem (hr i)) (m i))
  simpa using this

lemma back [Fintype F] (r : Fin k → Matrix (Fin n) (Fin n) F) (hr : ∀ i, r i ∈ Nf n 0 F)
    (f : MvPolynomial (Fin k) F)
    (hf : f ∈ Ideal.span (Set.range fun i : Fin k =>
        (MvPolynomial.X i ^ Fintype.card F - MvPolynomial.X i : MvPolynomial (Fin k) F)) ^ n) :
    Lr r f = 0 := by
  have hf' : f ∈ Submodule.span (MvPolynomial (Fin k) F) ((Set.range fun i : Fin k =>
      (MvPolynomial.X i ^ Fintype.card F - MvPolynomial.X i : MvPolynomial (Fin k) F)) ^ n) := by
    rw [← Submodule.span_pow]; exact hf
  clear hf
  suffices H : ∀ h, Lr r (h * f) = 0 by simpa using H 1
  induction hf' using Submodule.span_induction with
  | mem x hx =>
    intro h
    obtain ⟨g, hg⟩ := Set.mem_pow.mp hx
    choose c hc using fun j => (g j).2
    rw [← hg, List.prod_ofFn]
    have : (∏ j, (g j : MvPolynomial (Fin k) F)) =
        ∏ j, ((X (c j) : MvPolynomial (Fin k) F) ^ Fintype.card F - X (c j)) :=
      Finset.prod_congr rfl fun j _ => (hc j).symm
    rw [this]
    conv_lhs => rw [MvPolynomial.as_sum h]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [show (monomial b (coeff b h) : MvPolynomial (Fin k) F) = coeff b h • monomial b 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], smul_mul_assoc, map_smul, key_prod r hr b c,
      smul_zero]
  | zero => intro h; simp
  | add x y _ _ hx hy => intro h; rw [mul_add, map_add, hx, hy, add_zero]
  | smul a x _ hx => intro h; rw [smul_eq_mul, ← mul_assoc]; exact hx (h * a)


lemma transl (lam : Fin k → F) (N : Fin k → Matrix (Fin n) (Fin n) F)
    (f : MvPolynomial (Fin k) F) :
    Lr N (aeval (fun i => X i + C (lam i)) f) =
      Lr (fun i => algebraMap F (Matrix (Fin n) (Fin n) F) (lam i) + N i) f := by
  have H : (Lr N).comp
      (aeval (fun i => X i + C (lam i) : Fin k → MvPolynomial (Fin k) F)).toLinearMap =
      Lr (fun i => algebraMap F (Matrix (Fin n) (Fin n) F) (lam i) + N i) := by
    apply (MvPolynomial.basisMonomials (Fin k) F).ext
    intro m
    rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Lr_monomial, one_smul, MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp)]
    have h2 : (∏ i, (X i + C (lam i) : MvPolynomial (Fin k) F) ^ m i) =
        ∏ i, Polynomial.aeval (X i : MvPolynomial (Fin k) F)
          (((Polynomial.X : Polynomial F) + Polynomial.C (lam i)) ^ m i) := by
      simp [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [h2, sep]
    unfold mon
    congr 1
    simp [Polynomial.aeval_C, add_comm]
  exact congrArg (fun L => L f) H

def word {k : ℕ} (a : Fin k → ℕ) : List (Fin k) := (List.ofFn fun i => List.replicate (a i) i).flatten

lemma word_length (a : Fin k → ℕ) : (word a).length = ∑ i, a i := by
  simp [word, List.length_flatten, List.sum_ofFn]

lemma word_count (a : Fin k → ℕ) (i : Fin k) : (word a).count i = a i := by
  simp [word, List.count_flatten, List.sum_ofFn, List.count_replicate]

def Walk (L : List (Fin k)) : ℕ → List (Fin k) → Prop
  | _, [] => True
  | t, i :: l => L[t]? = some i ∧ Walk L (t+1) l

instance walkDec (L : List (Fin k)) : ∀ (t : ℕ) (l : List (Fin k)), Decidable (Walk L t l)
  | _, [] => isTrue trivial
  | t, i :: l => by
    unfold Walk
    haveI := walkDec L (t+1) l
    infer_instance

lemma walk_iff (L : List (Fin k)) : ∀ (l : List (Fin k)) (x : ℕ),
    Walk L x l ↔ ∀ t < l.length, L[x + t]? = l[t]?
  | [], x => by simp [Walk]
  | i :: l, x => by
    rw [Walk, walk_iff L l (x+1)]
    constructor
    · rintro ⟨h0, h1⟩ t ht
      cases t with
      | zero => simpa using h0
      | succ s =>
        have := h1 s (by simpa using ht)
        rw [show x + (s + 1) = x + 1 + s by ring, this]
        simp
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun t ht => ?_⟩
      have := h (t+1) (by simpa using ht)
      rw [show x + 1 + t = x + (t + 1) by ring, this]
      simp

noncomputable def testN (L : List (Fin k)) (i : Fin k) : Matrix (Fin n) (Fin n) F :=
  fun x y => if (y : ℕ) = x + 1 ∧ L[(x : ℕ)]? = some i then 1 else 0

lemma testN_mul (L : List (Fin k)) (i : Fin k) (B : Matrix (Fin n) (Fin n) F) (x y : Fin n) :
    ((testN L i : Matrix (Fin n) (Fin n) F) * B) x y =
      if h : (x : ℕ) + 1 < n ∧ L[(x : ℕ)]? = some i then B ⟨x + 1, h.1⟩ y else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : (x : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨x + 1, hx⟩]
    · by_cases hL : L[(x : ℕ)]? = some i
      · rw [dif_pos ⟨hx, hL⟩]; simp [testN, hL]
      · rw [dif_neg (fun h => hL h.2)]; simp [testN, hL]
    · intro z _ hz
      simp only [testN]
      rw [if_neg (fun h => hz (Fin.ext h.1)), zero_mul]
    · simp
  · rw [dif_neg (fun h => hx h.1)]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [testN]
    rw [if_neg (fun h => hx (by have := z.2; omega)), zero_mul]

lemma walk_cons (L : List (Fin k)) (t : ℕ) (i : Fin k) (l : List (Fin k)) :
    Walk L t (i :: l) ↔ L[t]? = some i ∧ Walk L (t+1) l := Iff.rfl

lemma testN_prod (L : List (Fin k)) : ∀ (l : List (Fin k)) (x y : Fin n),
    ((l.map (testN (F := F) L)).prod) x y =
      if (y : ℕ) = x + l.length ∧ Walk L x l then 1 else 0
  | [], x, y => by
    rw [List.map_nil, List.prod_nil]
    by_cases h : x = y
    · subst h
      rw [Matrix.one_apply_eq, if_pos (show ((x : ℕ) = x + [].length ∧ Walk L x []) from
        ⟨by simp, trivial⟩)]
    · rw [Matrix.one_apply_ne h, if_neg]
      rintro ⟨h1, -⟩
      exact h (Fin.ext (by simp at h1; omega))
  | i :: l, x, y => by
    rw [List.map_cons, List.prod_cons, testN_mul]
    by_cases h : (x : ℕ) + 1 < n ∧ L[(x : ℕ)]? = some i
    · rw [dif_pos h, testN_prod L l]
      by_cases h2 : (y : ℕ) = (x + 1) + l.length ∧ Walk L (x + 1) l
      · rw [if_pos h2, if_pos (show (y : ℕ) = x + (i :: l).length ∧ Walk L x (i :: l) from
          ⟨by simp; omega, (walk_cons L x i l).mpr ⟨h.2, h2.2⟩⟩)]
      · rw [if_neg h2, if_neg]
        rintro ⟨h3, h4⟩
        exact h2 ⟨by simp at h3; omega, ((walk_cons L x i l).mp h4).2⟩
    · rw [dif_neg h, if_neg]
      rintro ⟨h3, h4⟩
      exact h ⟨by have := y.2; simp at h3; omega, ((walk_cons L x i l).mp h4).1⟩

lemma mon_eq_word (N : Fin k → Matrix (Fin n) (Fin n) F) (b : Fin k →₀ ℕ) :
    mon N b = ((word b).map N).prod := by
  unfold mon word
  rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  simp [List.map_replicate, List.prod_replicate]

lemma mon_testN (a b : Fin k →₀ ℕ) (hd : ∑ i, a i < n) :
    mon (testN (n := n) (F := F) (word a)) b ⟨0, by omega⟩ ⟨∑ i, a i, hd⟩ =
      if b = a then 1 else 0 := by
  rw [mon_eq_word, testN_prod]
  by_cases hb : b = a
  · subst hb
    rw [if_pos rfl, if_pos (show ((∑ i, b i : ℕ) = (0 : ℕ) + (word b).length ∧
      Walk (word b) 0 (word b)) from
      ⟨by rw [word_length]; simp, (walk_iff _ _ _).mpr (fun t _ => by simp)⟩)]
  · rw [if_neg hb, if_neg]
    rintro ⟨h1, h2⟩
    rw [walk_iff] at h2
    apply hb
    have hlen : (word b).length = (word a).length := by
      rw [word_length a]; simp at h1; omega
    have hw : word b = word a := by
      apply List.ext_getElem?
      intro t
      by_cases ht : t < (word b).length
      · have := h2 t ht
        simpa using this.symm
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    ext i
    rw [← word_count b i, ← word_count a i, hw]

lemma extract (g : MvPolynomial (Fin k) F) (a : Fin k →₀ ℕ) (hd : ∑ i, a i < n) :
    (Lr (testN (n := n) (F := F) (word a)) g) ⟨0, by omega⟩ ⟨∑ i, a i, hd⟩ = coeff a g := by
  conv_lhs => rw [MvPolynomial.as_sum g]
  rw [map_sum, Matrix.sum_apply]
  simp only [Lr_monomial, Matrix.smul_apply, smul_eq_mul, mon_testN a _ hd, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp ha]

lemma mem_J_pow (g : MvPolynomial (Fin k) F)
    (h : ∀ a : Fin k →₀ ℕ, ∑ i, a i < n → coeff a g = 0) :
    g ∈ Ideal.span (Set.range (X : Fin k → MvPolynomial (Fin k) F)) ^ n := by
  rw [MvPolynomial.as_sum g]
  refine Ideal.sum_mem _ fun a ha => ?_
  have hn : n ≤ ∑ i, a i := by
    by_contra hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a (not_le.mp hlt))
  rw [show (monomial a (coeff a g) : MvPolynomial (Fin k) F) = C (coeff a g) * ∏ i, X i ^ a i by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]]
  refine Ideal.mul_mem_left _ _ ?_
  refine Ideal.pow_le_pow_right hn ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _


lemma mem_m_pow (lam : Fin k → F) (f : MvPolynomial (Fin k) F)
    (hg : aeval (fun i => X i + C (lam i)) f ∈
      Ideal.span (Set.range (X : Fin k → MvPolynomial (Fin k) F)) ^ n) :
    f ∈ Ideal.span (Set.range fun i => (X i - C (lam i) : MvPolynomial (Fin k) F)) ^ n := by
  set T : MvPolynomial (Fin k) F →ₐ[F] MvPolynomial (Fin k) F :=
    aeval (fun i => X i - C (lam i)) with hT
  have hTT : T (aeval (fun i => X i + C (lam i)) f) = f := by
    have H : T.comp (aeval (fun i => X i + C (lam i))) = AlgHom.id F _ := by
      apply MvPolynomial.algHom_ext; intro i; simp [T]
    exact congrArg (fun φ : MvPolynomial (Fin k) F →ₐ[F] MvPolynomial (Fin k) F => φ f) H
  rw [← hTT]
  have h1 := Ideal.mem_map_of_mem T hg
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h1
  have h2 : (⇑T ∘ X) = fun i => (X i - C (lam i) : MvPolynomial (Fin k) F) := by
    funext i; simp [T]
  rw [h2] at h1
  exact h1

lemma prodXsubC [Fintype F] (i : Fin k) :
    (∏ c : F, (X i - C c : MvPolynomial (Fin k) F)) = X i ^ Fintype.card F - X i := by
  have h := FiniteField.roots_X_pow_card_sub_X F
  have hmonic : ((Polynomial.X : Polynomial F) ^ Fintype.card F - Polynomial.X).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast Fintype.one_lt_card
  have hcard : Multiset.card ((Polynomial.X : Polynomial F) ^ Fintype.card F - Polynomial.X).roots =
      ((Polynomial.X : Polynomial F) ^ Fintype.card F - Polynomial.X).natDegree := by
    rw [h, FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
    simp
  have h3 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  rw [h, ← Finset.prod_eq_multiset_prod] at h3
  have h4 := congrArg (Polynomial.aeval (X i : MvPolynomial (Fin k) F)) h3
  simpa [map_prod, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using h4

lemma prod_m_le [Fintype F] [DecidableEq F] :
    (∏ lam : Fin k → F,
      Ideal.span (Set.range fun i => (X i - C (lam i) : MvPolynomial (Fin k) F))) ≤
      Ideal.span (Set.range fun i : Fin k =>
        (X i ^ Fintype.card F - X i : MvPolynomial (Fin k) F)) := by
  rw [Ideal.prod_span, Ideal.span_le]
  intro x hx
  rw [Set.mem_finsetProd] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  choose c hc using fun lam => hg (Finset.mem_univ lam)
  obtain ⟨i, hi⟩ : ∃ i, ∀ μ : F, ∃ lam : Fin k → F, c lam = i ∧ lam i = μ := by
    by_contra hne
    simp only [not_exists, not_forall, not_and] at hne
    choose μ hμ using hne
    exact hμ (c μ) μ rfl rfl
  choose s hs using hi
  have hinj : Function.Injective s := by
    intro μ1 μ2 h
    have := congrArg (fun v => v i) h
    simp only [(hs μ1).2, (hs μ2).2] at this
    exact this
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image s)),
    Finset.prod_image (fun a _ b _ h => hinj h)]
  apply Ideal.mul_mem_left
  have : ∏ μ, g (s μ) = X i ^ Fintype.card F - X i := by
    rw [← prodXsubC i]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [← hc, (hs μ).1]
    simp only [(hs μ).2]
  rw [this]
  exact Ideal.subset_span ⟨i, rfl⟩

lemma inter_le [Fintype F] [DecidableEq F] (f : MvPolynomial (Fin k) F)
    (h : ∀ lam : Fin k → F,
      f ∈ Ideal.span (Set.range fun i => (X i - C (lam i) : MvPolynomial (Fin k) F)) ^ n) :
    f ∈ Ideal.span (Set.range fun i : Fin k =>
      (X i ^ Fintype.card F - X i : MvPolynomial (Fin k) F)) ^ n := by
  set m : (Fin k → F) → Ideal (MvPolynomial (Fin k) F) :=
    fun lam => Ideal.span (Set.range fun i => (X i - C (lam i) : MvPolynomial (Fin k) F)) with hm
  have hcop : ∀ lam mu : Fin k → F, lam ≠ mu → IsCoprime (m lam) (m mu) := by
    intro lam mu hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (X i - C (lam i) : MvPolynomial (Fin k) F) ∈ m lam ⊔ m mu :=
      Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    have h2 : (X i - C (mu i) : MvPolynomial (Fin k) F) ∈ m lam ⊔ m mu :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    have h3 := Ideal.mul_mem_left _ (C (mu i - lam i)⁻¹) (Ideal.sub_mem _ h1 h2)
    convert h3 using 1
    rw [show (X i - C (lam i) : MvPolynomial (Fin k) F) - (X i - C (mu i)) = C (mu i - lam i) by
      rw [map_sub]; ring, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hi)), map_one]
  have h1 : f ∈ ∏ lam : Fin k → F, (m lam) ^ n := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · rw [Submodule.mem_iInf]
      intro lam
      rw [Submodule.mem_iInf]
      intro _
      exact h lam
    · intro lam _ mu _ hne
      exact (hcop lam mu hne).pow
  rw [Finset.prod_pow] at h1
  exact Ideal.pow_right_mono prod_m_le n h1

end P2M_8555edad

open Polynomial

theorem solution (F : Type*) [Field F] [Fintype F] (n k : ℕ)
    (f : MvPolynomial (Fin k) F) :
    (∀ r : Fin k → Matrix (Fin n) (Fin n) F, (∀ i, r i ∈ Ut n F) → ordEval f r = 0) ↔
      f ∈ Ideal.span (Set.range fun i : Fin k =>
        (MvPolynomial.X i ^ Fintype.card F - MvPolynomial.X i : MvPolynomial (Fin k) F)) ^ n := by
  classical
  constructor
  · intro H
    apply P2M_8555edad.inter_le
    intro lam
    apply P2M_8555edad.mem_m_pow lam
    apply P2M_8555edad.mem_J_pow
    intro a ha
    rw [← P2M_8555edad.extract _ a ha, P2M_8555edad.transl, ← P2M_8555edad.ordEval_eq,
      H _ (fun i => ?_)]
    · rfl
    · rw [P2M_8555edad.Ut_iff]
      intro x y hxy
      have hne : x ≠ y := fun h => by subst h; omega
      simp only [Matrix.add_apply, Matrix.algebraMap_matrix_apply, if_neg hne,
        P2M_8555edad.testN]
      rw [if_neg (by omega)]
      simp
  · intro hf r hr
    rw [P2M_8555edad.ordEval_eq]
    exact P2M_8555edad.back r (fun i => P2M_8555edad.Ut_iff.mp (hr i)) f hf
