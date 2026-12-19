-- Prove2me | solution 1 for ProperEqExtensive.L56.box_system
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:32:37.780096+00:00
-- url     : https://prove2.me/submissions/ca77d4e7-eaac-4505-98ff-29a9e739fb32

import Mathlib
import Theorems.hex_05.hex_ae.Thm_ProperEqExtensive_L56_clauses_iff_values

-- ===== Solutions/BXS/A.lean =====

noncomputable section
open MvPolynomial

namespace ProperEqExtensive.BXS
open ProperEqExtensive

/-! ### ℓ¹ norm of integer polynomials -/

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

theorem L_sub {σ : Type} (p q : MvPolynomial σ ℤ) : L (p - q) ≤ L p + L q := by
  rw [sub_eq_add_neg]; exact (L_add _ _).trans (by rw [L_neg])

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

theorem L_one {σ : Type} : L (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, L_C]; rfl

theorem L_zero {σ : Type} : L (0 : MvPolynomial σ ℤ) = 0 := by simp [L]

theorem L_sq {σ : Type} (p : MvPolynomial σ ℤ) : L (p ^ 2) ≤ L p ^ 2 := by
  rw [pow_two, pow_two]; exact L_mul _ _

theorem coeff_le_L {σ : Type} (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) : |p.coeff m| ≤ L p := by
  classical
  by_cases h : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => |p.coeff m|) (fun _ _ => abs_nonneg _) h
  · rw [MvPolynomial.notMem_support_iff.mp h, abs_zero]; exact L_nonneg p

theorem L_list_sum {σ : Type} (l : List (MvPolynomial σ ℤ)) : L l.sum ≤ (l.map L).sum := by
  induction l with
  | nil => simp [L_zero]
  | cons a l ih => simp only [List.sum_cons, List.map_cons]; exact (L_add _ _).trans (by linarith)

/-! ### Variables and reading -/

def vr (K t : ℕ) : MvPolynomial (Fin K) ℤ := if h : t < K then X ⟨t, h⟩ else 0

def rd (K : ℕ) (x : Fin K → ℝ) (t : ℕ) : ℝ := if h : t < K then x ⟨t, h⟩ else 0

theorem aeval_vr (K : ℕ) (x : Fin K → ℝ) (t : ℕ) : aeval x (vr K t) = rd K x t := by
  unfold vr rd; split_ifs <;> simp

theorem L_vr (K t : ℕ) : L (vr K t) ≤ 1 := by
  unfold vr; split_ifs
  · rw [L_X]
  · rw [L_zero]; norm_num

theorem deg_vr (K t : ℕ) : (vr K t).totalDegree ≤ 1 := by
  unfold vr; split_ifs
  · rw [totalDegree_X]
  · simp

/-! ### Layout of the variables -/

def yv (n i : ℕ) : ℕ := 1 + n + i
def rv (n m i : ℕ) : ℕ := 1 + n + m + i
def sv (n m i : ℕ) : ℕ := 1 + n + 2 * m + i
def av (n m i : ℕ) : ℕ := 1 + n + 3 * m + i
def bv (n m i : ℕ) : ℕ := 1 + 2 * n + 3 * m + i
def pv (n m i : ℕ) : ℕ := 1 + 3 * n + 3 * m + i
def qv (n m i : ℕ) : ℕ := 1 + 4 * n + 3 * m + i
def ev (n m : ℕ) : ℕ := 1 + 5 * n + 3 * m
def tv (n m : ℕ) : ℕ := 2 + 5 * n + 3 * m
def wv (n m : ℕ) : ℕ := 3 + 5 * n + 3 * m

/-! ### Equations -/

def geqs (K n m i : ℕ) : Gate → List (MvPolynomial (Fin K) ℤ)
  | .input k => [vr K (yv n i) - vr K k, vr K (rv n m i), vr K (sv n m i)]
  | .const q => [C (q.den : ℤ) * vr K (yv n i) - C q.num, vr K (rv n m i), vr K (sv n m i)]
  | .add a b => [vr K (yv n i) - (vr K (yv n a) + vr K (yv n b)), vr K (rv n m i), vr K (sv n m i)]
  | .sub a b => [vr K (yv n i) - (vr K (yv n a) - vr K (yv n b)), vr K (rv n m i), vr K (sv n m i)]
  | .mul a b => [vr K (yv n i) - vr K (yv n a) * vr K (yv n b), vr K (rv n m i), vr K (sv n m i)]
  | .max a b => [C 2 * vr K (yv n i) - vr K (yv n a) - vr K (yv n b) - vr K (rv n m i),
      vr K (rv n m i) - vr K (sv n m i) ^ 2,
      vr K (rv n m i) ^ 2 - (vr K (yv n a) - vr K (yv n b)) ^ 2]
  | .min a b => [C 2 * vr K (yv n i) - vr K (yv n a) - vr K (yv n b) + vr K (rv n m i),
      vr K (rv n m i) - vr K (sv n m i) ^ 2,
      vr K (rv n m i) ^ 2 - (vr K (yv n a) - vr K (yv n b)) ^ 2]

def gsem (z : ℕ → ℝ) (n m i : ℕ) : Gate → Prop
  | .input k => z (yv n i) = z k ∧ z (rv n m i) = 0 ∧ z (sv n m i) = 0
  | .const q => (q.den : ℝ) * z (yv n i) = q.num ∧ z (rv n m i) = 0 ∧ z (sv n m i) = 0
  | .add a b => z (yv n i) = z (yv n a) + z (yv n b) ∧ z (rv n m i) = 0 ∧ z (sv n m i) = 0
  | .sub a b => z (yv n i) = z (yv n a) - z (yv n b) ∧ z (rv n m i) = 0 ∧ z (sv n m i) = 0
  | .mul a b => z (yv n i) = z (yv n a) * z (yv n b) ∧ z (rv n m i) = 0 ∧ z (sv n m i) = 0
  | .max a b => 2 * z (yv n i) = z (yv n a) + z (yv n b) + z (rv n m i) ∧
      z (rv n m i) = z (sv n m i) ^ 2 ∧ z (rv n m i) ^ 2 = (z (yv n a) - z (yv n b)) ^ 2
  | .min a b => 2 * z (yv n i) = z (yv n a) + z (yv n b) - z (rv n m i) ∧
      z (rv n m i) = z (sv n m i) ^ 2 ∧ z (rv n m i) ^ 2 = (z (yv n a) - z (yv n b)) ^ 2

theorem geqs_iff (K n m i : ℕ) (g : Gate) (x : Fin K → ℝ) :
    (∀ e ∈ geqs K n m i g, aeval x e = 0) ↔ gsem (rd K x) n m i g := by
  cases g <;> simp only [geqs, gsem, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, map_sub, map_add, map_mul, map_pow, aeval_vr, map_intCast,
    map_natCast, map_ofNat, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_ofNat] <;>
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> push_cast at * <;> linarith

def oeq (K n : ℕ) (F : Circuit) (o : ℕ) : MvPolynomial (Fin K) ℤ :=
  vr K (yv n (F.outs.getD o 0)) - vr K (1 + o)

def seqs (K n m M : ℕ) (j : ℕ → ℕ) (i : ℕ) : List (MvPolynomial (Fin K) ℤ) :=
  [vr K (1 + i) - vr K (av n m i) ^ 2, 1 - vr K (1 + i) - vr K (bv n m i) ^ 2,
   1 - (C (M : ℤ) * vr K (1 + i) - C (j i : ℤ)) - vr K (pv n m i) ^ 2,
   1 + (C (M : ℤ) * vr K (1 + i) - C (j i : ℤ)) - vr K (qv n m i) ^ 2]

def ssem (z : ℕ → ℝ) (n m M : ℕ) (j : ℕ → ℕ) (i : ℕ) : Prop :=
  z (1 + i) = z (av n m i) ^ 2 ∧ 1 - z (1 + i) = z (bv n m i) ^ 2 ∧
  1 - ((M : ℝ) * z (1 + i) - j i) = z (pv n m i) ^ 2 ∧
  1 + ((M : ℝ) * z (1 + i) - j i) = z (qv n m i) ^ 2

theorem seqs_iff (K n m M : ℕ) (j : ℕ → ℕ) (i : ℕ) (x : Fin K → ℝ) :
    (∀ e ∈ seqs K n m M j i, aeval x e = 0) ↔ ssem (rd K x) n m M j i := by
  simp only [seqs, ssem, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, map_sub, map_add, map_mul, map_pow, aeval_vr, map_one,
    map_natCast, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def eeqs (K n m : ℕ) : List (MvPolynomial (Fin K) ℤ) :=
  [1 - vr K 0 - vr K (ev n m) ^ 2, vr K 0 * vr K (tv n m) - 1, vr K 0 - vr K (wv n m) ^ 2]

def esem (z : ℕ → ℝ) (n m : ℕ) : Prop :=
  1 - z 0 = z (ev n m) ^ 2 ∧ z 0 * z (tv n m) = 1 ∧ z 0 = z (wv n m) ^ 2

theorem eeqs_iff (K n m : ℕ) (x : Fin K → ℝ) :
    (∀ e ∈ eeqs K n m, aeval x e = 0) ↔ esem (rd K x) n m := by
  simp only [eeqs, esem, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, map_sub, map_mul, map_pow, aeval_vr, map_one]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

def gat (F : Circuit) (i : ℕ) : Gate := F.gates.getD i (.const 0)

def eqs (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) : List (MvPolynomial (Fin K) ℤ) :=
  (List.range F.gates.length).flatMap (fun i => geqs K n F.gates.length i (gat F i)) ++
  (List.range n).map (oeq K n F) ++
  (List.range n).flatMap (seqs K n F.gates.length M j) ++ eeqs K n F.gates.length

def Sem (z : ℕ → ℝ) (n M : ℕ) (j : ℕ → ℕ) (F : Circuit) : Prop :=
  (∀ i, i < F.gates.length → gsem z n F.gates.length i (gat F i)) ∧
  (∀ o, o < n → z (yv n (F.outs.getD o 0)) = z (1 + o)) ∧
  (∀ i, i < n → ssem z n F.gates.length M j i) ∧ esem z n F.gates.length

theorem eqs_iff (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) (x : Fin K → ℝ) :
    (∀ e ∈ eqs K n M j F, aeval x e = 0) ↔ Sem (rd K x) n M j F := by
  simp only [eqs, Sem, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · intro h
    refine ⟨fun i hi => (geqs_iff _ _ _ _ _ x).1 fun e he => h e (Or.inl (Or.inl (Or.inl ⟨i, hi, he⟩))),
      fun o ho => ?_, fun i hi => (seqs_iff _ _ _ _ _ _ x).1 fun e he => h e (Or.inl (Or.inr ⟨i, hi, he⟩)),
      (eeqs_iff _ _ _ x).1 fun e he => h e (Or.inr he)⟩
    have := h _ (Or.inl (Or.inl (Or.inr ⟨o, ho, rfl⟩)))
    simp only [oeq, map_sub, aeval_vr] at this
    linarith
  · rintro ⟨h1, h2, h3, h4⟩ e he
    rcases he with ((⟨i, hi, he⟩ | ⟨o, ho, rfl⟩) | ⟨i, hi, he⟩) | he
    · exact (geqs_iff _ _ _ _ _ x).2 (h1 i hi) e he
    · simp only [oeq, map_sub, aeval_vr]; rw [h2 o ho]; ring
    · exact (seqs_iff _ _ _ _ _ _ x).2 (h3 i hi) e he
    · exact (eeqs_iff _ _ _ x).2 h4 e he

theorem lsum_zero_iff (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) : l.sum = 0 ↔ ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    have h1 := h.1
    have h2 : 0 ≤ l.sum := List.sum_nonneg h.2
    constructor
    · intro hs
      have hb : b = 0 := by linarith
      exact ⟨hb, (ih h.2).1 (by linarith)⟩
    · rintro ⟨hb, hl⟩; rw [hb, (ih h.2).2 hl]; simp

def Qp (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) : MvPolynomial (Fin K) ℤ :=
  ((eqs K n M j F).map (fun e => e ^ 2)).sum

theorem Qp_zero_iff (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) (x : Fin K → ℝ) :
    aeval x (Qp K n M j F) = 0 ↔ Sem (rd K x) n M j F := by
  rw [← eqs_iff]
  unfold Qp
  rw [map_list_sum, List.map_map]
  have hnn : ∀ a ∈ (eqs K n M j F).map ((aeval x) ∘ fun e => e ^ 2), (0 : ℝ) ≤ a := by
    intro a ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha
    simp only [Function.comp, map_pow]; positivity
  rw [lsum_zero_iff _ hnn]
  constructor
  · intro h e he
    have := h _ (List.mem_map.2 ⟨e, he, rfl⟩)
    simp only [Function.comp, map_pow] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · intro h a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    simp only [Function.comp, map_pow, h e he]; norm_num

end ProperEqExtensive.BXS


-- ===== Solutions/BXS/B.lean =====

noncomputable section
open MvPolynomial

namespace ProperEqExtensive.BXS
open ProperEqExtensive

theorem gat_eq (F : Circuit) (i : ℕ) (h : i < F.gates.length) : gat F i = F.gates[i] := by
  unfold gat; rw [List.getD_eq_getElem _ _ h]

theorem r_eq_abs (a b r s : ℝ) (h2 : r = s ^ 2) (h3 : r ^ 2 = (a - b) ^ 2) : r = |a - b| := by
  have hr : 0 ≤ r := by rw [h2]; positivity
  exact (pow_left_inj₀ hr (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; exact h3)

theorem max_of_sem (a b y r s : ℝ) (h1 : 2 * y = a + b + r) (h2 : r = s ^ 2)
    (h3 : r ^ 2 = (a - b) ^ 2) : y = max a b := by
  have := r_eq_abs a b r s h2 h3
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith)] at this; rw [max_eq_right h]; linarith
  · rw [abs_of_nonneg (by linarith)] at this; rw [max_eq_left h]; linarith

theorem min_of_sem (a b y r s : ℝ) (h1 : 2 * y = a + b - r) (h2 : r = s ^ 2)
    (h3 : r ^ 2 = (a - b) ^ 2) : y = min a b := by
  have := r_eq_abs a b r s h2 h3
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith)] at this; rw [min_eq_left h]; linarith
  · rw [abs_of_nonneg (by linarith)] at this; rw [min_eq_right h]; linarith

theorem clauses_of_sem (z : ℕ → ℝ) (n M : ℕ) (j : ℕ → ℕ) (F : Circuit) (h : Sem z n M j F) :
    F.Clauses z (fun i => z (yv n i)) := by
  intro i hi
  have hg := h.1 i hi
  rw [gat_eq F i hi] at hg
  generalize F.gates[i] = g at hg ⊢
  cases g with
  | input k => exact hg.1
  | const q =>
    show z (yv n i) = (q : ℝ)
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [Rat.cast_def, eq_div_iff hd]; linarith [hg.1]
  | add a b => exact hg.1
  | sub a b => exact hg.1
  | mul a b => exact hg.1
  | max a b =>
    have := max_of_sem _ _ _ _ _ hg.1 hg.2.1 hg.2.2
    show (z (yv n b) ≤ z (yv n a) → z (yv n i) = z (yv n a)) ∧
      (z (yv n a) ≤ z (yv n b) → z (yv n i) = z (yv n b))
    exact ⟨fun hh => by rw [this, max_eq_left hh], fun hh => by rw [this, max_eq_right hh]⟩
  | min a b =>
    have := min_of_sem _ _ _ _ _ hg.1 hg.2.1 hg.2.2
    show (z (yv n b) ≤ z (yv n a) → z (yv n i) = z (yv n b)) ∧
      (z (yv n a) ≤ z (yv n b) → z (yv n i) = z (yv n a))
    exact ⟨fun hh => by rw [this, min_eq_right hh], fun hh => by rw [this, min_eq_left hh]⟩

theorem outs_lt (F : Circuit) (n : ℕ) (hF : F.HasShape (1 + n) n) (o : ℕ) (ho : o < n) :
    F.outs.getD o 0 < F.gates.length := by
  have hl : o < F.outs.length := by rw [hF.2.2]; exact ho
  rw [List.getD_eq_getElem _ _ hl]
  exact hF.1.2 _ (List.getElem_mem hl)

theorem outVal_of_sem (z : ℕ → ℝ) (n M : ℕ) (j : ℕ → ℕ) (F : Circuit) (hF : F.HasShape (1 + n) n)
    (h : Sem z n M j F) (o : ℕ) (ho : o < n) : F.outVal z o = z (1 + o) := by
  have hv := (L56.clauses_iff_values F hF.1 z (fun i => z (yv n i))).1 (clauses_of_sem z n M j F h)
  unfold Circuit.outVal
  rw [← hv _ (outs_lt F n hF o ho)]
  exact h.2.1 o ho

/-! ### Bounds on a zero -/

def cabs : Gate → ℝ
  | .const q => |(q : ℝ)|
  | _ => 0

theorem cabs_nonneg (g : Gate) : 0 ≤ cabs g := by cases g <;> simp [cabs]

def Acon (F : Circuit) : ℝ := 1 + ∑ i ∈ Finset.range F.gates.length, cabs (gat F i)

theorem Acon_ge (F : Circuit) : 1 ≤ Acon F := by
  unfold Acon
  have : 0 ≤ ∑ i ∈ Finset.range F.gates.length, cabs (gat F i) :=
    Finset.sum_nonneg fun i _ => cabs_nonneg _
  linarith

theorem cabs_le (F : Circuit) (i : ℕ) (hi : i < F.gates.length) : cabs (gat F i) ≤ Acon F := by
  unfold Acon
  have := Finset.single_le_sum (f := fun i => cabs (gat F i))
    (fun i _ => cabs_nonneg _) (Finset.mem_range.2 hi)
  linarith

theorem gate_bound (z : ℕ → ℝ) (n : ℕ) (F : Circuit) (hF : F.HasShape (1 + n) n)
    (hc : F.Clauses z (fun i => z (yv n i))) (hin : ∀ k, k < 1 + n → |z k| ≤ 1) :
    ∀ i, i < F.gates.length → |z (yv n i)| ≤ (2 * Acon F) ^ (2 ^ i) := by
  have hA := Acon_ge F
  have h2A : (1 : ℝ) ≤ 2 * Acon F := by linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hcl := hc i hi
  have hwf := hF.1.1 i hi
  have hca := cabs_le F i hi
  rw [gat_eq F i hi] at hca
  generalize hg : F.gates[i] = g at hcl hwf hca
  have hp1 : (1 : ℝ) ≤ (2 * Acon F) ^ (2 ^ i) := one_le_pow₀ h2A
  -- bound through the previous gate exponent
  have key : ∀ a b, a < i → b < i →
      (|z (yv n a)| + |z (yv n b)| ≤ (2 * Acon F) ^ (2 ^ i) ∧
       |z (yv n a)| * |z (yv n b)| ≤ (2 * Acon F) ^ (2 ^ i)) := by
    intro a b ha hb
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    set X := (2 * Acon F) ^ (2 ^ p) with hX
    have hX2 : (2 : ℝ) ≤ X := by
      calc (2 : ℝ) ≤ 2 * Acon F := by linarith
        _ ≤ X := le_self_pow₀ h2A (pow_ne_zero _ two_ne_zero)
    have hpow : (2 * Acon F) ^ (2 ^ (p + 1)) = X ^ 2 := by
      rw [hX, ← pow_mul, pow_succ]
    have hba : |z (yv n a)| ≤ X :=
      (ih a ha (by omega)).trans (pow_le_pow_right₀ h2A (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hbb : |z (yv n b)| ≤ X :=
      (ih b hb (by omega)).trans (pow_le_pow_right₀ h2A (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hpow]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ X - 2) (by linarith : (0:ℝ) ≤ X)]
    · have hX0 : (0:ℝ) ≤ X := by linarith
      calc |z (yv n a)| * |z (yv n b)| ≤ X * X := mul_le_mul hba hbb (abs_nonneg _) hX0
        _ = X ^ 2 := (sq X).symm
  cases g with
  | input k =>
    have hk := hwf.1 k rfl
    rw [hF.2.1] at hk
    rw [show z (yv n i) = z k from hcl]; exact (hin k hk).trans hp1
  | const q =>
    rw [show z (yv n i) = (q : ℝ) from hcl]
    have : Acon F ≤ (2 * Acon F) ^ (2 ^ i) :=
      (by linarith : Acon F ≤ 2 * Acon F).trans (le_self_pow₀ h2A (pow_ne_zero _ two_ne_zero))
    exact (show |(q : ℝ)| ≤ Acon F from hca).trans this
  | add a b =>
    have := key a b (hwf.2 a (by simp [Gate.args])) (hwf.2 b (by simp [Gate.args]))
    rw [show z (yv n i) = z (yv n a) + z (yv n b) from hcl]
    exact (abs_add_le _ _).trans this.1
  | sub a b =>
    have := key a b (hwf.2 a (by simp [Gate.args])) (hwf.2 b (by simp [Gate.args]))
    rw [show z (yv n i) = z (yv n a) - z (yv n b) from hcl]
    exact (abs_sub _ _).trans this.1
  | mul a b =>
    have := key a b (hwf.2 a (by simp [Gate.args])) (hwf.2 b (by simp [Gate.args]))
    rw [show z (yv n i) = z (yv n a) * z (yv n b) from hcl, abs_mul]
    exact this.2
  | max a b =>
    have := key a b (hwf.2 a (by simp [Gate.args])) (hwf.2 b (by simp [Gate.args]))
    obtain ⟨c1, c2⟩ := hcl
    simp only at c1 c2
    rcases le_total (z (yv n b)) (z (yv n a)) with h | h
    · rw [c1 h]; linarith [abs_nonneg (z (yv n b))]
    · rw [c2 h]; linarith [abs_nonneg (z (yv n a))]
  | min a b =>
    have := key a b (hwf.2 a (by simp [Gate.args])) (hwf.2 b (by simp [Gate.args]))
    obtain ⟨c1, c2⟩ := hcl
    simp only at c1 c2
    rcases le_total (z (yv n b)) (z (yv n a)) with h | h
    · rw [c1 h]; linarith [abs_nonneg (z (yv n a))]
    · rw [c2 h]; linarith [abs_nonneg (z (yv n b))]

theorem abs_le_of_sq_le (s T : ℝ) (h : s ^ 2 ≤ T) : |s| ≤ T + 1 := by
  rcases le_total |s| 1 with h1 | h1
  · have : 0 ≤ T := le_trans (sq_nonneg s) h; linarith
  · have : |s| ≤ |s| ^ 2 := by nlinarith
    rw [sq_abs] at this; linarith

theorem box_of_sem (v : ℝ) (M j : ℕ) (hM : 1 ≤ M) (p q : ℝ) (hp : 1 - ((M : ℝ) * v - j) = p ^ 2)
    (hq : 1 + ((M : ℝ) * v - j) = q ^ 2) : |v - (j : ℝ) / M| ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (M : ℝ) * (v - j / M) = M * v - j := by field_simp
  have h1 : |(M : ℝ) * (v - j / M)| ≤ 1 := by
    rw [e, abs_le]; constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
  rw [abs_mul, abs_of_pos hM'] at h1
  rw [le_div_iff₀ hM']; linarith

end ProperEqExtensive.BXS


-- ===== Solutions/BXS/C.lean =====

noncomputable section
open MvPolynomial

namespace ProperEqExtensive.BXS
open ProperEqExtensive

def Yv (F : Circuit) (inp : ℕ → ℝ) (i : ℕ) : ℝ := (F.values inp).getD i 0

def RRv (F : Circuit) (inp : ℕ → ℝ) (i : ℕ) : ℝ :=
  match gat F i with
  | .max a b => |Yv F inp a - Yv F inp b|
  | .min a b => |Yv F inp a - Yv F inp b|
  | _ => 0

def xf (F : Circuit) (n M : ℕ) (j : ℕ → ℕ) (ε : ℝ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = 0 then ε
  else if t < 1 + n then v t
  else if t < 1 + n + F.gates.length then Yv F (Function.update v 0 ε) (t - (1 + n))
  else if t < 1 + n + 2 * F.gates.length then
    RRv F (Function.update v 0 ε) (t - (1 + n + F.gates.length))
  else if t < 1 + n + 3 * F.gates.length then
    √(RRv F (Function.update v 0 ε) (t - (1 + n + 2 * F.gates.length)))
  else if t < 1 + 2 * n + 3 * F.gates.length then
    √(v (1 + (t - (1 + n + 3 * F.gates.length))))
  else if t < 1 + 3 * n + 3 * F.gates.length then
    √(1 - v (1 + (t - (1 + 2 * n + 3 * F.gates.length))))
  else if t < 1 + 4 * n + 3 * F.gates.length then
    √(1 - ((M : ℝ) * v (1 + (t - (1 + 3 * n + 3 * F.gates.length))) -
      j (t - (1 + 3 * n + 3 * F.gates.length))))
  else if t < 1 + 5 * n + 3 * F.gates.length then
    √(1 + ((M : ℝ) * v (1 + (t - (1 + 4 * n + 3 * F.gates.length))) -
      j (t - (1 + 4 * n + 3 * F.gates.length))))
  else if t = 1 + 5 * n + 3 * F.gates.length then √(1 - ε)
  else if t = 2 + 5 * n + 3 * F.gates.length then 1 / ε
  else √ε

section
variable (F : Circuit) (n M : ℕ) (j : ℕ → ℕ) (ε : ℝ) (v : ℕ → ℝ)

theorem xf_0 : xf F n M j ε v 0 = ε := by simp [xf]

theorem xf_in (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 1 + n) : xf F n M j ε v t = v t := by
  unfold xf; rw [if_neg (by omega), if_pos h2]

theorem xf_y (i : ℕ) (hi : i < F.gates.length) :
    xf F n M j ε v (yv n i) = Yv F (Function.update v 0 ε) i := by
  unfold xf yv; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem xf_r (i : ℕ) (hi : i < F.gates.length) :
    xf F n M j ε v (rv n F.gates.length i) = RRv F (Function.update v 0 ε) i := by
  unfold xf rv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

theorem xf_s (i : ℕ) (hi : i < F.gates.length) :
    xf F n M j ε v (sv n F.gates.length i) = √(RRv F (Function.update v 0 ε) i) := by
  unfold xf sv
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 2; omega

theorem xf_a (i : ℕ) (hi : i < n) :
    xf F n M j ε v (av n F.gates.length i) = √(v (1 + i)) := by
  unfold xf av
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]
  congr 3; omega

theorem xf_b (i : ℕ) (hi : i < n) :
    xf F n M j ε v (bv n F.gates.length i) = √(1 - v (1 + i)) := by
  unfold xf bv
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  congr 4; omega

theorem xf_p (i : ℕ) (hi : i < n) :
    xf F n M j ε v (pv n F.gates.length i) = √(1 - ((M : ℝ) * v (1 + i) - j i)) := by
  unfold xf pv
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have : 1 + 3 * n + 3 * F.gates.length + i - (1 + 3 * n + 3 * F.gates.length) = i := by omega
  rw [this]

theorem xf_q (i : ℕ) (hi : i < n) :
    xf F n M j ε v (qv n F.gates.length i) = √(1 + ((M : ℝ) * v (1 + i) - j i)) := by
  unfold xf qv
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have : 1 + 4 * n + 3 * F.gates.length + i - (1 + 4 * n + 3 * F.gates.length) = i := by omega
  rw [this]

theorem xf_e : xf F n M j ε v (ev n F.gates.length) = √(1 - ε) := by
  unfold xf ev
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem xf_t : xf F n M j ε v (tv n F.gates.length) = 1 / ε := by
  unfold xf tv
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl]

theorem xf_w : xf F n M j ε v (wv n F.gates.length) = √ε := by
  unfold xf wv
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

end

theorem two_mul_max' (a b : ℝ) : 2 * max a b = a + b + |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

theorem two_mul_min' (a b : ℝ) : 2 * min a b = a + b - |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

def KK (F : Circuit) (n : ℕ) : ℕ := 3 + 5 * n + 3 * F.gates.length + 1

def xx (F : Circuit) (n M : ℕ) (j : ℕ → ℕ) (ε : ℝ) (v : ℕ → ℝ) : Fin (KK F n) → ℝ :=
  fun i => xf F n M j ε v i.val

theorem rd_xx (F : Circuit) (n M : ℕ) (j : ℕ → ℕ) (ε : ℝ) (v : ℕ → ℝ) (t : ℕ) (ht : t < KK F n) :
    rd (KK F n) (xx F n M j ε v) t = xf F n M j ε v t := by
  unfold rd xx; rw [dif_pos ht]

theorem sem_complete (F : Circuit) (n M : ℕ) (j : ℕ → ℕ) (hF : F.HasShape (1 + n) n)
    (hM : 1 ≤ M) (ε : ℝ) (v : ℕ → ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbox : ∀ i, i < n → v (1 + i) ∈ Set.Icc (0 : ℝ) 1 ∧ |v (1 + i) - (j i : ℝ) / M| ≤ 1 / M)
    (hfix : ∀ o, o < n → F.outVal (Function.update v 0 ε) o = v (1 + o)) :
    Sem (rd (KK F n) (xx F n M j ε v)) n M j F := by
  set inp := Function.update v 0 ε with hinp
  have hK : KK F n = 4 + 5 * n + 3 * F.gates.length := by unfold KK; omega
  have hc : F.Clauses inp (Yv F inp) :=
    (L56.clauses_iff_values F hF.1 inp (Yv F inp)).2 (fun i _ => rfl)
  have zy : ∀ i, i < F.gates.length → rd (KK F n) (xx F n M j ε v) (yv n i) = Yv F inp i := fun i hi => by
    rw [rd_xx _ _ _ _ _ _ _ (by unfold yv; omega), xf_y _ _ _ _ _ _ _ hi]
  have zr : ∀ i, i < F.gates.length → rd (KK F n) (xx F n M j ε v) (rv n F.gates.length i) = RRv F inp i := fun i hi => by
    rw [rd_xx _ _ _ _ _ _ _ (by unfold rv; omega), xf_r _ _ _ _ _ _ _ hi]
  have zs : ∀ i, i < F.gates.length → rd (KK F n) (xx F n M j ε v) (sv n F.gates.length i) = √(RRv F inp i) := fun i hi => by
    rw [rd_xx _ _ _ _ _ _ _ (by unfold sv; omega), xf_s _ _ _ _ _ _ _ hi]
  have zin : ∀ k, k < 1 + n → rd (KK F n) (xx F n M j ε v) k = inp k := fun k hk => by
    rw [rd_xx _ _ _ _ _ _ _ (by omega)]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; rw [xf_0, hinp, Function.update_self]
    · rw [xf_in _ _ _ _ _ _ _ h0 hk, hinp, Function.update_of_ne (by omega)]
  refine ⟨fun i hi => ?_, fun o ho => ?_, fun i hi => ?_, ?_⟩
  · have hcl := hc i hi
    have hwf := hF.1.1 i hi
    have hga := gat_eq F i hi
    have hRR : RRv F inp i = match gat F i with
      | .max a b => |Yv F inp a - Yv F inp b|
      | .min a b => |Yv F inp a - Yv F inp b|
      | _ => 0 := rfl
    rw [hga] at hRR ⊢
    generalize F.gates[i] = g at hcl hwf hRR ⊢
    have ha : ∀ a ∈ g.args, a < F.gates.length := fun a h => by have := hwf.2 a h; omega
    cases g with
    | input k =>
      simp only [gsem]; rw [zy i hi, zr i hi, zs i hi]
      have hk := hwf.1 k rfl
      rw [hF.2.1] at hk
      simp only at hRR
      refine ⟨?_, ?_, ?_⟩
      · rw [zin k hk]; exact hcl
      · exact hRR
      · rw [hRR, Real.sqrt_zero]
    | const q =>
      simp only [gsem]; rw [zy i hi, zr i hi, zs i hi]
      simp only at hRR
      refine ⟨?_, hRR, by rw [hRR, Real.sqrt_zero]⟩
      have hcl' : Yv F inp i = (q : ℝ) := hcl
      rw [hcl', Rat.cast_def]
      have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      field_simp
    | add a b =>
      simp only [gsem]; rw [zy i hi, zr i hi, zs i hi]
      simp only at hRR
      refine ⟨?_, hRR, by rw [hRR, Real.sqrt_zero]⟩
      rw [zy a (ha a (by simp [Gate.args])), zy b (ha b (by simp [Gate.args]))]; exact hcl
    | sub a b =>
      simp only [gsem]; rw [zy i hi, zr i hi, zs i hi]
      simp only at hRR
      refine ⟨?_, hRR, by rw [hRR, Real.sqrt_zero]⟩
      rw [zy a (ha a (by simp [Gate.args])), zy b (ha b (by simp [Gate.args]))]; exact hcl
    | mul a b =>
      simp only [gsem]; rw [zy i hi, zr i hi, zs i hi]
      simp only at hRR
      refine ⟨?_, hRR, by rw [hRR, Real.sqrt_zero]⟩
      rw [zy a (ha a (by simp [Gate.args])), zy b (ha b (by simp [Gate.args]))]; exact hcl
    | max a b =>
      simp only [gsem]; rw [zy i hi, zr i hi, zs i hi]
      simp only at hRR
      rw [zy a (ha a (by simp [Gate.args])), zy b (ha b (by simp [Gate.args])), hRR]
      obtain ⟨c1, c2⟩ := hcl
      have hy : Yv F inp i = max (Yv F inp a) (Yv F inp b) := by
        rcases le_total (Yv F inp b) (Yv F inp a) with h | h
        · rw [c1 h, max_eq_left h]
        · rw [c2 h, max_eq_right h]
      refine ⟨by rw [hy, two_mul_max'], (Real.sq_sqrt (abs_nonneg _)).symm, sq_abs _⟩
    | min a b =>
      simp only [gsem]; rw [zy i hi, zr i hi, zs i hi]
      simp only at hRR
      rw [zy a (ha a (by simp [Gate.args])), zy b (ha b (by simp [Gate.args])), hRR]
      obtain ⟨c1, c2⟩ := hcl
      have hy : Yv F inp i = min (Yv F inp a) (Yv F inp b) := by
        rcases le_total (Yv F inp b) (Yv F inp a) with h | h
        · rw [c1 h, min_eq_right h]
        · rw [c2 h, min_eq_left h]
      refine ⟨by rw [hy, two_mul_min'], (Real.sq_sqrt (abs_nonneg _)).symm, sq_abs _⟩
  · rw [zy _ (outs_lt F n hF o ho), rd_xx _ _ _ _ _ _ _ (by omega), xf_in _ _ _ _ _ _ _ (by omega) (by omega)]
    exact hfix o ho
  · obtain ⟨⟨hv0, hv1⟩, hb⟩ := hbox i hi
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hb' : |(M : ℝ) * v (1 + i) - j i| ≤ 1 := by
      have e : (M : ℝ) * v (1 + i) - j i = M * (v (1 + i) - j i / M) := by field_simp
      rw [e, abs_mul, abs_of_pos hM']
      calc (M : ℝ) * |v (1 + i) - j i / M| ≤ M * (1 / M) := mul_le_mul_of_nonneg_left hb hM'.le
        _ = 1 := by field_simp
    rw [abs_le] at hb'
    unfold ssem
    rw [rd_xx _ _ _ _ _ _ _ (by omega), xf_in _ _ _ _ _ _ _ (by omega) (by omega),
      rd_xx _ _ _ _ _ _ _ (by unfold av; omega), xf_a _ _ _ _ _ _ _ hi,
      rd_xx _ _ _ _ _ _ _ (by unfold bv; omega), xf_b _ _ _ _ _ _ _ hi,
      rd_xx _ _ _ _ _ _ _ (by unfold pv; omega), xf_p _ _ _ _ _ _ _ hi,
      rd_xx _ _ _ _ _ _ _ (by unfold qv; omega), xf_q _ _ _ _ _ _ _ hi]
    refine ⟨(Real.sq_sqrt hv0).symm, (Real.sq_sqrt (by linarith)).symm,
      (Real.sq_sqrt (by linarith)).symm, (Real.sq_sqrt (by linarith)).symm⟩
  · unfold esem
    rw [rd_xx _ _ _ _ _ _ _ (by omega), xf_0,
      rd_xx _ _ _ _ _ _ _ (by unfold ev; omega), xf_e,
      rd_xx _ _ _ _ _ _ _ (by unfold tv; omega), xf_t,
      rd_xx _ _ _ _ _ _ _ (by unfold wv; omega), xf_w]
    refine ⟨(Real.sq_sqrt (by linarith)).symm, by field_simp, (Real.sq_sqrt hε.le).symm⟩

end ProperEqExtensive.BXS


-- ===== Solutions/BXS/D.lean =====

noncomputable section
open MvPolynomial

namespace ProperEqExtensive.BXS
open ProperEqExtensive

/-! ### Degrees -/

section deg
variable {K : ℕ}

theorem d_sub {p q : MvPolynomial (Fin K) ℤ} {d : ℕ} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem d_add {p q : MvPolynomial (Fin K) ℤ} {d : ℕ} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem d_mul {p q : MvPolynomial (Fin K) ℤ} (hp : p.totalDegree ≤ 1)
    (hq : q.totalDegree ≤ 1) : (p * q).totalDegree ≤ 2 :=
  (totalDegree_mul p q).trans (by omega)

theorem d_sq {p : MvPolynomial (Fin K) ℤ} (hp : p.totalDegree ≤ 1) : (p ^ 2).totalDegree ≤ 2 := by
  rw [pow_two]; exact d_mul hp hp

theorem d_Cmul {p : MvPolynomial (Fin K) ℤ} (a : ℤ) (hp : p.totalDegree ≤ 1) :
    (C a * p).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)

theorem d_C {d : ℕ} (a : ℤ) : (C a : MvPolynomial (Fin K) ℤ).totalDegree ≤ d := by
  rw [totalDegree_C]; omega

theorem d_one {d : ℕ} : (1 : MvPolynomial (Fin K) ℤ).totalDegree ≤ d := by
  rw [totalDegree_one]; omega

theorem d_vr {d : ℕ} (t : ℕ) (hd : 1 ≤ d) : (vr K t).totalDegree ≤ d := (deg_vr K t).trans hd

theorem d_lift {p : MvPolynomial (Fin K) ℤ} (hp : p.totalDegree ≤ 1) : p.totalDegree ≤ 2 :=
  hp.trans (by norm_num)

end deg

theorem geqs_deg (K n m i : ℕ) (g : Gate) : ∀ e ∈ geqs K n m i g, e.totalDegree ≤ 2 := by
  have v2 : ∀ t, (vr K t).totalDegree ≤ 2 := fun t => d_vr t (by norm_num)
  have v1 : ∀ t, (vr K t).totalDegree ≤ 1 := fun t => deg_vr K t
  cases g with
  | input k =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨d_sub (v2 _) (v2 _), v2 _, v2 _⟩
  | const q =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨d_sub (d_lift (d_Cmul _ (v1 _))) (d_C _), v2 _, v2 _⟩
  | add a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨d_sub (v2 _) (d_add (v2 _) (v2 _)), v2 _, v2 _⟩
  | sub a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨d_sub (v2 _) (d_sub (v2 _) (v2 _)), v2 _, v2 _⟩
  | mul a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨d_sub (v2 _) (d_mul (v1 _) (v1 _)), v2 _, v2 _⟩
  | max a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨d_sub (d_sub (d_sub (d_lift (d_Cmul _ (v1 _))) (v2 _)) (v2 _)) (v2 _),
      d_sub (v2 _) (d_sq (v1 _)), d_sub (d_sq (v1 _)) (d_sq (d_sub (v1 _) (v1 _)))⟩
  | min a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨d_add (d_sub (d_sub (d_lift (d_Cmul _ (v1 _))) (v2 _)) (v2 _)) (v2 _),
      d_sub (v2 _) (d_sq (v1 _)), d_sub (d_sq (v1 _)) (d_sq (d_sub (v1 _) (v1 _)))⟩

theorem eqs_deg (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) :
    ∀ e ∈ eqs K n M j F, e.totalDegree ≤ 2 := by
  intro e he
  simp only [eqs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at he
  rcases he with ((⟨i, _, he⟩ | ⟨o, _, rfl⟩) | ⟨i, _, he⟩) | he
  · exact geqs_deg _ _ _ _ _ e he
  · exact d_sub (d_vr _ (by norm_num)) (d_vr _ (by norm_num))
  · simp only [seqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact d_sub (d_vr _ (by norm_num)) (d_sq (deg_vr _ _))
    · exact d_sub (d_sub d_one (d_vr _ (by norm_num))) (d_sq (deg_vr _ _))
    · exact d_sub (d_sub d_one (d_sub (d_lift (d_Cmul _ (deg_vr _ _))) (d_C _))) (d_sq (deg_vr _ _))
    · exact d_sub (d_add d_one (d_sub (d_lift (d_Cmul _ (deg_vr _ _))) (d_C _))) (d_sq (deg_vr _ _))
  · simp only [eeqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact d_sub (d_sub d_one (d_vr _ (by norm_num))) (d_sq (deg_vr _ _))
    · exact d_sub (d_mul (deg_vr _ _) (deg_vr _ _)) d_one
    · exact d_sub (d_vr _ (by norm_num)) (d_sq (deg_vr _ _))

theorem Qp_deg (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) : (Qp K n M j F).totalDegree ≤ 4 := by
  unfold Qp
  have h := eqs_deg K n M j F
  generalize eqs K n M j F = l at h
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine d_add ?_ (ih fun e he => h e (List.mem_cons_of_mem _ he))
    exact (totalDegree_pow _ _).trans (by have := h a List.mem_cons_self; omega)

/-! ### ℓ¹ norms -/

theorem Lvr (K t : ℕ) : L (vr K t) ≤ 1 := L_vr K t

theorem L_sub3 {σ : Type} (p q r : MvPolynomial σ ℤ) : L (p - q - r) ≤ L p + L q + L r := by
  have := L_sub (p - q) r; have := L_sub p q; linarith

theorem geqs_L (K n m i : ℕ) (g : Gate) (W : ℤ) (hW : 2 ≤ W)
    (hc : ∀ q : ℚ, g = .const q → (q.den : ℤ) ≤ W ∧ |q.num| ≤ W) :
    ∀ e ∈ geqs K n m i g, L e ≤ 4 * W := by
  have v1 := Lvr K
  have hsq : ∀ t, L (vr K t ^ 2) ≤ 1 := fun t => (L_sq _).trans (by nlinarith [v1 t, L_nonneg (vr K t)])
  have h2 : L (C 2 : MvPolynomial (Fin K) ℤ) = 2 := by rw [L_C]; rfl
  have hm : L (C 2 * vr K (yv n i)) ≤ 2 := (L_mul _ _).trans (by
    rw [h2]; linarith [v1 (yv n i)])
  have hr := v1 (rv n m i)
  have hs := v1 (sv n m i)
  have hy := v1 (yv n i)
  have hab : ∀ a b, L ((vr K (yv n a) - vr K (yv n b)) ^ 2) ≤ 4 := fun a b => (L_sq _).trans (by
    have h1 := L_sub (vr K (yv n a)) (vr K (yv n b))
    have h0 := L_nonneg (vr K (yv n a) - vr K (yv n b))
    have := v1 (yv n a); have := v1 (yv n b)
    nlinarith)
  cases g with
  | const q =>
    obtain ⟨hd, hn⟩ := hc q rfl
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, by linarith, by linarith⟩
    refine (L_sub _ _).trans ?_
    rw [L_C]
    have := (L_mul (C (q.den : ℤ)) (vr K (yv n i))).trans
      (mul_le_mul (le_of_eq (L_C _)) (v1 _) (L_nonneg _) (abs_nonneg _))
    rw [abs_of_nonneg (by positivity)] at this
    linarith
  | max a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := L_sub3 (C 2 * vr K (yv n i)) (vr K (yv n a)) (vr K (yv n b))
      have h3 := L_sub (C 2 * vr K (yv n i) - vr K (yv n a) - vr K (yv n b)) (vr K (rv n m i))
      have := v1 (yv n a); have := v1 (yv n b)
      linarith
    · have := L_sub (vr K (rv n m i)) (vr K (sv n m i) ^ 2)
      have := hsq (sv n m i)
      linarith
    · have := L_sub (vr K (rv n m i) ^ 2) ((vr K (yv n a) - vr K (yv n b)) ^ 2)
      have := hab a b; have := hsq (rv n m i)
      linarith
  | min a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := L_sub3 (C 2 * vr K (yv n i)) (vr K (yv n a)) (vr K (yv n b))
      have h3 := L_add (C 2 * vr K (yv n i) - vr K (yv n a) - vr K (yv n b)) (vr K (rv n m i))
      have := v1 (yv n a); have := v1 (yv n b)
      linarith
    · have := L_sub (vr K (rv n m i)) (vr K (sv n m i) ^ 2)
      have := hsq (sv n m i)
      linarith
    · have := L_sub (vr K (rv n m i) ^ 2) ((vr K (yv n a) - vr K (yv n b)) ^ 2)
      have := hab a b; have := hsq (rv n m i)
      linarith
  | input k =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have := L_sub (vr K (yv n i)) (vr K k); have := v1 k
    exact ⟨by linarith, by linarith, by linarith⟩
  | add a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have := L_sub (vr K (yv n i)) (vr K (yv n a) + vr K (yv n b))
    have := L_add (vr K (yv n a)) (vr K (yv n b))
    have := v1 (yv n a); have := v1 (yv n b)
    exact ⟨by linarith, by linarith, by linarith⟩
  | sub a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have := L_sub (vr K (yv n i)) (vr K (yv n a) - vr K (yv n b))
    have := L_sub (vr K (yv n a)) (vr K (yv n b))
    have := v1 (yv n a); have := v1 (yv n b)
    exact ⟨by linarith, by linarith, by linarith⟩
  | mul a b =>
    simp only [geqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hmm : L (vr K (yv n a) * vr K (yv n b)) ≤ 1 := (L_mul _ _).trans (by
      have := v1 (yv n a); have := v1 (yv n b)
      have := L_nonneg (vr K (yv n a)); have := L_nonneg (vr K (yv n b))
      nlinarith)
    have := L_sub (vr K (yv n i)) (vr K (yv n a) * vr K (yv n b))
    exact ⟨by linarith, by linarith, by linarith⟩

theorem eqs_L (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) (W : ℤ) (hW : 2 ≤ W) (hMW : (M : ℤ) ≤ W)
    (hj : ∀ i, i < n → j i ≤ M)
    (hc : ∀ i, i < F.gates.length → ∀ q : ℚ, gat F i = .const q →
      (q.den : ℤ) ≤ W ∧ |q.num| ≤ W) :
    ∀ e ∈ eqs K n M j F, L e ≤ 4 * W := by
  have v1 := Lvr K
  have hsq : ∀ t, L (vr K t ^ 2) ≤ 1 := fun t => (L_sq _).trans (by nlinarith [v1 t, L_nonneg (vr K t)])
  intro e he
  simp only [eqs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at he
  rcases he with ((⟨i, hi, he⟩ | ⟨o, _, rfl⟩) | ⟨i, hi, he⟩) | he
  · exact geqs_L _ _ _ _ _ W hW (fun q hq => hc i hi q hq) e he
  · exact (L_sub _ _).trans (by linarith [v1 (yv n (F.outs.getD o 0)), v1 (1 + o)])
  · have hji : ((j i : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hj i hi) hMW
    have hCM : L (C (M : ℤ) * vr K (1 + i) - C (j i : ℤ)) ≤ 2 * W := by
      refine (L_sub _ _).trans ?_
      rw [L_C (j i : ℤ), abs_of_nonneg (by positivity)]
      have := (L_mul (C (M : ℤ)) (vr K (1 + i))).trans
        (mul_le_mul (le_of_eq (L_C _)) (v1 _) (L_nonneg _) (abs_nonneg _))
      rw [abs_of_nonneg (by positivity)] at this
      linarith
    have h1 : L (1 : MvPolynomial (Fin K) ℤ) = 1 := L_one
    simp only [seqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · have := L_sub (vr K (1 + i)) (vr K (av n F.gates.length i) ^ 2)
      have := v1 (1 + i); have := hsq (av n F.gates.length i)
      linarith
    · have := L_sub (1 - vr K (1 + i)) (vr K (bv n F.gates.length i) ^ 2)
      have := L_sub (1 : MvPolynomial (Fin K) ℤ) (vr K (1 + i))
      have := v1 (1 + i); have := hsq (bv n F.gates.length i)
      linarith
    · have := L_sub (1 - (C (M : ℤ) * vr K (1 + i) - C (j i : ℤ))) (vr K (pv n F.gates.length i) ^ 2)
      have := L_sub (1 : MvPolynomial (Fin K) ℤ) (C (M : ℤ) * vr K (1 + i) - C (j i : ℤ))
      have := hsq (pv n F.gates.length i)
      linarith
    · have := L_sub (1 + (C (M : ℤ) * vr K (1 + i) - C (j i : ℤ))) (vr K (qv n F.gates.length i) ^ 2)
      have := L_add (1 : MvPolynomial (Fin K) ℤ) (C (M : ℤ) * vr K (1 + i) - C (j i : ℤ))
      have := hsq (qv n F.gates.length i)
      linarith
  · have h1 : L (1 : MvPolynomial (Fin K) ℤ) = 1 := L_one
    simp only [eeqs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · have := L_sub (1 - vr K 0) (vr K (ev n F.gates.length) ^ 2)
      have := L_sub (1 : MvPolynomial (Fin K) ℤ) (vr K 0)
      have := v1 0; have := hsq (ev n F.gates.length)
      linarith
    · have : L (vr K 0 * vr K (tv n F.gates.length)) ≤ 1 := (L_mul _ _).trans (by
        have := v1 0; have := v1 (tv n F.gates.length)
        have := L_nonneg (vr K 0); have := L_nonneg (vr K (tv n F.gates.length))
        nlinarith)
      have := L_sub (vr K 0 * vr K (tv n F.gates.length)) 1
      linarith
    · have := L_sub (vr K 0) (vr K (wv n F.gates.length) ^ 2)
      have := v1 0; have := hsq (wv n F.gates.length)
      linarith

theorem geqs_len (K n m i : ℕ) (g : Gate) : (geqs K n m i g).length = 3 := by
  cases g <;> rfl

theorem eqs_len (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) :
    (eqs K n M j F).length = 3 * F.gates.length + 5 * n + 3 := by
  simp only [eqs, List.length_append, List.length_flatMap, List.length_map, List.length_range,
    geqs_len, seqs, eeqs, List.length_cons, List.length_nil]
  simp
  ring

theorem Qp_L (K n M : ℕ) (j : ℕ → ℕ) (F : Circuit) (B : ℤ) (hB : ∀ e ∈ eqs K n M j F, L e ≤ B) :
    L (Qp K n M j F) ≤ ((eqs K n M j F).length : ℤ) * B ^ 2 := by
  unfold Qp
  generalize eqs K n M j F = l at hB
  induction l with
  | nil => simp [L_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ih fun e he => hB e (List.mem_cons_of_mem _ he)
    have h2 : L (a ^ 2) ≤ B ^ 2 := (L_sq a).trans
      (pow_le_pow_left₀ (L_nonneg a) (hB a List.mem_cons_self) 2)
    refine (L_add _ _).trans ?_
    push_cast; linarith

end ProperEqExtensive.BXS


-- ===== Solutions/BXS/E.lean =====

noncomputable section
open MvPolynomial

namespace ProperEqExtensive.BXS
open ProperEqExtensive

/-! ### Encoding sizes -/

theorem encList_len' {α : Type} (e : α → List Bool) (l : List α) :
    (encList e l).length = (l.map (fun a => 1 + (e a).length)).sum + 1 := by
  unfold encList
  rw [List.length_append, List.length_flatMap]
  simp [Nat.add_comm]

theorem encList_ge' {α : Type} (e : α → List Bool) (l : List α) :
    l.length + (l.map (fun a => (e a).length)).sum ≤ (encList e l).length := by
  rw [encList_len']
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem encNat_len' (n : ℕ) : (encNat n).length = 2 * n.size + 1 := by
  unfold encNat
  rw [List.length_append, List.length_flatMap, ← Nat.size_eq_bits_len]
  simp
  ring

theorem mem_enc_le {α : Type} (e : α → List Bool) (l : List α) (a : α) (ha : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  have h1 := encList_ge' e l
  have h2 : (e a).length ≤ (l.map (fun a => (e a).length)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩)
  omega

theorem lt_two_pow_len (k : ℕ) : k < 2 ^ (encNat k).length := by
  rw [encNat_len']
  exact (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem size_facts (F : Circuit) :
    F.outs.length ≤ (encCircuit F).length ∧ F.gates.length ≤ (encCircuit F).length ∧
    ∀ i, i < F.gates.length → ∀ q : ℚ, gat F i = .const q →
      q.den < 2 ^ (encCircuit F).length ∧ q.num.natAbs < 2 ^ (encCircuit F).length := by
  have hE : (encCircuit F).length = (encNat F.nIn).length + (encList encGate F.gates).length +
      (encList encNat F.outs).length := by
    unfold encCircuit; simp only [List.length_append]
  have h1 := encList_ge' encNat F.outs
  have h2 := encList_ge' encGate F.gates
  refine ⟨by omega, by omega, fun i hi q hq => ?_⟩
  rw [gat_eq F i hi] at hq
  have hmem : Gate.const q ∈ F.gates := hq ▸ List.getElem_mem hi
  have h3 := mem_enc_le encGate F.gates _ hmem
  have h4 : (encNat q.den).length ≤ (encGate (.const q)).length ∧
      (encNat q.num.natAbs).length ≤ (encGate (.const q)).length := by
    simp only [encGate, encRat, encInt, List.length_append, List.length_cons]; omega
  constructor
  · exact (lt_two_pow_len _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact (lt_two_pow_len _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### Boundedness of zeros -/

theorem rs_bound (z : ℕ → ℝ) (n m i : ℕ) (g : Gate) (B : ℝ) (hB : 1 ≤ B)
    (hg : gsem z n m i g) (hab : ∀ a ∈ g.args, |z (yv n a)| ≤ B) :
    |z (rv n m i)| ≤ 2 * B ∧ |z (sv n m i)| ≤ 2 * B + 1 := by
  have hzero : z (rv n m i) = 0 → z (sv n m i) = 0 →
      |z (rv n m i)| ≤ 2 * B ∧ |z (sv n m i)| ≤ 2 * B + 1 := fun h1 h2 => by
    rw [h1, h2]; simp; constructor <;> linarith
  have hmm : ∀ a b, a ∈ g.args → b ∈ g.args → z (rv n m i) = z (sv n m i) ^ 2 →
      z (rv n m i) ^ 2 = (z (yv n a) - z (yv n b)) ^ 2 →
      |z (rv n m i)| ≤ 2 * B ∧ |z (sv n m i)| ≤ 2 * B + 1 := fun a b ha hb h2 h3 => by
    have hr := r_eq_abs _ _ _ _ h2 h3
    have hra : |z (rv n m i)| ≤ 2 * B := by
      rw [hr, abs_abs]
      have := abs_sub (z (yv n a)) (z (yv n b))
      have := hab a ha; have := hab b hb
      linarith
    refine ⟨hra, abs_le_of_sq_le _ _ ?_⟩
    rw [← h2]; exact (le_abs_self _).trans hra
  cases g with
  | input k => exact hzero hg.2.1 hg.2.2
  | const q => exact hzero hg.2.1 hg.2.2
  | add a b => exact hzero hg.2.1 hg.2.2
  | sub a b => exact hzero hg.2.1 hg.2.2
  | mul a b => exact hzero hg.2.1 hg.2.2
  | max a b => exact hmm a b (by simp [Gate.args]) (by simp [Gate.args]) hg.2.1 hg.2.2
  | min a b => exact hmm a b (by simp [Gate.args]) (by simp [Gate.args]) hg.2.1 hg.2.2

theorem zero_bound (F : Circuit) (n M : ℕ) (j : ℕ → ℕ) (hF : F.HasShape (1 + n) n)
    (z : ℕ → ℝ) (h : Sem z n M j F) :
    ∀ t, t < 4 + 5 * n + 3 * F.gates.length → t ≠ tv n F.gates.length →
      |z t| ≤ 2 * (2 * Acon F) ^ (2 ^ F.gates.length) + 4 := by
  obtain ⟨hg, ho, hs, he1, he2, he3⟩ := h
  set m := F.gates.length with hm
  set B := (2 * Acon F) ^ (2 ^ m) with hBdef
  have h2A : (1 : ℝ) ≤ 2 * Acon F := by linarith [Acon_ge F]
  have hB : 1 ≤ B := one_le_pow₀ h2A
  have hw : 0 ≤ z 0 := by rw [he3]; positivity
  have hz1 : z 0 ≤ 1 := by nlinarith [sq_nonneg (z (ev n m))]
  have hin : ∀ k, k < 1 + n → |z k| ≤ 1 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [abs_of_nonneg hw]; exact hz1
    · obtain ⟨s1, s2, _, _⟩ := hs (k - 1) (by omega)
      rw [show 1 + (k - 1) = k by omega] at s1 s2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z (av n m (k - 1))),
        sq_nonneg (z (bv n m (k - 1)))]
  have hcl := clauses_of_sem z n M j F ⟨hg, ho, hs, he1, he2, he3⟩
  have hgb := gate_bound z n F hF hcl hin
  have hy : ∀ i, i < m → |z (yv n i)| ≤ B := fun i hi =>
    (hgb i hi).trans (pow_le_pow_right₀ h2A (Nat.pow_le_pow_right (by norm_num) hi.le))
  have hrs : ∀ i, i < m → |z (rv n m i)| ≤ 2 * B ∧ |z (sv n m i)| ≤ 2 * B + 1 := fun i hi =>
    rs_bound z n m i (gat F i) B hB (hg i hi) (fun a ha => hy a (by
      have := (hF.1.1 i hi).2 a (by rw [← gat_eq F i hi]; exact ha); omega))
  intro t ht htv
  by_cases h0 : t < 1 + n
  · exact (hin t h0).trans (by linarith)
  by_cases h1 : t < 1 + n + m
  · obtain ⟨i, rfl⟩ : ∃ i, t = yv n i := ⟨t - (1 + n), by unfold yv; omega⟩
    exact (hy i (by unfold yv at h1; omega)).trans (by linarith)
  by_cases h2 : t < 1 + n + 2 * m
  · obtain ⟨i, rfl⟩ : ∃ i, t = rv n m i := ⟨t - (1 + n + m), by unfold rv; omega⟩
    exact (hrs i (by unfold rv at h2; omega)).1.trans (by linarith)
  by_cases h3 : t < 1 + n + 3 * m
  · obtain ⟨i, rfl⟩ : ∃ i, t = sv n m i := ⟨t - (1 + n + 2 * m), by unfold sv; omega⟩
    exact (hrs i (by unfold sv at h3; omega)).2.trans (by linarith)
  have hBl : (2 : ℝ) + 1 ≤ 2 * B + 4 := by linarith
  by_cases h4 : t < 1 + 2 * n + 3 * m
  · obtain ⟨i, rfl⟩ : ∃ i, t = av n m i := ⟨t - (1 + n + 3 * m), by unfold av; omega⟩
    obtain ⟨s1, s2, _, _⟩ := hs i (by unfold av at h4; omega)
    refine (abs_le_of_sq_le _ 2 ?_).trans hBl
    nlinarith [sq_nonneg (z (bv n m i))]
  by_cases h5 : t < 1 + 3 * n + 3 * m
  · obtain ⟨i, rfl⟩ : ∃ i, t = bv n m i := ⟨t - (1 + 2 * n + 3 * m), by unfold bv; omega⟩
    obtain ⟨s1, s2, _, _⟩ := hs i (by unfold bv at h5; omega)
    refine (abs_le_of_sq_le _ 2 ?_).trans hBl
    nlinarith [sq_nonneg (z (av n m i))]
  by_cases h6 : t < 1 + 4 * n + 3 * m
  · obtain ⟨i, rfl⟩ : ∃ i, t = pv n m i := ⟨t - (1 + 3 * n + 3 * m), by unfold pv; omega⟩
    obtain ⟨_, _, s3, s4⟩ := hs i (by unfold pv at h6; omega)
    refine (abs_le_of_sq_le _ 2 ?_).trans hBl
    nlinarith [sq_nonneg (z (qv n m i))]
  by_cases h7 : t < 1 + 5 * n + 3 * m
  · obtain ⟨i, rfl⟩ : ∃ i, t = qv n m i := ⟨t - (1 + 4 * n + 3 * m), by unfold qv; omega⟩
    obtain ⟨_, _, s3, s4⟩ := hs i (by unfold qv at h7; omega)
    refine (abs_le_of_sq_le _ 2 ?_).trans hBl
    nlinarith [sq_nonneg (z (pv n m i))]
  by_cases h8 : t = 1 + 5 * n + 3 * m
  · subst h8
    refine (abs_le_of_sq_le _ 2 ?_).trans hBl
    have : z (ev n m) ^ 2 = 1 - z 0 := he1.symm
    unfold ev at this; rw [this]; linarith
  have h9 : t = wv n m := by unfold wv; unfold tv at htv; omega
  subst h9
  refine (abs_le_of_sq_le _ 2 ?_).trans hBl
  rw [← he3]; linarith

end ProperEqExtensive.BXS


-- ===== Solutions/BXS/F.lean =====

noncomputable section
open MvPolynomial

namespace ProperEqExtensive.BXS
open ProperEqExtensive

theorem main : ∃ c : ℕ, ∀ (F : Circuit) (n M : ℕ) (j : ℕ → ℕ),
    F.HasShape (1 + n) n → 1 ≤ M → (∀ i, i < n → j i ≤ M) →
    ∃ (k τ : ℕ) (Q : MvPolynomial (Fin (k + 1)) ℤ),
      n < k + 1 ∧ 1 ≤ τ ∧ k + τ ≤ c * ((encCircuit F).length + Nat.size M + 1) ^ c ∧
      Q.totalDegree ≤ 4 ∧ (∀ m, |Q.coeff m| < 2 ^ τ) ∧
      (∃ (it : Fin (k + 1)) (R : ℝ), ∀ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 →
        (0 < x 0 ∧ x 0 ≤ 1 ∧
          (∀ i, i < n →
            (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + i) ∈ Set.Icc (0 : ℝ) 1 ∧
            |(fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + i) - (j i : ℝ) / M| ≤ 1 / M) ∧
          ∀ o, o < n → F.outVal (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) o =
            (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + o)) ∧
        x it * x 0 = 1 ∧ ∀ i, i ≠ it → |x i| ≤ R) ∧
      ∀ (ε : ℝ) (v : ℕ → ℝ), 0 < ε → ε ≤ 1 →
        (∀ i, i < n → v (1 + i) ∈ Set.Icc (0 : ℝ) 1 ∧ |v (1 + i) - (j i : ℝ) / M| ≤ 1 / M) →
        (∀ o, o < n → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
        ∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 ∧ x 0 = ε ∧
          ∀ i (h : 1 + i < k + 1), i < n → x ⟨1 + i, h⟩ = v (1 + i) := by
  refine ⟨23, fun F n M j hF hM hj => ?_⟩
  obtain ⟨hnE, hmE, hcE⟩ := size_facts F
  rw [hF.2.2] at hnE
  have hK : KK F n = 3 + 5 * n + 3 * F.gates.length + 1 := rfl
  refine ⟨3 + 5 * n + 3 * F.gates.length, 3 * ((encCircuit F).length + Nat.size M + 1) + 9,
    Qp (KK F n) n M j F, by omega, by omega, ?_, Qp_deg _ _ _ _ _, ?_, ?_, ?_⟩
  · -- size
    set S := (encCircuit F).length + Nat.size M + 1 with hS
    have h1 : S ≤ S ^ 23 := Nat.le_self_pow (by norm_num) S
    have : 3 + 5 * n + 3 * F.gates.length + (3 * S + 9) ≤ 23 * S := by omega
    exact this.trans (Nat.mul_le_mul_left _ h1)
  · -- coefficients
    intro mm
    set S := (encCircuit F).length + Nat.size M + 1 with hS
    set W : ℤ := 2 ^ S with hW
    have hSW : (S : ℤ) < W := by rw [hW]; exact_mod_cast Nat.lt_two_pow_self
    have hW2 : 2 ≤ W := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa [hW] using this
    have hMW : (M : ℤ) ≤ W := by
      have : M < 2 ^ S := (Nat.lt_size_self M).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hW]; exact_mod_cast this.le
    have hEW : ∀ t : ℕ, t < 2 ^ (encCircuit F).length → (t : ℤ) ≤ W := fun t ht => by
      have : t < 2 ^ S := ht.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hW]; exact_mod_cast this.le
    have hc : ∀ i, i < F.gates.length → ∀ q : ℚ, gat F i = .const q →
        (q.den : ℤ) ≤ W ∧ |q.num| ≤ W := fun i hi q hq => by
      obtain ⟨h1, h2⟩ := hcE i hi q hq
      exact ⟨hEW _ h1, by rw [Int.abs_eq_natAbs]; exact hEW _ h2⟩
    have hL := Qp_L (KK F n) n M j F (4 * W) (eqs_L (KK F n) n M j F W hW2 hMW hj hc)
    rw [eqs_len] at hL
    have hco := coeff_le_L (Qp (KK F n) n M j F) mm
    have hpow : (2 : ℤ) ^ (3 * S + 9) = 512 * W ^ 3 := by
      rw [hW, show 3 * S + 9 = S * 3 + 9 by ring, pow_add, pow_mul]; norm_num; ring
    rw [hpow]
    have hlen : ((3 * F.gates.length + 5 * n + 3 : ℕ) : ℤ) ≤ 8 * S + 3 := by
      have : 3 * F.gates.length + 5 * n + 3 ≤ 8 * S + 3 := by omega
      exact_mod_cast this
    have hW0 : 0 < W := by linarith
    have hfin : ((3 * F.gates.length + 5 * n + 3 : ℕ) : ℤ) * (4 * W) ^ 2 < 512 * W ^ 3 := by
      have hlt : ((3 * F.gates.length + 5 * n + 3 : ℕ) : ℤ) < 32 * W := by linarith
      have hsq : 0 < (4 * W) ^ 2 := by positivity
      calc ((3 * F.gates.length + 5 * n + 3 : ℕ) : ℤ) * (4 * W) ^ 2 < 32 * W * (4 * W) ^ 2 :=
            mul_lt_mul_of_pos_right hlt hsq
        _ = 512 * W ^ 3 := by ring
    exact lt_of_le_of_lt (hco.trans hL) hfin
  · -- soundness
    refine ⟨⟨tv n F.gates.length, by unfold tv; omega⟩, 2 * (2 * Acon F) ^ (2 ^ F.gates.length) + 4,
      fun x hx => ?_⟩
    have hs : Sem (rd (KK F n) x) n M j F := (Qp_zero_iff (KK F n) _ _ _ _ x).1 hx
    have hrd : (fun t => if h : t < 3 + 5 * n + 3 * F.gates.length + 1 then x ⟨t, h⟩ else 0) =
        rd (KK F n) x := rfl
    have hx0 : x 0 = rd (KK F n) x 0 := by
      unfold rd; rw [dif_pos (by rw [hK]; omega)]; rfl
    have hxt : x ⟨tv n F.gates.length, by unfold tv; omega⟩ = rd (KK F n) x (tv n F.gates.length) := by
      unfold rd; rw [dif_pos (by rw [hK]; unfold tv; omega)]; rfl
    rw [hrd, hx0, hxt]
    obtain ⟨hg, ho, hss, he1, he2, he3⟩ := hs
    have hw : 0 ≤ rd (KK F n) x 0 := by rw [he3]; positivity
    have hpos : 0 < rd (KK F n) x 0 := by
      rcases hw.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at he2; norm_num at he2
    refine ⟨⟨hpos, by nlinarith [sq_nonneg (rd (KK F n) x (ev n F.gates.length))], fun i hi => ?_,
      fun o ho' => outVal_of_sem _ n M j F hF ⟨hg, ho, hss, he1, he2, he3⟩ o ho'⟩,
      by rw [mul_comm]; exact he2, fun i hi => ?_⟩
    · obtain ⟨s1, s2, s3, s4⟩ := hss i hi
      refine ⟨⟨by rw [s1]; positivity, by nlinarith [sq_nonneg (rd (KK F n) x (bv n F.gates.length i))]⟩,
        box_of_sem _ M (j i) hM _ _ s3 s4⟩
    · have hb := zero_bound F n M j hF (rd (KK F n) x) ⟨hg, ho, hss, he1, he2, he3⟩ i.val
        (by have := i.isLt; omega)
        (fun h => hi (Fin.ext (by simpa using h)))
      have : x i = rd (KK F n) x i.val := by unfold rd; rw [dif_pos (show (i : ℕ) < KK F n from i.isLt)]; rfl
      rw [this]; exact hb
  · -- completeness
    intro ε v hε hε1 hbox hfix
    refine ⟨xx F n M j ε v, (Qp_zero_iff _ _ _ _ _ _).2
      (sem_complete F n M j hF hM ε v hε hε1 hbox hfix), ?_, fun i h hi => ?_⟩
    · show xf F n M j ε v ((0 : Fin (3 + 5 * n + 3 * F.gates.length + 1)).val) = ε
      rw [Fin.val_zero, xf_0]
    · show xf F n M j ε v (1 + i) = v (1 + i)
      exact xf_in _ _ _ _ _ _ _ (by omega) (by omega)

end ProperEqExtensive.BXS


end

open ProperEqExtensive

theorem solution : ∃ c : ℕ, ∀ (F : Circuit) (n M : ℕ) (j : ℕ → ℕ),
    F.HasShape (1 + n) n → 1 ≤ M → (∀ i, i < n → j i ≤ M) →
    ∃ (k τ : ℕ) (Q : MvPolynomial (Fin (k + 1)) ℤ),
      n < k + 1 ∧ 1 ≤ τ ∧ k + τ ≤ c * ((encCircuit F).length + Nat.size M + 1) ^ c ∧
      Q.totalDegree ≤ 4 ∧ (∀ m, |Q.coeff m| < 2 ^ τ) ∧
      (∃ (it : Fin (k + 1)) (R : ℝ), ∀ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 →
        (0 < x 0 ∧ x 0 ≤ 1 ∧
          (∀ i, i < n →
            (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + i) ∈ Set.Icc (0 : ℝ) 1 ∧
            |(fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + i) - (j i : ℝ) / M| ≤ 1 / M) ∧
          ∀ o, o < n → F.outVal (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) o =
            (fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0) (1 + o)) ∧
        x it * x 0 = 1 ∧ ∀ i, i ≠ it → |x i| ≤ R) ∧
      ∀ (ε : ℝ) (v : ℕ → ℝ), 0 < ε → ε ≤ 1 →
        (∀ i, i < n → v (1 + i) ∈ Set.Icc (0 : ℝ) 1 ∧ |v (1 + i) - (j i : ℝ) / M| ≤ 1 / M) →
        (∀ o, o < n → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
        ∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 ∧ x 0 = ε ∧
          ∀ i (h : 1 + i < k + 1), i < n → x ⟨1 + i, h⟩ = v (1 + i) :=
  ProperEqExtensive.BXS.main
