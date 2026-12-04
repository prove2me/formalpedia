-- Prove2me | solution 1 for PrivBayesTest.Supplement.theorem_1_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:40:40.650194+00:00
-- url     : https://prove2.me/submissions/8242ca25-7a6c-4254-b5fd-4a9bc0da7ea7

import Mathlib
import Definitions.hex_b6.hex_0e.Def_PrivBayesTest_Supplement_sbmWeight
import Definitions.hex_c7.hex_79.Def_PrivBayesTest_Supplement_dEps
import Theorems.hex_43.hex_36.Thm_PrivBayesTest_lemma_C_1
import Definitions.hex_fc.hex_64.Def_PrivBayesTest_Supplement_exactRecoveryProb
import Theorems.hex_07.hex_5c.Thm_PrivBayesTest_lemma_B_1

section
set_option autoImplicit false

/-! Finite product weights: independence and Chebyshev. -/

set_option linter.unusedSectionVars false

namespace PrivBayesTest.Dev.T17

open Finset

section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

def pw (μ : ι → β → ℝ) (x : ι → β) : ℝ := ∏ i, μ i (x i)

def Ex (μ : ι → β → ℝ) (f : (ι → β) → ℝ) : ℝ := ∑ x, pw μ x * f x

variable {μ : ι → β → ℝ}

lemma pw_nonneg (h0 : ∀ i b, 0 ≤ μ i b) (x : ι → β) : 0 ≤ pw μ x :=
  prod_nonneg fun i _ => h0 i (x i)

lemma Ex_prod (g : ι → β → ℝ) :
    Ex μ (fun x => ∏ i, g i (x i)) = ∏ i, ∑ b, μ i b * g i b := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold pw
  rw [prod_mul_distrib]

lemma sum_pw (h1 : ∀ i, ∑ b, μ i b = 1) : ∑ x, pw μ x = 1 := by
  have := Ex_prod (μ := μ) (fun _ _ => 1)
  simpa [Ex, h1] using this

lemma Ex_const (h1 : ∀ i, ∑ b, μ i b = 1) (c : ℝ) : Ex μ (fun _ => c) = c := by
  unfold Ex
  rw [← sum_mul, sum_pw h1, one_mul]

lemma Ex_mono (h0 : ∀ i b, 0 ≤ μ i b) {f g : (ι → β) → ℝ} (h : ∀ x, f x ≤ g x) :
    Ex μ f ≤ Ex μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (pw_nonneg h0 x)

lemma Ex_add (f g : (ι → β) → ℝ) : Ex μ (fun x => f x + g x) = Ex μ f + Ex μ g := by
  unfold Ex
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => mul_add _ _ _

lemma Ex_sum {α : Type*} (J : Finset α) (f : α → (ι → β) → ℝ) :
    Ex μ (fun x => ∑ a ∈ J, f a x) = ∑ a ∈ J, Ex μ (f a) := by
  unfold Ex
  rw [sum_comm]
  exact sum_congr rfl fun x _ => mul_sum _ _ _

lemma Ex_const_mul (c : ℝ) (f : (ι → β) → ℝ) : Ex μ (fun x => c * f x) = c * Ex μ f := by
  unfold Ex
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma Ex_cyl (h1 : ∀ i, ∑ b, μ i b = 1) (D : Finset ι) (y : ι → β) :
    Ex μ (fun x => if ∀ i ∈ D, x i = y i then 1 else 0) = ∏ i ∈ D, μ i (y i) := by
  have e : ∀ x : ι → β, (if ∀ i ∈ D, x i = y i then (1:ℝ) else 0)
      = ∏ i, (if i ∈ D then (if x i = y i then (1:ℝ) else 0) else 1) := by
    intro x
    rw [prod_ite_mem, univ_inter, prod_boole]
    congr
  simp only [e]
  rw [Ex_prod (fun i b => if i ∈ D then (if b = y i then (1:ℝ) else 0) else 1)]
  have : ∀ i, (∑ b, μ i b * (if i ∈ D then (if b = y i then (1:ℝ) else 0) else 1))
      = if i ∈ D then μ i (y i) else 1 := by
    intro i
    split_ifs with hi
    · simp
    · simp [h1]
  simp only [this]
  rw [prod_ite_mem, univ_inter]

lemma Ex_indep (h1 : ∀ i, ∑ b, μ i b = 1) (A : Finset ι) (f g : (ι → β) → ℝ)
    (hf : ∀ x y : ι → β, (∀ i ∈ A, x i = y i) → f x = f y)
    (hg : ∀ x y : ι → β, (∀ i, i ∉ A → x i = y i) → g x = g y) :
    Ex μ (fun x => f x * g x) = Ex μ f * Ex μ g := by
  let m : (ι → β) → (ι → β) → (ι → β) := fun x y i => if i ∈ A then x i else y i
  have hm : ∀ x y, m (m x y) (m y x) = x := by
    intro x y; funext i; simp only [m]; split_ifs <;> rfl
  let σ : (ι → β) × (ι → β) → (ι → β) × (ι → β) := fun q => (m q.1 q.2, m q.2 q.1)
  have hσ : Function.Involutive σ := by
    intro q
    exact Prod.ext (hm _ _) (hm _ _)
  have hpw : ∀ x y, pw μ (m x y) * pw μ (m y x) = pw μ x * pw μ y := by
    intro x y
    unfold pw
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [m]
    split_ifs
    · rfl
    · exact mul_comm _ _
  have e1 : Ex μ (fun x => f x * g x)
      = ∑ q : (ι → β) × (ι → β), pw μ q.1 * pw μ q.2 * (f q.1 * g q.1) := by
    rw [Fintype.sum_prod_type]
    unfold Ex
    refine sum_congr rfl fun x _ => ?_
    have : ∀ y : ι → β, pw μ x * pw μ y * (f x * g x) = pw μ x * (f x * g x) * pw μ y :=
      fun y => by ring
    simp only [this]
    rw [← mul_sum, sum_pw h1, mul_one]
  have e2 : Ex μ f * Ex μ g
      = ∑ q : (ι → β) × (ι → β), pw μ q.1 * pw μ q.2 * (f q.1 * g q.2) := by
    rw [Fintype.sum_prod_type]
    unfold Ex
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e1, e2]
  refine Fintype.sum_bijective σ hσ.bijective _ _ fun q => ?_
  simp only [σ]
  have a : f (m q.1 q.2) = f q.1 := hf _ _ fun i hi => by simp [m, hi]
  have b : g (m q.2 q.1) = g q.1 := hg _ _ fun i hi => by simp [m, hi]
  rw [hpw, a, b]

/-- Chebyshev for a sum of indicators depending on disjoint sets of coordinates. -/
lemma cheb {α : Type*} [DecidableEq α] (h0 : ∀ i b, 0 ≤ μ i b) (h1 : ∀ i, ∑ b, μ i b = 1)
    (J : Finset α) (Z : α → (ι → β) → ℝ) (D : α → Finset ι)
    (hZ : ∀ a ∈ J, ∀ x, Z a x = 0 ∨ Z a x = 1)
    (hD : ∀ a ∈ J, ∀ x y : ι → β, (∀ i ∈ D a, x i = y i) → Z a x = Z a y)
    (hdis : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → Disjoint (D a) (D b))
    (t : ℝ) (ht : 0 < t) :
    Ex μ (fun x => if t ≤ |∑ a ∈ J, Z a x - ∑ a ∈ J, Ex μ (Z a)| then 1 else 0)
      ≤ (∑ a ∈ J, Ex μ (Z a)) / t ^ 2 := by
  set M := ∑ a ∈ J, Ex μ (Z a) with hM
  have step1 : Ex μ (fun x => if t ≤ |∑ a ∈ J, Z a x - M| then 1 else 0)
      ≤ Ex μ (fun x => (1 / t ^ 2) * (∑ a ∈ J, Z a x - M) ^ 2) := by
    refine Ex_mono h0 fun x => ?_
    split_ifs with h
    · rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul,
        ← sq_abs (∑ a ∈ J, Z a x - M)]
      exact pow_le_pow_left₀ ht.le h 2
    · positivity
  have var : Ex μ (fun x => (∑ a ∈ J, Z a x - M) ^ 2) ≤ M := by
    have e : ∀ x, (∑ a ∈ J, Z a x - M) ^ 2
        = ∑ a ∈ J, ∑ b ∈ J, (Z a x - Ex μ (Z a)) * (Z b x - Ex μ (Z b)) := by
      intro x
      rw [hM, ← sum_sub_distrib, sq, sum_mul_sum]
    simp only [e]
    rw [Ex_sum, hM]
    refine sum_le_sum fun a ha => ?_
    rw [Ex_sum]
    have cent : ∀ b ∈ J, Ex μ (fun x => Z b x - Ex μ (Z b)) = 0 := by
      intro b _
      have : (fun x => Z b x - Ex μ (Z b)) = fun x => Z b x + (- Ex μ (Z b)) := by
        funext x; ring
      rw [this, Ex_add, Ex_const h1]; ring
    rw [sum_eq_single_of_mem a ha]
    · have : (fun x => (Z a x - Ex μ (Z a)) * (Z a x - Ex μ (Z a)))
          = fun x => (1 - 2 * Ex μ (Z a)) * Z a x + (Ex μ (Z a)) ^ 2 := by
        funext x
        rcases hZ a ha x with h | h <;> rw [h] <;> ring
      rw [this, Ex_add, Ex_const_mul, Ex_const h1]
      nlinarith [sq_nonneg (Ex μ (Z a))]
    · intro b hb hne
      rw [Ex_indep h1 (D a) (fun x => Z a x - Ex μ (Z a)) (fun x => Z b x - Ex μ (Z b)),
        cent b hb, mul_zero]
      · intro x y h
        simp only [hD a ha x y h]
      · intro x y h
        have : Z b x = Z b y := hD b hb x y fun i hi =>
          h i (Finset.disjoint_right.1 (hdis a ha b hb (Ne.symm hne)) hi)
        simp only [this]
  refine step1.trans ?_
  rw [Ex_const_mul]
  calc (1 / t ^ 2) * Ex μ (fun x => (∑ a ∈ J, Z a x - M) ^ 2)
      ≤ (1 / t ^ 2) * M := mul_le_mul_of_nonneg_left var (by positivity)
    _ = M / t ^ 2 := by ring

end

end PrivBayesTest.Dev.T17
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! The SBM as a product weight over labels and edge slots; neighbourhood switching. -/

namespace PrivBayesTest.Dev.T17

open Finset

variable {n k : ℕ}

abbrev Ed (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

def ed (a b : Fin n) (h : a ≠ b) : Ed n := ⟨s(a, b), by simpa using h⟩

def adj (x : Ed n → Bool) (a b : Fin n) : Bool :=
  if h : a ≠ b then x (ed a b h) else false

lemma adj_of_ne (x : Ed n → Bool) {a b : Fin n} (h : a ≠ b) : adj x a b = x (ed a b h) :=
  dif_pos h

lemma adj_comm (x : Ed n → Bool) (a b : Fin n) : adj x a b = adj x b a := by
  by_cases h : a = b
  · subst h; rfl
  · rw [adj_of_ne x h, adj_of_ne x (Ne.symm h)]
    congr 1
    exact Subtype.ext Sym2.eq_swap

def graph (x : Ed n → Bool) : SimpleGraph (Fin n) where
  Adj a b := adj x a b = true
  symm := ⟨fun a b h => by rwa [adj_comm]⟩
  loopless := ⟨fun a h => by simp [adj] at h⟩

lemma graph_edge (x : Ed n → Bool) (e : Ed n) : e.1 ∈ (graph x).edgeSet ↔ x e = true := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have h : a ≠ b := by simpa using he
    change adj x a b = true ↔ _
    rw [adj_of_ne x h]
    rfl

noncomputable def edgeEquiv : (Ed n → Bool) ≃ SimpleGraph (Fin n) := by
  classical
  refine Equiv.ofBijective graph ⟨?_, ?_⟩
  · intro x y h
    funext e
    have : x e = true ↔ y e = true := by rw [← graph_edge, ← graph_edge, h]
    exact Bool.eq_iff_iff.2 this
  · intro G
    refine ⟨fun e => decide (e.1 ∈ G.edgeSet), ?_⟩
    ext a b
    change adj _ a b = true ↔ _
    by_cases h : a = b
    · subst h; simp [adj]
    · rw [adj_of_ne _ h]; simp [ed]

lemma sum_graph (F : SimpleGraph (Fin n) → ℝ) [Fintype (SimpleGraph (Fin n))] :
    ∑ G, F G = ∑ x : Ed n → Bool, F (graph x) := by
  refine (Fintype.sum_equiv edgeEquiv (fun x => F (graph x)) F fun x => ?_).symm
  rfl

def bw (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

lemma bw_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : 0 ≤ bw q b := by
  cases b <;> simp [bw, h0, h1]

lemma bw_sum (q : ℝ) : ∑ b, bw q b = 1 := by
  simp [bw]

noncomputable def ep (W : Matrix (Fin k) (Fin k) ℝ) (σ : Fin n → Fin k) (e : Ed n) : ℝ :=
  Sym2.lift ⟨fun a b => (W (σ a) (σ b) + W (σ b) (σ a)) / 2, fun a b => by ring⟩ e.1

lemma ep_ed (W : Matrix (Fin k) (Fin k) ℝ) (hW : ∀ a b, W a b = W b a) (σ : Fin n → Fin k)
    (a b : Fin n) (h : a ≠ b) : ep W σ (ed a b h) = W (σ a) (σ b) := by
  change (W (σ a) (σ b) + W (σ b) (σ a)) / 2 = _
  rw [hW (σ b)]; ring

noncomputable def emu (W : Matrix (Fin k) (Fin k) ℝ) (σ : Fin n → Fin k) : Ed n → Bool → ℝ :=
  fun e b => bw (ep W σ e) b

noncomputable def ew (W : Matrix (Fin k) (Fin k) ℝ) (σ : Fin n → Fin k) (x : Ed n → Bool) : ℝ :=
  ∏ e, bw (ep W σ e) (x e)

def lw (p : Fin k → ℝ) (σ : Fin n → Fin k) : ℝ := ∏ v, p (σ v)

lemma ep_mem (W : Matrix (Fin k) (Fin k) ℝ) (h0 : ∀ a b, 0 ≤ W a b) (h1 : ∀ a b, W a b ≤ 1)
    (σ : Fin n → Fin k) (e : Ed n) : 0 ≤ ep W σ e ∧ ep W σ e ≤ 1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    change 0 ≤ (W (σ a) (σ b) + W (σ b) (σ a)) / 2 ∧ (W (σ a) (σ b) + W (σ b) (σ a)) / 2 ≤ 1
    have := h0 (σ a) (σ b)
    have := h0 (σ b) (σ a)
    have := h1 (σ a) (σ b)
    have := h1 (σ b) (σ a)
    constructor <;> linarith

lemma emu_nonneg (W : Matrix (Fin k) (Fin k) ℝ) (h0 : ∀ a b, 0 ≤ W a b) (h1 : ∀ a b, W a b ≤ 1)
    (σ : Fin n → Fin k) (e : Ed n) (b : Bool) : 0 ≤ emu W σ e b :=
  bw_nonneg (ep_mem W h0 h1 σ e).1 (ep_mem W h0 h1 σ e).2 b

lemma emu_sum (W : Matrix (Fin k) (Fin k) ℝ) (σ : Fin n → Fin k) (e : Ed n) :
    ∑ b, emu W σ e b = 1 := bw_sum _

lemma sbm_eq (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ) (hW : ∀ a b, W a b = W b a)
    (σ : Fin n → Fin k) (x : Ed n → Bool) :
    PrivBayesTest.Supplement.sbmWeight p W σ (graph x) = lw p σ * ew W σ x := by
  classical
  unfold PrivBayesTest.Supplement.sbmWeight lw ew
  congr 1
  rw [prod_sigma']
  refine prod_bij (fun q hq => ed q.1 q.2 (ne_of_lt (by simpa using hq))) (fun _ _ => mem_univ _)
    ?_ ?_ ?_
  · rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 h
    have hab : a < b := by simpa using h1
    have hcd : c < d := by simpa using h2
    have h' : s(a, b) = s(c, d) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (hab.trans hcd) (lt_irrefl _)
  · rintro ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ a b =>
      have h : a ≠ b := by simpa using he
      rcases lt_or_gt_of_ne h with h' | h'
      · exact ⟨⟨a, b⟩, by simpa using h', rfl⟩
      · exact ⟨⟨b, a⟩, by simpa using h', Subtype.ext Sym2.eq_swap⟩
  · rintro ⟨a, b⟩ hq
    have hab : a < b := by simpa using hq
    have h : a ≠ b := ne_of_lt hab
    have e1 : ep W σ (ed a b h) = W (σ a) (σ b) := ep_ed W hW σ a b h
    have e2 : (graph x).Adj a b ↔ x (ed a b h) = true := by
      change adj x a b = true ↔ _
      rw [adj_of_ne x h]
    simp only [bw, e1, e2]

lemma prod_split_vertex (u : Fin n) (f : Ed n → ℝ) (g : Fin n → ℝ)
    (hg : ∀ w (h : u ≠ w), g w = f (ed u w h)) :
    ∏ e, f e = (∏ w ∈ univ.erase u, g w) * ∏ e ∈ univ.filter (fun e : Ed n => u ∉ e.1), f e := by
  rw [← prod_filter_mul_prod_filter_not univ (fun e : Ed n => u ∈ e.1)]
  congr 1
  symm
  refine prod_bij (fun w hw => ed u w (Ne.symm (ne_of_mem_erase hw))) ?_ ?_ ?_ ?_
  · intro w hw
    simp [ed]
  · intro a ha b hb h
    have h' : s(u, a) = s(u, b) := congrArg Subtype.val h
    exact Sym2.congr_right.1 h'
  · rintro ⟨e, he⟩ hm
    have hu : u ∈ e := by simpa using hm
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hu
    have h : u ≠ w := by simpa using he
    exact ⟨w, by simp [Ne.symm h], rfl⟩
  · intro w hw
    exact hg w _

/-! ### Counts -/

def Nc (T : Finset (Fin n)) (σ : Fin n → Fin k) (ℓ : Fin k) : ℕ := (T.filter (σ · = ℓ)).card

def nb (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) : Finset (Fin n) := T.filter (adj x u ·)

lemma nb_sub (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) : nb T x u ⊆ T := filter_subset _ _

noncomputable def Bf (W : Matrix (Fin k) (Fin k) ℝ) (a : Fin k) (N c : Fin k → ℕ) : ℝ :=
  ∏ ℓ, W a ℓ ^ c ℓ * (1 - W a ℓ) ^ (N ℓ - c ℓ)

noncomputable def pif (W : Matrix (Fin k) (Fin k) ℝ) (a : Fin k) (N c : Fin k → ℕ) : ℝ :=
  ∏ ℓ, ((N ℓ).choose (c ℓ) : ℝ) * (W a ℓ ^ c ℓ * (1 - W a ℓ) ^ (N ℓ - c ℓ))

lemma pif_eq (W : Matrix (Fin k) (Fin k) ℝ) (a : Fin k) (N c : Fin k → ℕ) :
    pif W a N c = (∏ ℓ, ((N ℓ).choose (c ℓ) : ℝ)) * Bf W a N c := by
  unfold pif Bf
  rw [prod_mul_distrib]

lemma prod_T (W : Matrix (Fin k) (Fin k) ℝ) (a : Fin k) (σ : Fin n → Fin k)
    (T U : Finset (Fin n)) (hU : U ⊆ T) :
    ∏ t ∈ T, bw (W a (σ t)) (decide (t ∈ U)) = Bf W a (Nc T σ) (Nc U σ) := by
  unfold Bf Nc
  rw [← prod_fiberwise T σ]
  refine prod_congr rfl fun ℓ _ => ?_
  have e : ∀ t ∈ T.filter (fun t => σ t = ℓ),
      bw (W a (σ t)) (decide (t ∈ U)) = if t ∈ U then W a ℓ else 1 - W a ℓ := by
    intro t ht
    rw [(mem_filter.1 ht).2]
    simp [bw]
  rw [prod_congr rfl e, prod_ite, prod_const, prod_const]
  have e1 : (T.filter (fun t => σ t = ℓ)).filter (· ∈ U) = U.filter (fun t => σ t = ℓ) := by
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨_, h⟩, hu⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩; exact ⟨⟨hU hu, h⟩, hu⟩
  have e2 := card_filter_add_card_filter_not (s := T.filter (fun t => σ t = ℓ)) (· ∈ U)
  rw [e1] at e2 ⊢
  congr 2
  omega

/-! ### Fibred families of subsets -/

lemma card_fibred {α : Type*} [DecidableEq α] {m : ℕ}
    (T : Finset α) (f : α → Fin m) (F : Fin m → Finset (Finset α))
    (hF : ∀ ℓ, ∀ V ∈ F ℓ, V ⊆ T.filter (f · = ℓ)) :
    (T.powerset.filter (fun U => ∀ ℓ, U.filter (f · = ℓ) ∈ F ℓ)).card = ∏ ℓ, (F ℓ).card := by
  rw [← Fintype.card_piFinset]
  have key : ∀ V ∈ Fintype.piFinset F, ∀ ℓ, (univ.biUnion V).filter (f · = ℓ) = V ℓ := by
    intro V hV ℓ
    rw [Fintype.mem_piFinset] at hV
    ext a
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨m, hm⟩, hfa⟩
      have := (mem_filter.1 (hF m _ (hV m) hm)).2
      rw [hfa] at this
      rwa [this]
    · intro ha
      exact ⟨⟨ℓ, ha⟩, (mem_filter.1 (hF ℓ _ (hV ℓ) ha)).2⟩
  refine card_nbij' (fun U ℓ => U.filter (f · = ℓ)) (fun V => univ.biUnion V) ?_ ?_ ?_ ?_
  · intro U hU
    rw [mem_coe, mem_filter] at hU
    rw [mem_coe, Fintype.mem_piFinset]
    exact hU.2
  · intro V hV
    rw [mem_coe] at hV
    rw [mem_coe, mem_filter, mem_powerset]
    refine ⟨?_, fun ℓ => ?_⟩
    · intro a ha
      obtain ⟨ℓ, _, h⟩ := mem_biUnion.1 ha
      exact (mem_filter.1 (hF ℓ _ (Fintype.mem_piFinset.1 hV ℓ) h)).1
    · rw [key V hV ℓ]
      exact Fintype.mem_piFinset.1 hV ℓ
  · intro U _
    ext a
    simp
  · intro V hV
    funext ℓ
    exact key V hV ℓ

lemma card_counts (T : Finset (Fin n)) (σ : Fin n → Fin k) (c : Fin k → ℕ) :
    (T.powerset.filter (fun U => ∀ ℓ, Nc U σ ℓ = c ℓ)).card = ∏ ℓ, (Nc T σ ℓ).choose (c ℓ) := by
  have h := card_fibred T σ (fun ℓ => (T.filter (σ · = ℓ)).powersetCard (c ℓ))
    (fun ℓ V hV => (mem_powersetCard.1 hV).1)
  simp only [card_powersetCard] at h
  unfold Nc
  rw [← h]
  congr 1
  refine filter_congr fun U hU => forall_congr' fun ℓ => ?_
  rw [mem_powersetCard]
  exact ⟨fun hc => ⟨filter_subset_filter _ (mem_powerset.1 hU), hc⟩, fun h => h.2⟩

/-- Number of `b`-subsets of an `N`-set nested with a fixed `a`-subset. -/
def cntF (N a b : ℕ) : ℕ := if a ≤ b then (N - a).choose (b - a) else a.choose b

lemma choose_cntF (N a b : ℕ) : N.choose a * cntF N a b = N.choose b * cntF N b a := by
  have key : ∀ a b : ℕ, a < b → N.choose a * cntF N a b = N.choose b * cntF N b a := by
    intro a b h
    unfold cntF
    rw [if_pos h.le, if_neg (not_le.2 h), Nat.choose_mul h.le]
  rcases lt_trichotomy a b with h | h | h
  · exact key a b h
  · rw [h]
  · exact (key b a h).symm

lemma cntF_pos (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) : 0 < cntF N a b := by
  unfold cntF
  split_ifs with h
  · exact Nat.choose_pos (by omega)
  · exact Nat.choose_pos (by omega)

lemma card_nested {α : Type*} [DecidableEq α] (A U : Finset α) (hU : U ⊆ A) (b : ℕ) :
    ((A.powersetCard b).filter (fun V => V ⊆ U ∨ U ⊆ V)).card = cntF A.card U.card b := by
  unfold cntF
  split_ifs with h
  · have e : (A.powersetCard b).filter (fun V => V ⊆ U ∨ U ⊆ V)
        = (A.powersetCard b).filter (fun V => U ⊆ V) := by
      refine filter_congr fun V hV => ?_
      refine ⟨fun h' => ?_, Or.inr⟩
      rcases h' with h' | h'
      · have : V = U := eq_of_subset_of_card_le h' (by rw [(mem_powersetCard.1 hV).2]; exact h)
        exact this ▸ Subset.refl _
      · exact h'
    rw [e, ← card_sdiff_of_subset hU, ← card_powersetCard]
    refine card_nbij' (fun V => V \ U) (fun V => V ∪ U) ?_ ?_ ?_ ?_
    · intro V hV
      rw [mem_coe, mem_filter, mem_powersetCard] at hV
      rw [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hV.1.1 (Subset.refl _), ?_⟩
      rw [card_sdiff_of_subset hV.2, hV.1.2]
    · intro V hV
      rw [mem_coe, mem_powersetCard] at hV
      rw [mem_coe, mem_filter, mem_powersetCard]
      have hd : Disjoint V U := disjoint_of_subset_left hV.1 sdiff_disjoint
      refine ⟨⟨union_subset (hV.1.trans sdiff_subset) hU, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint hd, hV.2]
      omega
    · intro V hV
      rw [mem_coe, mem_filter] at hV
      exact sdiff_union_of_subset hV.2
    · intro V hV
      rw [mem_coe, mem_powersetCard] at hV
      have hd : Disjoint V U := disjoint_of_subset_left hV.1 sdiff_disjoint
      exact union_sdiff_cancel_right hd
  · have e : (A.powersetCard b).filter (fun V => V ⊆ U ∨ U ⊆ V) = U.powersetCard b := by
      ext V
      rw [mem_filter, mem_powersetCard, mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hc⟩, h' | h'⟩
        · exact ⟨h', hc⟩
        · have := card_le_card h'
          omega
      · rintro ⟨h', hc⟩
        exact ⟨⟨h'.trans hU, hc⟩, Or.inl h'⟩
    rw [e, card_powersetCard]

/-- The admissible new neighbourhoods: label counts `c`, nested with `V₀` label by label. -/
def nest (T : Finset (Fin n)) (σ : Fin n → Fin k) (V₀ : Finset (Fin n)) (c : Fin k → ℕ) :
    Finset (Finset (Fin n)) :=
  T.powerset.filter (fun U => ∀ ℓ, U.filter (σ · = ℓ) ∈
    ((T.filter (σ · = ℓ)).powersetCard (c ℓ)).filter
      (fun V => V ⊆ V₀.filter (σ · = ℓ) ∨ V₀.filter (σ · = ℓ) ⊆ V))

lemma card_nest (T : Finset (Fin n)) (σ : Fin n → Fin k) (V₀ : Finset (Fin n)) (hV : V₀ ⊆ T)
    (c : Fin k → ℕ) :
    (nest T σ V₀ c).card = ∏ ℓ, cntF (Nc T σ ℓ) (Nc V₀ σ ℓ) (c ℓ) := by
  unfold nest
  rw [card_fibred T σ _ (fun ℓ V h => (mem_powersetCard.1 (mem_filter.1 h).1).1)]
  exact prod_congr rfl fun ℓ _ => card_nested _ _ (filter_subset_filter _ hV) _

lemma mem_nest {T : Finset (Fin n)} {σ : Fin n → Fin k} {V₀ U : Finset (Fin n)}
    {c : Fin k → ℕ} : U ∈ nest T σ V₀ c ↔ U ⊆ T ∧ ∀ ℓ, Nc U σ ℓ = c ℓ ∧
      (U.filter (σ · = ℓ) ⊆ V₀.filter (σ · = ℓ) ∨
        V₀.filter (σ · = ℓ) ⊆ U.filter (σ · = ℓ)) := by
  unfold nest Nc
  rw [mem_filter, mem_powerset]
  refine and_congr_right fun hU => forall_congr' fun ℓ => ?_
  rw [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨filter_subset_filter _ hU, h.1⟩, h.2⟩⟩

lemma card_symmDiff_nest {T : Finset (Fin n)} {σ : Fin n → Fin k} {V₀ U : Finset (Fin n)}
    {c : Fin k → ℕ} (h : U ∈ nest T σ V₀ c) :
    (symmDiff V₀ U).card = ∑ ℓ, Nat.dist (Nc V₀ σ ℓ) (c ℓ) := by
  rw [mem_nest] at h
  rw [card_eq_sum_card_fiberwise (f := σ) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun ℓ _ => ?_
  obtain ⟨hc, hn⟩ := h.2 ℓ
  have e : (symmDiff V₀ U).filter (σ · = ℓ)
      = symmDiff (V₀.filter (σ · = ℓ)) (U.filter (σ · = ℓ)) := by
    ext a
    simp only [mem_filter, mem_symmDiff]
    tauto
  rw [e, symmDiff_def]
  have hc' : (U.filter (σ · = ℓ)).card = c ℓ := hc
  unfold Nc
  rcases hn with hn | hn
  · have := card_le_card hn
    rw [sdiff_eq_empty_iff_subset.2 hn, sup_eq_union, union_empty, card_sdiff_of_subset hn,
      Nat.dist_eq_sub_of_le_right (by omega), hc']
  · have := card_le_card hn
    rw [sdiff_eq_empty_iff_subset.2 hn, sup_eq_union, empty_union, card_sdiff_of_subset hn,
      Nat.dist_eq_sub_of_le (by omega), hc']

/-! ### Switching a neighbourhood -/

def setNb (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) (U : Finset (Fin n)) :
    Ed n → Bool :=
  fun e => if e.1 ∈ T.image (fun t => s(u, t)) then decide (e.1 ∈ U.image (fun t => s(u, t)))
    else x e

lemma mem_image_edge (A : Finset (Fin n)) (u w : Fin n) :
    s(u, w) ∈ A.image (fun t => s(u, t)) ↔ w ∈ A := by
  rw [mem_image]
  constructor
  · rintro ⟨t, ht, h⟩
    rwa [← Sym2.congr_right.1 h]
  · exact fun h => ⟨w, h, rfl⟩

lemma adj_setNb_in (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) (U : Finset (Fin n))
    {t : Fin n} (ht : t ∈ T) (hut : u ≠ t) :
    adj (setNb T x u U) u t = decide (t ∈ U) := by
  rw [adj_of_ne _ hut]
  unfold setNb ed
  simp only [mem_image_edge, if_pos ht]

lemma adj_setNb_out (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) (U : Finset (Fin n))
    {w : Fin n} (hw : w ∉ T) : adj (setNb T x u U) u w = adj x u w := by
  by_cases h : u = w
  · subst h; simp [adj]
  rw [adj_of_ne _ h, adj_of_ne _ h]
  unfold setNb
  rw [if_neg]
  unfold ed
  simpa only [mem_image_edge] using hw

lemma setNb_far (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) (U : Finset (Fin n))
    (e : Ed n) (he : u ∉ e.1) : setNb T x u U e = x e := by
  unfold setNb
  rw [if_neg]
  intro h
  obtain ⟨t, _, h⟩ := mem_image.1 h
  exact he (h ▸ Sym2.mem_mk_left _ _)

lemma nb_setNb (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) (U : Finset (Fin n))
    (hu : u ∉ T) (hU : U ⊆ T) : nb T (setNb T x u U) u = U := by
  unfold nb
  ext t
  rw [mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    rw [adj_setNb_in T x u U ht (fun h' => hu (h' ▸ ht))] at h
    simpa using h
  · intro h
    refine ⟨hU h, ?_⟩
    rw [adj_setNb_in T x u U (hU h) (fun h' => hu (h' ▸ hU h))]
    simpa using h

lemma setNb_back (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) (U : Finset (Fin n))
    (hu : u ∉ T) : setNb T (setNb T x u U) u (nb T x u) = x := by
  funext e
  by_cases h : e.1 ∈ T.image (fun t => s(u, t))
  · obtain ⟨t, ht, het⟩ := mem_image.1 h
    have hut : u ≠ t := fun h' => hu (h' ▸ ht)
    have : e = ed u t hut := Subtype.ext het.symm
    subst this
    rw [← adj_of_ne (setNb T (setNb T x u U) u (nb T x u)) hut, ← adj_of_ne x hut,
      adj_setNb_in _ _ _ _ ht hut]
    simp [nb, ht]
  · conv_lhs => unfold setNb
    rw [if_neg h, if_neg h]

lemma card_changed (T : Finset (Fin n)) (x : Ed n → Bool) (u : Fin n) (U : Finset (Fin n))
    (hu : u ∉ T) (hU : U ⊆ T) :
    (univ.filter (fun e => x e ≠ setNb T x u U e)).card ≤ (symmDiff (nb T x u) U).card := by
  have hsub : (univ.filter (fun e => x e ≠ setNb T x u U e)).image Subtype.val
      ⊆ (symmDiff (nb T x u) U).image (fun t => s(u, t)) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    have hne := (mem_filter.1 he).2
    by_cases h : e.1 ∈ T.image (fun t => s(u, t))
    · obtain ⟨t, ht, het⟩ := mem_image.1 h
      have hut : u ≠ t := fun h' => hu (h' ▸ ht)
      have : e = ed u t hut := Subtype.ext het.symm
      subst this
      rw [← adj_of_ne x hut, ← adj_of_ne (setNb T x u U) hut,
        adj_setNb_in _ _ _ _ ht hut] at hne
      refine mem_image.2 ⟨t, ?_, rfl⟩
      rw [mem_symmDiff]
      unfold nb
      rw [mem_filter]
      by_cases h1 : t ∈ U
      · right
        refine ⟨h1, fun h2 => hne ?_⟩
        simpa [h1] using h2.2
      · left
        refine ⟨⟨ht, ?_⟩, h1⟩
        simpa [h1] using hne
    · exact absurd (by unfold setNb; rw [if_neg h]) hne
  have := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective] at this
  exact this.trans card_image_le

lemma Nc_update (T : Finset (Fin n)) (σ : Fin n → Fin k) (u : Fin n) (a : Fin k) (hu : u ∉ T)
    (U : Finset (Fin n)) (hU : U ⊆ T) : Nc U (Function.update σ u a) = Nc U σ := by
  funext ℓ
  unfold Nc
  congr 1
  refine filter_congr fun t ht => ?_
  rw [Function.update_of_ne (fun h : t = u => hu (h ▸ hU ht))]

lemma nest_update (T : Finset (Fin n)) (σ : Fin n → Fin k) (u : Fin n) (a : Fin k) (hu : u ∉ T)
    (V₀ : Finset (Fin n)) (hV : V₀ ⊆ T) (c : Fin k → ℕ) :
    nest T (Function.update σ u a) V₀ c = nest T σ V₀ c := by
  have e : ∀ A : Finset (Fin n), A ⊆ T → ∀ ℓ,
      A.filter (Function.update σ u a · = ℓ) = A.filter (σ · = ℓ) := by
    intro A hA ℓ
    refine filter_congr fun t ht => ?_
    rw [Function.update_of_ne (fun h : t = u => hu (h ▸ hA ht))]
  unfold nest
  refine filter_congr fun U hU => forall_congr' fun ℓ => ?_
  rw [e U (mem_powerset.1 hU), e T (Subset.refl _), e V₀ hV]

end PrivBayesTest.Dev.T17
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! The double counting step. -/

namespace PrivBayesTest.Dev.T17

open Finset

variable {n k : ℕ}

/-- Vertices outside `T`, with no neighbour outside `T`, of label `a` and profile `c`. -/
def cand (T : Finset (Fin n)) (a : Fin k) (c : Fin k → ℕ) (σ : Fin n → Fin k)
    (x : Ed n → Bool) : Finset (Fin n) :=
  Tᶜ.filter (fun u => (∀ w ∈ Tᶜ, adj x u w = false) ∧ σ u = a ∧ ∀ ℓ, Nc (nb T x u) σ ℓ = c ℓ)

lemma mem_cand {T : Finset (Fin n)} {a : Fin k} {c : Fin k → ℕ} {σ : Fin n → Fin k}
    {x : Ed n → Bool} {u : Fin n} : u ∈ cand T a c σ x ↔
      u ∉ T ∧ (∀ w ∈ Tᶜ, adj x u w = false) ∧ σ u = a ∧ ∀ ℓ, Nc (nb T x u) σ ℓ = c ℓ := by
  unfold cand
  rw [mem_filter, mem_compl]

abbrev Cfg (n k : ℕ) := ((Fin n → Fin k) × (Ed n → Bool)) × (Fin n × Finset (Fin n))

def QQ (T : Finset (Fin n)) (N : Fin k → ℕ) (a : Fin k) (c d : Fin k → ℕ) : Finset (Cfg n k) :=
  univ.filter (fun q => Nc T q.1.1 = N ∧ q.2.1 ∈ cand T a c q.1.1 q.1.2 ∧
    q.2.2 ∈ nest T q.1.1 (nb T q.1.2 q.2.1) d)

def Phi (T : Finset (Fin n)) (b : Fin k) (q : Cfg n k) : Cfg n k :=
  ((Function.update q.1.1 q.2.1 b, setNb T q.1.2 q.2.1 q.2.2), (q.2.1, nb T q.1.2 q.2.1))

lemma Phi_spec (T : Finset (Fin n)) (N : Fin k → ℕ) (a b : Fin k) (c d : Fin k → ℕ)
    (q : Cfg n k) (hq : q ∈ QQ T N a c d) :
    Phi T b q ∈ QQ T N b d c ∧ Phi T a (Phi T b q) = q := by
  obtain ⟨⟨σ, x⟩, ⟨u, U⟩⟩ := q
  simp only [QQ, mem_filter, mem_univ, true_and] at hq
  obtain ⟨hN, hc, hU⟩ := hq
  rw [mem_cand] at hc
  obtain ⟨hu, hiso, ha, hcnt⟩ := hc
  have hUT : U ⊆ T := (mem_nest.1 hU).1
  have hnb := nb_setNb T x u U hu hUT
  constructor
  · simp only [QQ, Phi, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nc_update T σ u b hu T (Subset.refl _), hN]
    · rw [mem_cand]
      refine ⟨hu, fun w hw => ?_, Function.update_self _ _ _, fun ℓ => ?_⟩
      · rw [adj_setNb_out T x u U (mem_compl.1 hw)]
        exact hiso w hw
      · rw [hnb, Nc_update T σ u b hu U hUT]
        exact ((mem_nest.1 hU).2 ℓ).1
    · rw [hnb, nest_update T σ u b hu U hUT, mem_nest]
      refine ⟨nb_sub _ _ _, fun ℓ => ⟨hcnt ℓ, ?_⟩⟩
      exact (((mem_nest.1 hU).2 ℓ).2).symm
  · simp only [Phi]
    rw [Function.update_idem, setNb_back T x u U hu, hnb, ← ha, Function.update_eq_self]

lemma sum_QQ (T : Finset (Fin n)) (N : Fin k → ℕ) (a : Fin k) (c d : Fin k → ℕ)
    (F : Cfg n k → ℝ) :
    ∑ q ∈ QQ T N a c d, F q
      = ∑ σ : Fin n → Fin k, if Nc T σ = N then
          ∑ x : Ed n → Bool, ∑ u ∈ cand T a c σ x, ∑ U ∈ nest T σ (nb T x u) d,
            F ((σ, x), (u, U)) else 0 := by
  unfold QQ
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [h, true_and]
    simp only [ite_and]
    rw [← Fintype.sum_ite_mem (cand T a c σ x)]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [Fintype.sum_ite_mem]
    · simp
  · simp [h]

lemma ew_vertex (W : Matrix (Fin k) (Fin k) ℝ) (hW : ∀ a b, W a b = W b a) (T : Finset (Fin n))
    (σ : Fin n → Fin k) (x : Ed n → Bool) (u : Fin n) (hu : u ∉ T)
    (hiso : ∀ w ∈ Tᶜ, adj x u w = false) :
    ew W σ x = Bf W (σ u) (Nc T σ) (Nc (nb T x u) σ) *
      (∏ w ∈ Tᶜ.erase u, (1 - W (σ u) (σ w))) *
      ∏ e ∈ univ.filter (fun e : Ed n => u ∉ e.1), bw (ep W σ e) (x e) := by
  have h := prod_split_vertex u (fun e => bw (ep W σ e) (x e))
    (fun w => bw (W (σ u) (σ w)) (adj x u w))
    (fun w hw => by rw [adj_of_ne x hw, ep_ed W hW σ u w hw])
  unfold ew
  rw [h]
  congr 1
  have e : univ.erase u = T ∪ Tᶜ.erase u := by
    ext w
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
    constructor
    · intro hw
      by_cases h : w ∈ T
      · exact Or.inl h
      · exact Or.inr ⟨hw, h⟩
    · rintro (h | h)
      · exact fun h' => hu (h' ▸ h)
      · exact h.1
  have hd : Disjoint T (Tᶜ.erase u) :=
    disjoint_of_subset_right (erase_subset _ _) disjoint_compl_right
  rw [e, prod_union hd]
  congr 1
  · rw [← prod_T W (σ u) σ T (nb T x u) (nb_sub _ _ _)]
    refine prod_congr rfl fun t ht => ?_
    congr 1
    have : t ∈ nb T x u ↔ adj x u t = true := by simp [nb, ht]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
  · refine prod_congr rfl fun w hw => ?_
    rw [hiso w (mem_of_mem_erase hw)]
    simp [bw]

lemma one_sub_sum_le_prod {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℝ)
    (f0 : ∀ a, 0 ≤ f a) (f1 : ∀ a, f a ≤ 1) : 1 - ∑ a ∈ A, f a ≤ ∏ a ∈ A, (1 - f a) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h0 : 0 ≤ ∑ b ∈ A, f b := sum_nonneg fun b _ => f0 b
    have := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (f1 a))
    nlinarith [f0 a, mul_nonneg (f0 a) h0]

lemma switch_weight (W : Matrix (Fin k) (Fin k) ℝ) (hW : ∀ a b, W a b = W b a)
    (W0 : ∀ a b, 0 ≤ W a b) (W1 : ∀ a b, W a b ≤ 1) (p : Fin k → ℝ) (hp : ∀ ℓ, 0 ≤ p ℓ)
    (Wm : ℝ) (hWm : ∀ a b, W a b ≤ Wm) (T : Finset (Fin n))
    (hsmall : (Tᶜ.card : ℝ) * Wm ≤ 1 / 2)
    (i j : Fin k) (N r s : Fin k → ℕ) (hpi : 0 < p i) (hB : 0 < Bf W i N r)
    (σ : Fin n → Fin k) (x : Ed n → Bool) (u : Fin n) (U : Finset (Fin n))
    (hq : ((σ, x), (u, U)) ∈ QQ T N j s r) :
    lw p σ * ew W σ x ≤ (2 * p j * Bf W j N s / (p i * Bf W i N r)) *
      (lw p (Function.update σ u i) * ew W (Function.update σ u i) (setNb T x u U)) := by
  have hq' := (Phi_spec T N j i s r _ hq).1
  simp only [QQ, mem_filter, mem_univ, true_and] at hq
  simp only [QQ, Phi, mem_filter, mem_univ, true_and] at hq'
  obtain ⟨hN, hc, hU⟩ := hq
  obtain ⟨hN', hc', _⟩ := hq'
  rw [mem_cand] at hc hc'
  obtain ⟨hu, hiso, ha, hcnt⟩ := hc
  obtain ⟨_, hiso', ha', hcnt'⟩ := hc'
  set σ' := Function.update σ u i with hσ'
  set x' := setNb T x u U with hx'
  have hout : ∀ w, w ≠ u → σ' w = σ w := fun w hw => by rw [hσ', Function.update_of_ne hw]
  rw [ew_vertex W hW T σ x u hu hiso, ew_vertex W hW T σ' x' u hu hiso']
  have e1 : Nc (nb T x u) σ = s := funext hcnt
  have e2 : Nc (nb T x' u) σ' = r := funext hcnt'
  rw [e1, e2, hN, hN', ha, ha']
  have eK : ∀ a, ∏ w ∈ Tᶜ.erase u, (1 - W a (σ' w)) = ∏ w ∈ Tᶜ.erase u, (1 - W a (σ w)) :=
    fun a => prod_congr rfl fun w hw => by rw [hout w (ne_of_mem_erase hw)]
  have eR : ∏ e ∈ univ.filter (fun e : Ed n => u ∉ e.1), bw (ep W σ' e) (x' e)
      = ∏ e ∈ univ.filter (fun e : Ed n => u ∉ e.1), bw (ep W σ e) (x e) := by
    refine prod_congr rfl fun e he => ?_
    have hue := (mem_filter.1 he).2
    have h1 : x' e = x e := setNb_far T x u U e hue
    have h2 : ep W σ' e = ep W σ e := by
      obtain ⟨d, hd⟩ := e
      induction d using Sym2.ind with
      | _ a b =>
        have ha1 : a ≠ u := fun h => hue (h ▸ Sym2.mem_mk_left _ _)
        have hb1 : b ≠ u := fun h => hue (h ▸ Sym2.mem_mk_right _ _)
        change (W (σ' a) (σ' b) + W (σ' b) (σ' a)) / 2 = (W (σ a) (σ b) + W (σ b) (σ a)) / 2
        rw [hout a ha1, hout b hb1]
    rw [h1, h2]
  rw [eK, eR]
  set Rest := ∏ e ∈ univ.filter (fun e : Ed n => u ∉ e.1), bw (ep W σ e) (x e) with hRest
  have hRest0 : 0 ≤ Rest := prod_nonneg fun e _ =>
    bw_nonneg (ep_mem W W0 W1 σ e).1 (ep_mem W W0 W1 σ e).2 _
  have lw1 : lw p σ = p j * ∏ v ∈ univ.erase u, p (σ v) := by
    unfold lw
    rw [← mul_prod_erase univ _ (mem_univ u), ha]
  have lw2 : lw p σ' = p i * ∏ v ∈ univ.erase u, p (σ v) := by
    unfold lw
    rw [← mul_prod_erase univ _ (mem_univ u), ha']
    congr 1
    exact prod_congr rfl fun v hv => by rw [hout v (ne_of_mem_erase hv)]
  rw [lw1, lw2]
  set Q := ∏ v ∈ univ.erase u, p (σ v)
  have hQ : 0 ≤ Q := prod_nonneg fun v _ => hp _
  set Kj := ∏ w ∈ Tᶜ.erase u, (1 - W j (σ w))
  set Ki := ∏ w ∈ Tᶜ.erase u, (1 - W i (σ w))
  have hKj : Kj ≤ 1 := by
    refine prod_le_one (fun w _ => ?_) (fun w _ => ?_)
    · linarith [W1 j (σ w)]
    · linarith [W0 j (σ w)]
  have hKj0 : 0 ≤ Kj := prod_nonneg fun w _ => by linarith [W1 j (σ w)]
  have hKi : 1 / 2 ≤ Ki := by
    have hWm0 : 0 ≤ Wm := (W0 i i).trans (hWm i i)
    have h1 := one_sub_sum_le_prod (Tᶜ.erase u) (fun w => W i (σ w))
      (fun w => W0 _ _) (fun w => W1 _ _)
    have h2 : ∑ w ∈ Tᶜ.erase u, W i (σ w) ≤ (Tᶜ.card : ℝ) * Wm := by
      refine (sum_le_card_nsmul _ _ Wm fun w _ => hWm _ _).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) hWm0
    change 1 / 2 ≤ ∏ w ∈ Tᶜ.erase u, (1 - W i (σ w))
    linarith
  have hBj : 0 ≤ Bf W j N s := prod_nonneg fun ℓ _ =>
    mul_nonneg (pow_nonneg (W0 _ _) _) (pow_nonneg (by linarith [W1 j ℓ]) _)
  have key : 2 * p j * Bf W j N s / (p i * Bf W i N r) *
      (p i * Q * (Bf W i N r * Ki * Rest))
      = p j * Bf W j N s * Q * Rest * (2 * Ki) := by
    have := hpi.ne'
    have := hB.ne'
    field_simp
  rw [key]
  have lhs : p j * Q * (Bf W j N s * Kj * Rest) = p j * Bf W j N s * Q * Rest * Kj := by ring
  rw [lhs]
  refine mul_le_mul_of_nonneg_left (by linarith) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hp j) hBj) hQ) hRest0

/-- The double counting bound for one value `N` of the label counts of `T`. -/
lemma double_count (W : Matrix (Fin k) (Fin k) ℝ) (hW : ∀ a b, W a b = W b a)
    (W0 : ∀ a b, 0 ≤ W a b) (W1 : ∀ a b, W a b ≤ 1) (p : Fin k → ℝ) (hp : ∀ ℓ, 0 ≤ p ℓ)
    (Wm : ℝ) (hWm : ∀ a b, W a b ≤ Wm) (T : Finset (Fin n))
    (hsmall : (Tᶜ.card : ℝ) * Wm ≤ 1 / 2)
    (i j : Fin k) (hij : i ≠ j) (N r s : Fin k → ℕ) (hpi : 0 < p i) (hB : 0 < Bf W i N r)
    (hr : ∀ ℓ, r ℓ ≤ N ℓ) (hs : ∀ ℓ, s ℓ ≤ N ℓ)
    (P : (Ed n → Bool) → (Fin n → Fin k) → ℝ) (P0 : ∀ x τ, 0 ≤ P x τ)
    (P1 : ∀ x (F : Finset (Fin n → Fin k)), ∑ τ ∈ F, P x τ ≤ 1)
    (C : ℝ) (C0 : 0 ≤ C)
    (hP : ∀ x x' : Ed n → Bool, (univ.filter (fun e => x e ≠ x' e)).card
      ≤ ∑ ℓ, Nat.dist (s ℓ) (r ℓ) → ∀ τ, P x τ ≤ C * P x' τ)
    (t0 : ℝ) (ht : 0 < t0) :
    ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool,
        (if Nc T σ = N ∧ t0 ≤ ((cand T j s σ x).card : ℝ) then lw p σ * ew W σ x * P x σ else 0)
      ≤ (1 / t0) * (2 * p j * pif W j N s / (p i * pif W i N r)) * C *
        ∑ σ : Fin n → Fin k, (if Nc T σ = N then lw p σ else 0) := by
  set Df := ∏ ℓ, cntF (N ℓ) (s ℓ) (r ℓ) with hDf
  set Db := ∏ ℓ, cntF (N ℓ) (r ℓ) (s ℓ) with hDb
  have Df0 : (0:ℝ) < Df := by
    exact_mod_cast prod_pos fun ℓ _ => cntF_pos _ _ _ (hs ℓ) (hr ℓ)
  set R := 2 * p j * Bf W j N s / (p i * Bf W i N r) with hR
  have hBj : 0 ≤ Bf W j N s := prod_nonneg fun ℓ _ =>
    mul_nonneg (pow_nonneg (W0 _ _) _) (pow_nonneg (by linarith [W1 j ℓ]) _)
  have R0 : 0 ≤ R := div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hp j)) hBj)
    (mul_nonneg hpi.le hB.le)
  have lw0 : ∀ σ : Fin n → Fin k, 0 ≤ lw p σ := fun σ => prod_nonneg fun v _ => hp _
  have ew0 : ∀ (σ : Fin n → Fin k) (x : Ed n → Bool), 0 ≤ ew W σ x := fun σ x =>
    prod_nonneg fun e _ => bw_nonneg (ep_mem W W0 W1 σ e).1 (ep_mem W W0 W1 σ e).2 _
  have ew1 : ∀ σ : Fin n → Fin k, ∑ x : Ed n → Bool, ew W σ x = 1 := fun σ =>
    sum_pw (μ := emu W σ) (emu_sum W σ)
  set f : Cfg n k → ℝ := fun q => lw p q.1.1 * ew W q.1.1 q.1.2 * P q.1.2 q.1.1 with hf
  set g : Cfg n k → ℝ := fun q => lw p q.1.1 * ew W q.1.1 q.1.2 *
    P q.1.2 (Function.update q.1.1 q.2.1 j) with hg
  have step1 : ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool,
        (if Nc T σ = N ∧ t0 ≤ ((cand T j s σ x).card : ℝ) then lw p σ * ew W σ x * P x σ else 0)
      ≤ (1 / (t0 * Df)) * ∑ q ∈ QQ T N j s r, f q := by
    rw [sum_QQ, mul_sum]
    refine sum_le_sum fun σ _ => ?_
    split_ifs with hN
    swap
    · simp [hN]
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have hf0 : 0 ≤ lw p σ * ew W σ x * P x σ :=
      mul_nonneg (mul_nonneg (lw0 _) (ew0 _ _)) (P0 _ _)
    have inner : ∑ u ∈ cand T j s σ x, ∑ U ∈ nest T σ (nb T x u) r, f ((σ, x), (u, U))
        = (cand T j s σ x).card * (Df * (lw p σ * ew W σ x * P x σ)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun u hu => ?_
      have hc : (nest T σ (nb T x u) r).card = Df := by
        rw [card_nest T σ _ (nb_sub _ _ _)]
        refine prod_congr rfl fun ℓ _ => ?_
        rw [hN, (mem_cand.1 hu).2.2.2 ℓ]
      simp only [hf]
      rw [sum_const, hc, nsmul_eq_mul]
    rw [inner]
    have e : (1 / (t0 * Df)) * ((cand T j s σ x).card * (Df * (lw p σ * ew W σ x * P x σ)))
        = ((cand T j s σ x).card / t0) * (lw p σ * ew W σ x * P x σ) := by
      have := Df0.ne'
      have := ht.ne'
      field_simp
    rw [e]
    split_ifs with h
    · refine le_mul_of_one_le_left hf0 ?_
      rw [le_div_iff₀ ht, one_mul]
      exact h.2
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) ht.le) hf0
  have step2 : ∑ q ∈ QQ T N j s r, f q ≤ ∑ q ∈ QQ T N j s r, R * C * g (Phi T i q) := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨⟨σ, x⟩, ⟨u, U⟩⟩ := q
    have hw := switch_weight W hW W0 W1 p hp Wm hWm T hsmall i j N r s hpi hB σ x u U hq
    have hq' := hq
    simp only [QQ, mem_filter, mem_univ, true_and] at hq'
    obtain ⟨_, hc, hU⟩ := hq'
    rw [mem_cand] at hc
    obtain ⟨hu, _, ha, hcnt⟩ := hc
    have hcard : (univ.filter (fun e => x e ≠ setNb T x u U e)).card
        ≤ ∑ ℓ, Nat.dist (s ℓ) (r ℓ) := by
      refine (card_changed T x u U hu (mem_nest.1 hU).1).trans (le_of_eq ?_)
      rw [card_symmDiff_nest hU]
      exact sum_congr rfl fun ℓ _ => by rw [hcnt ℓ]
    have hPP := hP x (setNb T x u U) hcard σ
    have back : Function.update (Function.update σ u i) u j = σ := by
      rw [Function.update_idem, ← ha, Function.update_eq_self]
    simp only [hf, hg, Phi]
    rw [back]
    calc lw p σ * ew W σ x * P x σ
        ≤ (R * (lw p (Function.update σ u i) * ew W (Function.update σ u i) (setNb T x u U))) *
            (C * P (setNb T x u U) σ) :=
          mul_le_mul hw hPP (P0 _ _) (mul_nonneg R0 (mul_nonneg (lw0 _) (ew0 _ _)))
      _ = _ := by ring
  have step3 : ∑ q ∈ QQ T N j s r, g (Phi T i q) = ∑ q ∈ QQ T N i r s, g q := by
    refine sum_nbij' (Phi T i) (Phi T j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun q hq => (Phi_spec T N j i s r q hq).1
    · exact fun q hq => (Phi_spec T N i j r s q hq).1
    · exact fun q hq => (Phi_spec T N j i s r q hq).2
    · exact fun q hq => (Phi_spec T N i j r s q hq).2
  have step4 : ∑ q ∈ QQ T N i r s, g q
      ≤ Db * ∑ σ : Fin n → Fin k, (if Nc T σ = N then lw p σ else 0) := by
    rw [sum_QQ, mul_sum]
    refine sum_le_sum fun σ _ => ?_
    split_ifs with hN
    swap
    · simp
    have : (Db : ℝ) * lw p σ = ∑ x : Ed n → Bool, Db * (lw p σ * ew W σ x) := by
      rw [← mul_sum, ← mul_sum, ew1, mul_one]
    rw [this]
    refine sum_le_sum fun x _ => ?_
    have inner : ∑ u ∈ cand T i r σ x, ∑ U ∈ nest T σ (nb T x u) s, g ((σ, x), (u, U))
        = Db * (lw p σ * ew W σ x) *
          ∑ u ∈ cand T i r σ x, P x (Function.update σ u j) := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      have hc : (nest T σ (nb T x u) s).card = Db := by
        rw [card_nest T σ _ (nb_sub _ _ _)]
        refine prod_congr rfl fun ℓ _ => ?_
        rw [hN, (mem_cand.1 hu).2.2.2 ℓ]
      simp only [hg]
      rw [sum_const, hc, nsmul_eq_mul]
      ring
    rw [inner]
    refine mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (lw0 _) (ew0 _ _))) ?_
    have inj : Set.InjOn (fun u => Function.update σ u j) (cand T i r σ x) := by
      intro u hu w hw h
      by_contra hne
      have h1 := congrFun h w
      simp only [Function.update_self] at h1
      rw [Function.update_of_ne (Ne.symm hne), (mem_cand.1 hw).2.2.1] at h1
      exact hij h1
    rw [← sum_image inj]
    exact P1 _ _
  have key : (Db : ℝ) * (R / Df) = 2 * p j * pif W j N s / (p i * pif W i N r) := by
    have hid : (∏ ℓ, ((N ℓ).choose (s ℓ) : ℝ)) * Df
        = (∏ ℓ, ((N ℓ).choose (r ℓ) : ℝ)) * Db := by
      have : (∏ ℓ, (N ℓ).choose (s ℓ)) * Df = (∏ ℓ, (N ℓ).choose (r ℓ)) * Db := by
        rw [hDf, hDb, ← prod_mul_distrib, ← prod_mul_distrib]
        exact prod_congr rfl fun ℓ _ => choose_cntF _ _ _
      exact_mod_cast this
    have cr : (0:ℝ) < ∏ ℓ, ((N ℓ).choose (r ℓ) : ℝ) :=
      prod_pos fun ℓ _ => by exact_mod_cast Nat.choose_pos (hr ℓ)
    have e : (∏ ℓ, ((N ℓ).choose (s ℓ) : ℝ))
        = (∏ ℓ, ((N ℓ).choose (r ℓ) : ℝ)) * Db / Df := by
      rw [eq_div_iff Df0.ne']
      exact hid
    rw [pif_eq, pif_eq, hR, e]
    have := Df0.ne'
    have := cr.ne'
    have := hpi.ne'
    have := hB.ne'
    field_simp

  have Z0 : 0 ≤ (1 / (t0 * (Df:ℝ))) := by positivity
  refine step1.trans ?_
  refine (mul_le_mul_of_nonneg_left step2 Z0).trans ?_
  rw [← mul_sum, step3]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step4 (mul_nonneg R0 C0)) Z0).trans
    (le_of_eq ?_)
  rw [← key]
  ring

end PrivBayesTest.Dev.T17
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! Concentration, and the finite-`n` bound on the success probability. -/

namespace PrivBayesTest.Dev.T17

open Finset

variable {n k : ℕ}

def Zs (T : Finset (Fin n)) (σ : Fin n → Fin k) (s : Fin k → ℕ) (v : Fin n)
    (x : Ed n → Bool) : ℝ :=
  if ∀ ℓ, Nc (nb T x v) σ ℓ = s ℓ then 1 else 0

def Dv (T : Finset (Fin n)) (v : Fin n) : Finset (Ed n) :=
  univ.filter (fun e => e.1 ∈ T.image (fun t => s(v, t)))

lemma ed_mem_Dv (T : Finset (Fin n)) {v t : Fin n} (h : v ≠ t) : ed v t h ∈ Dv T v ↔ t ∈ T := by
  simp only [Dv, mem_filter, mem_univ, true_and]
  exact mem_image_edge T v t

lemma nb_congr (T : Finset (Fin n)) (v : Fin n) (hv : v ∉ T) (x y : Ed n → Bool)
    (h : ∀ e ∈ Dv T v, x e = y e) : nb T x v = nb T y v := by
  unfold nb
  refine filter_congr fun t ht => ?_
  have hvt : v ≠ t := fun h' => hv (h' ▸ ht)
  rw [adj_of_ne x hvt, adj_of_ne y hvt, h _ ((ed_mem_Dv T hvt).2 ht)]

lemma Dv_disj (T : Finset (Fin n)) (v w : Fin n) (hv : v ∉ T) (hw : w ∉ T) (h : v ≠ w) :
    Disjoint (Dv T v) (Dv T w) := by
  rw [disjoint_left]
  intro e h1 h2
  simp only [Dv, mem_filter, mem_univ, true_and, mem_image] at h1 h2
  obtain ⟨a, ha, e1⟩ := h1
  obtain ⟨b, hb, e2⟩ := h2
  rcases Sym2.eq_iff.1 (e1.trans e2.symm) with ⟨h3, _⟩ | ⟨h3, _⟩
  · exact h h3
  · exact hv (h3 ▸ hb)

lemma Ex_Zs (W : Matrix (Fin k) (Fin k) ℝ) (hW : ∀ a b, W a b = W b a) (T : Finset (Fin n))
    (σ : Fin n → Fin k) (s : Fin k → ℕ) (v : Fin n) (hv : v ∉ T) :
    Ex (emu W σ) (Zs T σ s v) = pif W (σ v) (Nc T σ) s := by
  set F := T.powerset.filter (fun U => ∀ ℓ, Nc U σ ℓ = s ℓ) with hF
  set y : Finset (Fin n) → Ed n → Bool :=
    fun U e => decide (e.1 ∈ U.image (fun t => s(v, t))) with hy
  have cyl : ∀ x : Ed n → Bool, ∀ U ⊆ T, ((∀ e ∈ Dv T v, x e = y U e) ↔ nb T x v = U) := by
    intro x U hU
    constructor
    · intro h
      ext t
      unfold nb
      rw [mem_filter]
      constructor
      · rintro ⟨ht, ha⟩
        have hvt : v ≠ t := fun h' => hv (h' ▸ ht)
        rw [adj_of_ne x hvt, h _ ((ed_mem_Dv T hvt).2 ht)] at ha
        simp only [hy, ed, decide_eq_true_iff, mem_image_edge] at ha
        exact ha
      · intro htU
        have ht := hU htU
        have hvt : v ≠ t := fun h' => hv (h' ▸ ht)
        refine ⟨ht, ?_⟩
        rw [adj_of_ne x hvt, h _ ((ed_mem_Dv T hvt).2 ht)]
        simp only [hy, ed, decide_eq_true_iff, mem_image_edge]
        exact htU
    · intro h e he
      simp only [Dv, mem_filter, mem_univ, true_and, mem_image] at he
      obtain ⟨t, ht, het⟩ := he
      have hvt : v ≠ t := fun h' => hv (h' ▸ ht)
      have : e = ed v t hvt := Subtype.ext het.symm
      subst this
      rw [← adj_of_ne x hvt]
      have : t ∈ U ↔ adj x v t = true := by rw [← h]; simp [nb, ht]
      simp only [hy, ed, mem_image_edge]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
  have decomp : Zs T σ s v = fun x => ∑ U ∈ F, if ∀ e ∈ Dv T v, x e = y U e then 1 else 0 := by
    funext x
    have : ∀ U ∈ F, (if ∀ e ∈ Dv T v, x e = y U e then (1:ℝ) else 0)
        = if nb T x v = U then 1 else 0 := by
      intro U hU
      have hUT : U ⊆ T := mem_powerset.1 (mem_filter.1 hU).1
      exact if_congr (cyl x U hUT) rfl rfl
    rw [sum_congr rfl this, sum_ite_eq]
    unfold Zs
    refine if_congr ?_ rfl rfl
    simp [hF, nb_sub]
  have each : ∀ U ∈ F, Ex (emu W σ) (fun x => if ∀ e ∈ Dv T v, x e = y U e then 1 else 0)
      = Bf W (σ v) (Nc T σ) s := by
    intro U hU
    have hUT : U ⊆ T := mem_powerset.1 (mem_filter.1 hU).1
    have hc : Nc U σ = s := funext (mem_filter.1 hU).2
    rw [Ex_cyl (emu_sum W σ), ← hc, ← prod_T W (σ v) σ T U hUT]
    symm
    refine prod_bij (fun t ht => ed v t (fun h' => hv (h' ▸ ht))) ?_ ?_ ?_ ?_
    · intro t ht
      exact (ed_mem_Dv T _).2 ht
    · intro a ha b hb h
      have h' : s(v, a) = s(v, b) := congrArg Subtype.val h
      exact Sym2.congr_right.1 h'
    · intro e he
      simp only [Dv, mem_filter, mem_univ, true_and, mem_image] at he
      obtain ⟨t, ht, het⟩ := he
      exact ⟨t, ht, Subtype.ext het⟩
    · intro t ht
      have hvt : v ≠ t := fun h' => hv (h' ▸ ht)
      have e1 : y U (ed v t hvt) = decide (t ∈ U) := by
        simp only [hy, ed, mem_image_edge]
      unfold emu
      rw [e1, ep_ed W hW σ v t hvt]
  rw [decomp, Ex_sum, sum_congr rfl each, sum_const, nsmul_eq_mul, pif_eq, hF, card_counts]
  push_cast
  rfl

/-- Given the labels, the number of candidates is typically large. -/
lemma few_cand (W : Matrix (Fin k) (Fin k) ℝ) (hW : ∀ a b, W a b = W b a)
    (W0 : ∀ a b, 0 ≤ W a b) (W1 : ∀ a b, W a b ≤ 1) (Wm : ℝ) (hWm : ∀ a b, W a b ≤ Wm)
    (T : Finset (Fin n)) (σ : Fin n → Fin k) (j : Fin k) (s : Fin k → ℕ)
    (M : ℕ) (hM : (Tᶜ.filter (σ · = j)).card = M) (M0 : 0 < M)
    (hpos : 0 < pif W j (Nc T σ) s) (t0 : ℝ) (ht : t0 ≤ M * pif W j (Nc T σ) s / 4) :
    Ex (emu W σ) (fun x => if ((cand T j s σ x).card : ℝ) < t0 then 1 else 0)
      ≤ 4 / (M * pif W j (Nc T σ) s) + 4 * Tᶜ.card * Wm := by
  set π := pif W j (Nc T σ) s with hπ
  set V := Tᶜ.filter (σ · = j) with hV
  have h0 := emu_nonneg W W0 W1 σ (n := n)
  have h1 := emu_sum W σ (n := n)
  have Wm0 : 0 ≤ Wm := (W0 j j).trans (hWm j j)
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have hMπ : (0:ℝ) < M * π := mul_pos Mr hpos
  have vT : ∀ v ∈ V, v ∉ T := fun v hv => mem_compl.1 (mem_filter.1 hv).1
  have EZ : ∀ v ∈ V, Ex (emu W σ) (Zs T σ s v) = π := by
    intro v hv
    rw [Ex_Zs W hW T σ s v (vT v hv), (mem_filter.1 hv).2]
  have sumEZ : ∑ v ∈ V, Ex (emu W σ) (Zs T σ s v) = M * π := by
    rw [sum_congr rfl EZ, sum_const, nsmul_eq_mul, hM]
  have Z01 : ∀ v x, Zs T σ s v x = 0 ∨ Zs T σ s v x = 1 := by
    intro v x
    unfold Zs
    split_ifs <;> simp
  have Z0 : ∀ v x, 0 ≤ Zs T σ s v x := fun v x => by
    rcases Z01 v x with h | h <;> rw [h]
    exact zero_le_one
  have Zdep : ∀ v ∈ V, ∀ x y : Ed n → Bool, (∀ e ∈ Dv T v, x e = y e) →
      Zs T σ s v x = Zs T σ s v y := by
    intro v hv x y h
    unfold Zs
    rw [nb_congr T v (vT v hv) x y h]
  have C1 := cheb h0 h1 V (Zs T σ s) (Dv T) (fun v _ => Z01 v) Zdep
    (fun a ha b hb h => Dv_disj T a b (vT a ha) (vT b hb) h) (M * π / 2) (by positivity)
  rw [sumEZ] at C1
  set Y' : (Ed n → Bool) → ℝ := fun x =>
    ∑ v ∈ V, ∑ w ∈ Tᶜ.erase v, Zs T σ s v x * (if adj x v w = true then 1 else 0) with hY'
  have Y'0 : ∀ x, 0 ≤ Y' x := fun x => sum_nonneg fun v _ => sum_nonneg fun w _ =>
    mul_nonneg (Z0 _ _) (by split_ifs <;> norm_num)
  have EY' : Ex (emu W σ) Y' ≤ M * π * (Tᶜ.card * Wm) := by
    have each : ∀ v ∈ V, Ex (emu W σ) (fun x => ∑ w ∈ Tᶜ.erase v,
        Zs T σ s v x * (if adj x v w = true then 1 else 0)) ≤ π * (Tᶜ.card * Wm) := by
      intro v hv
      rw [Ex_sum]
      have one : ∀ w ∈ Tᶜ.erase v, Ex (emu W σ)
          (fun x => Zs T σ s v x * (if adj x v w = true then 1 else 0)) ≤ π * Wm := by
        intro w hw
        have hvw : v ≠ w := (ne_of_mem_erase hw).symm
        have wT : w ∉ T := mem_compl.1 (mem_of_mem_erase hw)
        have hnm : ed v w hvw ∉ Dv T v := fun h => wT ((ed_mem_Dv T hvw).1 h)
        rw [Ex_indep h1 (Dv T v) (Zs T σ s v) (fun x => if adj x v w = true then 1 else 0)
          (Zdep v hv), EZ v hv]
        swap
        · intro x y h
          rw [adj_of_ne x hvw, adj_of_ne y hvw, h _ hnm]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have e : (fun x : Ed n → Bool => if adj x v w = true then (1:ℝ) else 0)
            = fun x => if ∀ e ∈ ({ed v w hvw} : Finset (Ed n)), x e = true then 1 else 0 := by
          funext x
          refine if_congr ?_ rfl rfl
          rw [adj_of_ne x hvw]
          simp
        rw [e, Ex_cyl h1 {ed v w hvw} (fun _ => true), prod_singleton]
        unfold emu
        rw [ep_ed W hW σ v w hvw]
        simpa [bw] using hWm (σ v) (σ w)
      refine (sum_le_card_nsmul _ _ _ one).trans ?_
      rw [nsmul_eq_mul]
      have : ((Tᶜ.erase v).card : ℝ) ≤ Tᶜ.card := by exact_mod_cast card_erase_le
      calc ((Tᶜ.erase v).card : ℝ) * (π * Wm) ≤ Tᶜ.card * (π * Wm) :=
            mul_le_mul_of_nonneg_right this (mul_nonneg hpos.le Wm0)
        _ = _ := by ring
    rw [hY', Ex_sum]
    refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, hM, mul_assoc]
  have point : ∀ x, (if ((cand T j s σ x).card : ℝ) < t0 then (1:ℝ) else 0)
      ≤ (if M * π / 2 ≤ |∑ v ∈ V, Zs T σ s v x - M * π| then 1 else 0)
        + (4 / (M * π)) * Y' x := by
    intro x
    have nn : (0:ℝ) ≤ (4 / (M * π)) * Y' x := mul_nonneg (div_nonneg (by norm_num) hMπ.le) (Y'0 x)
    split_ifs with hc hd hd
    · linarith
    · rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ hMπ, one_mul]
      rw [not_le, abs_lt] at hd
      have key : ∑ v ∈ V, Zs T σ s v x - Y' x ≤ (cand T j s σ x).card := by
        have : ((cand T j s σ x).card : ℝ) = ∑ v ∈ V, if v ∈ cand T j s σ x then (1:ℝ) else 0 := by
          rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
          congr 2
          symm
          apply inter_eq_right.2
          intro v hv
          have := mem_cand.1 hv
          exact mem_filter.2 ⟨mem_compl.2 this.1, this.2.2.1⟩
        rw [this, hY', ← sum_sub_distrib]
        refine sum_le_sum fun v hv => ?_
        have inner0 : 0 ≤ ∑ w ∈ Tᶜ.erase v,
            Zs T σ s v x * (if adj x v w = true then 1 else 0) :=
          sum_nonneg fun w _ => mul_nonneg (Z0 _ _) (by split_ifs <;> norm_num)
        by_cases hm : v ∈ cand T j s σ x
        · rw [if_pos hm]
          rcases Z01 v x with h | h <;> linarith
        · rw [if_neg hm, sub_nonpos]
          rcases Z01 v x with h | h
          · rw [h]
            simp
          · have hz : ∀ ℓ, Nc (nb T x v) σ ℓ = s ℓ := by
              unfold Zs at h
              split_ifs at h with h'
              · exact h'
              · exact absurd h (by norm_num)
            have : ∃ w ∈ Tᶜ, adj x v w = true := by
              by_contra hcon
              push Not at hcon
              refine hm (mem_cand.2 ⟨vT v hv, fun w hw => ?_, (mem_filter.1 hv).2, hz⟩)
              simpa using hcon w hw
            obtain ⟨w, hw, ha⟩ := this
            have hwv : w ≠ v := by
              intro h'
              subst h'
              simp [adj] at ha
            have := single_le_sum (f := fun w => Zs T σ s v x * (if adj x v w = true then 1 else 0))
              (fun w _ => mul_nonneg (Z0 _ _) (by split_ifs <;> norm_num))
              (mem_erase.2 ⟨hwv, hw⟩)
            simpa [h, ha] using this
      linarith [hd.1]
    · linarith
    · linarith
  refine (Ex_mono h0 point).trans ?_
  rw [Ex_add, Ex_const_mul]
  have a : M * π / (M * π / 2) ^ 2 = 4 / (M * π) := by
    field_simp
    ring
  rw [a] at C1
  refine add_le_add C1 ?_
  refine (mul_le_mul_of_nonneg_left EY' (div_nonneg (by norm_num) hMπ.le)).trans (le_of_eq ?_)
  have := Mr.ne'
  have := hpos.ne'
  field_simp

/-! ### The labels -/

def Good (p : Fin k → ℝ) (t : ℕ) (τ : ℝ) (N : Fin k → ℕ) : Prop :=
  ∀ ℓ, |(N ℓ : ℝ) - p ℓ * t| ≤ τ ∧ (p ℓ = 0 → N ℓ = 0)

open Classical in
lemma labels_bad (p : Fin k → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1)
    (T : Finset (Fin n)) (j : Fin k) (hpj : 0 < p j) (m : ℕ) (hm : Tᶜ.card = m) (m0 : 0 < m)
    (τ : ℝ) (τ0 : 0 < τ) :
    ∑ σ : Fin n → Fin k, (if Good p T.card τ (Nc T σ) ∧
        (m : ℝ) * p j / 2 ≤ (Tᶜ.filter (σ · = j)).card then 0 else lw p σ)
      ≤ T.card / τ ^ 2 + 4 / (m * p j) := by
  set μ : Fin n → Fin k → ℝ := fun _ => p with hμ
  have h0 : ∀ v b, 0 ≤ μ v b := fun _ b => hp0 b
  have h1 : ∀ v, ∑ b, μ v b = 1 := fun _ => hp1
  set Z : Fin k → Fin n → (Fin n → Fin k) → ℝ := fun ℓ v σ => if σ v = ℓ then 1 else 0 with hZ
  have EZ : ∀ ℓ v, Ex μ (Z ℓ v) = p ℓ := by
    intro ℓ v
    have e : Z ℓ v = fun σ => if ∀ w ∈ ({v} : Finset (Fin n)), σ w = ℓ then 1 else 0 := by
      funext σ
      simp [hZ]
    rw [e]
    convert (Ex_cyl h1 {v} (fun _ => ℓ)).trans (prod_singleton _ _)
  have sumZ : ∀ (A : Finset (Fin n)) ℓ σ, ∑ v ∈ A, Z ℓ v σ = (A.filter (σ · = ℓ)).card := by
    intro A ℓ σ
    simp only [hZ, sum_boole]
  have ch : ∀ (A : Finset (Fin n)) ℓ (t : ℝ), 0 < t →
      Ex μ (fun σ => if t ≤ |((A.filter (σ · = ℓ)).card : ℝ) - p ℓ * A.card| then 1 else 0)
        ≤ p ℓ * A.card / t ^ 2 := by
    intro A ℓ t ht
    have := cheb h0 h1 A (Z ℓ) (fun v => {v})
      (fun v _ σ => by simp only [hZ]; split_ifs <;> simp)
      (fun v _ x y h => by simp only [hZ, h v (mem_singleton_self v)])
      (fun a _ b _ h => disjoint_singleton.2 h) t ht
    simp only [EZ, sum_const, nsmul_eq_mul, sumZ] at this
    rwa [mul_comm (p ℓ)]
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have point : ∀ σ : Fin n → Fin k, (if Good p T.card τ (Nc T σ) ∧
        (m : ℝ) * p j / 2 ≤ (Tᶜ.filter (σ · = j)).card then 0 else lw p σ)
      ≤ pw μ σ * ((∑ ℓ, if τ ≤ |((T.filter (σ · = ℓ)).card : ℝ) - p ℓ * T.card| then (1:ℝ) else 0)
        + (if (m:ℝ) * p j / 2 ≤ |((Tᶜ.filter (σ · = j)).card : ℝ) - p j * (Tᶜ).card|
            then 1 else 0)) := by
    intro σ
    have lwe : lw p σ = pw μ σ := rfl
    have nn1 : (0:ℝ) ≤ ∑ ℓ, if τ ≤ |((T.filter (σ · = ℓ)).card : ℝ) - p ℓ * T.card|
        then (1:ℝ) else 0 := sum_nonneg fun ℓ _ => by split_ifs <;> norm_num
    have nn2 : (0:ℝ) ≤ if (m:ℝ) * p j / 2 ≤
        |((Tᶜ.filter (σ · = j)).card : ℝ) - p j * (Tᶜ).card| then (1:ℝ) else 0 := by
      split_ifs <;> norm_num
    have nnw : 0 ≤ pw μ σ := pw_nonneg h0 σ
    by_cases h : Good p T.card τ (Nc T σ) ∧
        (m : ℝ) * p j / 2 ≤ (Tᶜ.filter (σ · = j)).card
    · rw [if_pos h]
      exact mul_nonneg nnw (add_nonneg nn1 nn2)
    · rw [if_neg h]
      rw [lwe]
      rcases eq_or_lt_of_le nnw with hz | hpos
      · rw [← hz, zero_mul]
      refine le_mul_of_one_le_right nnw ?_
      have pos : ∀ v, p (σ v) ≠ 0 := fun v hv => by
        have : pw μ σ = 0 := prod_eq_zero (mem_univ v) hv
        exact hpos.ne' this
      rw [not_and_or] at h
      rcases h with h | h
      · unfold Good at h
        rw [not_forall] at h
        obtain ⟨ℓ, hℓ⟩ := h
        rw [not_and_or] at hℓ
        rcases hℓ with hℓ | hℓ
        · rw [not_le] at hℓ
          have : (1:ℝ) ≤ ∑ ℓ, if τ ≤ |((T.filter (σ · = ℓ)).card : ℝ) - p ℓ * T.card|
              then (1:ℝ) else 0 := by
            refine le_trans (le_of_eq ?_) (single_le_sum
              (fun ℓ _ => by split_ifs <;> norm_num) (mem_univ ℓ))
            rw [if_pos]
            exact hℓ.le
          linarith
        · rw [Classical.not_imp] at hℓ
          obtain ⟨hz, hN⟩ := hℓ
          obtain ⟨v, hv⟩ := card_ne_zero.1 hN
          exact absurd ((mem_filter.1 hv).2 ▸ hz) (pos v)
      · rw [not_le] at h
        have : (m:ℝ) * p j / 2 ≤ |((Tᶜ.filter (σ · = j)).card : ℝ) - p j * (Tᶜ).card| := by
          rw [hm, abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith
        rw [if_pos this]
        linarith
  refine (sum_le_sum fun σ _ => point σ).trans ?_
  change Ex μ (fun σ =>
    (∑ ℓ, if τ ≤ |((T.filter (σ · = ℓ)).card : ℝ) - p ℓ * T.card| then (1:ℝ) else 0)
      + (if (m:ℝ) * p j / 2 ≤ |((Tᶜ.filter (σ · = j)).card : ℝ) - p j * (Tᶜ).card|
          then 1 else 0)) ≤ _
  rw [Ex_add, Ex_sum]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun ℓ _ => ch T ℓ τ τ0).trans (le_of_eq ?_)
    rw [← sum_div, ← sum_mul, hp1, one_mul]
  · refine (ch Tᶜ j _ (by positivity)).trans (le_of_eq ?_)
    rw [hm]
    have := mr.ne'
    have := hpj.ne'
    field_simp
    ring

/-! ### The finite bound -/

lemma finite_bound (W : Matrix (Fin k) (Fin k) ℝ) (hW : ∀ a b, W a b = W b a)
    (W0 : ∀ a b, 0 ≤ W a b) (W1 : ∀ a b, W a b ≤ 1) (p : Fin k → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ)
    (hp1 : ∑ ℓ, p ℓ = 1) (Wm : ℝ) (hWm : ∀ a b, W a b ≤ Wm) (T : Finset (Fin n))
    (m : ℕ) (hm : Tᶜ.card = m) (m0 : 0 < m) (hsmall : (m : ℝ) * Wm ≤ 1 / 2)
    (i j : Fin k) (hij : i ≠ j) (hpi : 0 < p i) (hpj : 0 < p j) (r s : Fin k → ℕ)
    (τ : ℝ) (τ0 : 0 < τ) (Li Lj : ℝ) (Li0 : 0 < Li) (Lj0 : 0 < Lj)
    (hN : ∀ N, Good p T.card τ N → (∀ ℓ, r ℓ ≤ N ℓ) ∧ (∀ ℓ, s ℓ ≤ N ℓ) ∧
      0 < Bf W i N r ∧ Li ≤ pif W i N r ∧ Lj ≤ pif W j N s)
    (P : (Ed n → Bool) → (Fin n → Fin k) → ℝ) (P0 : ∀ x τ, 0 ≤ P x τ)
    (P1 : ∀ x (F : Finset (Fin n → Fin k)), ∑ τ ∈ F, P x τ ≤ 1)
    (C : ℝ) (C0 : 0 ≤ C)
    (hP : ∀ x x' : Ed n → Bool, (univ.filter (fun e => x e ≠ x' e)).card
      ≤ ∑ ℓ, Nat.dist (s ℓ) (r ℓ) → ∀ τ, P x τ ≤ C * P x' τ) :
    ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool, lw p σ * ew W σ x * P x σ
      ≤ T.card / τ ^ 2 + 4 / (m * p j) + 8 / (m * p j * Lj) + 4 * m * Wm
        + 16 * C / (m * p i * Li) := by
  classical
  set t0 : (Fin k → ℕ) → ℝ := fun N => m * p j * pif W j N s / 8 with ht0
  set E : (Fin n → Fin k) → Prop := fun σ => Good p T.card τ (Nc T σ) ∧
    (m : ℝ) * p j / 2 ≤ (Tᶜ.filter (σ · = j)).card with hE
  set Ns : Finset (Fin k → ℕ) := (univ.image (Nc (k := k) T)).filter (Good p T.card τ) with hNs
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have Wm0 : 0 ≤ Wm := (W0 j j).trans (hWm j j)
  have lw0 : ∀ σ : Fin n → Fin k, 0 ≤ lw p σ := fun σ => prod_nonneg fun v _ => hp0 _
  have ew0 : ∀ (σ : Fin n → Fin k) (x : Ed n → Bool), 0 ≤ ew W σ x := fun σ x =>
    prod_nonneg fun e _ => bw_nonneg (ep_mem W W0 W1 σ e).1 (ep_mem W W0 W1 σ e).2 _
  have ew1 : ∀ σ : Fin n → Fin k, ∑ x : Ed n → Bool, ew W σ x = 1 := fun σ =>
    sum_pw (μ := emu W σ) (emu_sum W σ)
  have lwsum : ∑ σ : Fin n → Fin k, lw p σ = 1 :=
    sum_pw (μ := fun _ : Fin n => p) (fun _ => hp1)
  have P1' : ∀ x τ, P x τ ≤ 1 := fun x τ => by simpa using P1 x {τ}
  set c : ℝ := 8 / (m * p j * Lj) + 4 * m * Wm with hc
  have c0 : 0 ≤ c := by positivity
  set g : (Fin n → Fin k) → (Ed n → Bool) → (Fin k → ℕ) → ℝ := fun σ x N =>
    if Nc T σ = N ∧ t0 N ≤ ((cand T j s σ x).card : ℝ) then lw p σ * ew W σ x * P x σ else 0
    with hg
  have g0 : ∀ σ x N, 0 ≤ g σ x N := fun σ x N => by
    simp only [hg]
    split_ifs
    · exact mul_nonneg (mul_nonneg (lw0 _) (ew0 _ _)) (P0 _ _)
    · exact le_rfl
  have per : ∀ σ : Fin n → Fin k, ∑ x : Ed n → Bool, lw p σ * ew W σ x * P x σ
      ≤ (if E σ then 0 else lw p σ) + lw p σ * c + ∑ x : Ed n → Bool, ∑ N ∈ Ns, g σ x N := by
    intro σ
    have gs : 0 ≤ ∑ x : Ed n → Bool, ∑ N ∈ Ns, g σ x N :=
      sum_nonneg fun x _ => sum_nonneg fun N _ => g0 _ _ _
    have triv : ∑ x : Ed n → Bool, lw p σ * ew W σ x * P x σ ≤ lw p σ := by
      calc ∑ x : Ed n → Bool, lw p σ * ew W σ x * P x σ
          ≤ ∑ x : Ed n → Bool, lw p σ * ew W σ x :=
            sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg (lw0 _) (ew0 _ _)) (P1' _ _)
        _ = lw p σ := by rw [← mul_sum, ew1, mul_one]
    by_cases h : E σ
    swap
    · rw [if_neg h]
      have := mul_nonneg (lw0 σ) c0
      linarith
    rw [if_pos h, zero_add]
    obtain ⟨hgood, hMj⟩ := h
    set M := (Tᶜ.filter (σ · = j)).card with hMdef
    have M0 : 0 < M := by
      have : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hMj
      exact_mod_cast this
    have Mr : (0:ℝ) < M := by exact_mod_cast M0
    have hLj := (hN _ hgood).2.2.2.2
    set π := pif W j (Nc T σ) s with hπ
    have π0 : 0 < π := Lj0.trans_le hLj
    have hMπ : m * p j * π / 2 ≤ M * π := by
      have := mul_le_mul_of_nonneg_right hMj π0.le
      linarith
    have ht : t0 (Nc T σ) ≤ M * π / 4 := by
      simp only [ht0, ← hπ]
      linarith
    have fc := few_cand W hW W0 W1 Wm hWm T σ j s M rfl M0 π0 (t0 (Nc T σ)) ht
    rw [← hπ, hm] at fc
    have fc' : Ex (emu W σ) (fun x => if ((cand T j s σ x).card : ℝ) < t0 (Nc T σ)
        then 1 else 0) ≤ c := by
      refine fc.trans (add_le_add ?_ le_rfl)
      rw [div_le_div_iff₀ (mul_pos Mr π0) (by positivity)]
      have h1 : m * p j * Lj ≤ m * p j * π :=
        mul_le_mul_of_nonneg_left hLj (by positivity)
      linarith
    have split : ∀ x : Ed n → Bool, lw p σ * ew W σ x * P x σ
        ≤ lw p σ * (ew W σ x * (if ((cand T j s σ x).card : ℝ) < t0 (Nc T σ) then 1 else 0))
          + ∑ N ∈ Ns, g σ x N := by
      intro x
      have hmem : Nc T σ ∈ Ns :=
        mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), hgood⟩
      have hs := single_le_sum (fun N _ => g0 σ x N) hmem
      have gn : 0 ≤ ∑ N ∈ Ns, g σ x N := sum_nonneg fun N _ => g0 _ _ _
      split_ifs with hlt
      · rw [mul_one]
        have := mul_le_of_le_one_right (mul_nonneg (lw0 σ) (ew0 σ x)) (P1' x σ)
        linarith
      · rw [mul_zero, mul_zero, zero_add]
        refine le_trans (le_of_eq ?_) hs
        simp only [hg]
        rw [if_pos ⟨trivial, not_lt.1 hlt⟩]
    refine (sum_le_sum fun x _ => split x).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left fc' (lw0 σ)) le_rfl
  have main : ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool, ∑ N ∈ Ns, g σ x N
      ≤ 16 * C / (m * p i * Li) := by
    have swap : ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool, ∑ N ∈ Ns, g σ x N
        = ∑ N ∈ Ns, ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool, g σ x N := by
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun σ _ => sum_comm
    rw [swap]
    set K := 16 * C / (m * p i * Li) with hK
    have K0 : 0 ≤ K := by positivity
    have each : ∀ N ∈ Ns, ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool, g σ x N
        ≤ K * ∑ σ : Fin n → Fin k, (if Nc T σ = N then lw p σ else 0) := by
      intro N hNm
      have hgood := (mem_filter.1 hNm).2
      obtain ⟨hr, hs, hB, hLi, hLj⟩ := hN N hgood
      have πj : 0 < pif W j N s := Lj0.trans_le hLj
      have πi : 0 < pif W i N r := Li0.trans_le hLi
      have t00 : 0 < t0 N := by
        simp only [ht0]
        positivity
      have dc := double_count W hW W0 W1 p hp0 Wm hWm T (by rw [hm]; exact hsmall) i j hij N r s
        hpi hB hr hs P P0 P1 C C0 hP (t0 N) t00
      refine dc.trans (mul_le_mul_of_nonneg_right ?_
        (sum_nonneg fun σ _ => by split_ifs <;> [exact lw0 σ; exact le_rfl]))
      have e : 1 / t0 N * (2 * p j * pif W j N s / (p i * pif W i N r)) * C
          = 16 * C / (m * p i * pif W i N r) := by
        simp only [ht0]
        have := πj.ne'
        have := πi.ne'
        have := mr.ne'
        have := hpi.ne'
        have := hpj.ne'
        field_simp
        ring
      rw [e, hK]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hLi (by positivity))
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum]
    refine mul_le_of_le_one_right K0 ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum fun σ _ => ?_) lwsum.le
    rw [sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact lw0 σ
  have bad := labels_bad p hp0 hp1 T j hpj m hm m0 τ τ0
  refine (sum_le_sum fun σ _ => per σ).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, lwsum, one_mul]
  have : ∑ σ : Fin n → Fin k, (if E σ then 0 else lw p σ) ≤ T.card / τ ^ 2 + 4 / (m * p j) := by
    refine le_trans (le_of_eq ?_) bad
    exact sum_congr rfl fun σ _ => if_congr Iff.rfl rfl rfl
  linarith

end PrivBayesTest.Dev.T17
end

section
set_option autoImplicit false

/-! Asymptotics of the binomial point probabilities in the logarithmic-degree regime. -/

namespace PrivBayesTest.Dev.T17

open Filter Topology

noncomputable def fDiv (θ x : ℝ) : ℝ := x * Real.log (x / θ) - x + θ

lemma log_factorial_le (x : ℕ) :
    Real.log (x.factorial) ≤ x * Real.log x - x + Real.log x / 2 + 1 := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have anti := Stirling.stirlingSeq'_antitone (Nat.zero_le y)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at anti
  rw [Stirling.stirlingSeq_one] at anti
  unfold Stirling.stirlingSeq at anti
  have xr : (0:ℝ) < ((y+1 : ℕ) : ℝ) := by positivity
  set z : ℝ := ((y+1 : ℕ) : ℝ) with hz
  have den : 0 < Real.sqrt (2 * z) * (z / Real.exp 1) ^ (y+1) := by positivity
  rw [div_le_iff₀ den] at anti
  have fpos : (0:ℝ) < (y+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 := Real.log_le_log fpos anti
  have s2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have sz : (0:ℝ) < Real.sqrt (2 * z) := by positivity
  rw [Real.log_mul (div_pos (Real.exp_pos 1) s2).ne' den.ne',
    Real.log_div (Real.exp_pos 1).ne' s2.ne', Real.log_exp,
    Real.log_mul sz.ne' (pow_pos (div_pos xr (Real.exp_pos 1)) _).ne', Real.log_pow,
    Real.log_div xr.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt (show (0:ℝ) ≤ 2 * z by linarith), Real.log_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    Real.log_mul (by norm_num) xr.ne', ← hz] at h1
  linarith

/-- Explicit lower bound for a binomial point probability. -/
lemma binom_lower (N x : ℕ) (q lo hi : ℝ) (q0 : 0 < q) (q1 : q < 1) (hlo : lo ≤ N)
    (hhi : (N:ℝ) ≤ hi) (hx : (x:ℝ) < lo) :
    x ≤ N ∧ 0 < q ^ x * (1 - q) ^ (N - x) ∧
    Real.exp (x * Real.log ((lo - x) * q) - x * Real.log x + x - Real.log x / 2 - 1
        - hi * q / (1 - q))
      ≤ (N.choose x : ℝ) * (q ^ x * (1 - q) ^ (N - x)) := by
  have xN : x ≤ N := by
    have : (x:ℝ) < N := hx.trans_le hlo
    exact_mod_cast this.le
  have q1' : 0 < 1 - q := by linarith
  refine ⟨xN, mul_pos (pow_pos q0 _) (pow_pos q1' _), ?_⟩
  have base : (0:ℝ) < lo - x := by linarith
  have fpos : (0:ℝ) < x.factorial := by exact_mod_cast Nat.factorial_pos _
  have c1 : (lo - x) ^ x / x.factorial ≤ (N.choose x : ℝ) := by
    refine le_trans ?_ (Nat.pow_le_choose x N)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ base.le ?_ _) fpos.le
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have c2 : (1 - q) ^ N ≤ (1 - q) ^ (N - x) :=
    pow_le_pow_of_le_one q1'.le (by linarith) (Nat.sub_le _ _)
  have low : (lo - x) ^ x / x.factorial * (q ^ x * (1 - q) ^ N)
      ≤ (N.choose x : ℝ) * (q ^ x * (1 - q) ^ (N - x)) :=
    mul_le_mul c1 (mul_le_mul_of_nonneg_left c2 (pow_nonneg q0.le _))
      (mul_nonneg (pow_nonneg q0.le _) (pow_nonneg q1'.le _)) (Nat.cast_nonneg _)
  refine le_trans ?_ low
  have pos : 0 < (lo - x) ^ x / x.factorial * (q ^ x * (1 - q) ^ N) :=
    mul_pos (div_pos (pow_pos base _) fpos) (mul_pos (pow_pos q0 _) (pow_pos q1' _))
  rw [← Real.le_log_iff_exp_le pos,
    Real.log_mul (div_pos (pow_pos base _) fpos).ne' (mul_pos (pow_pos q0 _) (pow_pos q1' _)).ne',
    Real.log_div (pow_pos base _).ne' fpos.ne',
    Real.log_mul (pow_pos q0 _).ne' (pow_pos q1' _).ne', Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_mul base.ne' q0.ne']
  have f := log_factorial_le x
  have l1 : - (q / (1 - q)) ≤ Real.log (1 - q) := by
    have := Real.one_sub_inv_le_log_of_pos q1'
    have e : 1 - (1 - q)⁻¹ = - (q / (1 - q)) := by
      field_simp
      ring
    linarith
  have l2 : - (hi * q / (1 - q)) ≤ N * Real.log (1 - q) := by
    have h1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg (α := ℝ) N)
    have h2 := mul_le_mul_of_nonneg_right hhi (div_nonneg q0.le q1'.le)
    rw [mul_div_assoc]
    linarith
  linarith

lemma tendsto_logn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_logn_div : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
  have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact this

/-- The exponent of a single binomial point probability. -/
lemma exponent_limit (θ P q0 c : ℝ) (hP : 0 < P) (hq : 0 < q0) (hθ : θ = P * q0) (hc : 0 ≤ c)
    (lo hi : ℕ → ℝ) (hlo : Tendsto (fun n => lo n / n) atTop (𝓝 P))
    (hhi : Tendsto (fun n => hi n / n) atTop (𝓝 P)) :
    Tendsto (fun n : ℕ =>
      ((⌊c * Real.log n⌋₊ : ℝ) * Real.log ((lo n - ⌊c * Real.log n⌋₊) * (Real.log n * q0 / n))
        - (⌊c * Real.log n⌋₊ : ℝ) * Real.log (⌊c * Real.log n⌋₊ : ℝ) + ⌊c * Real.log n⌋₊
        - Real.log (⌊c * Real.log n⌋₊ : ℝ) / 2 - 1
        - hi n * (Real.log n * q0 / n) / (1 - Real.log n * q0 / n)) / Real.log n)
      atTop (𝓝 (- fDiv θ c)) := by
  set x : ℕ → ℕ := fun n => ⌊c * Real.log n⌋₊ with hx
  have L := tendsto_logn
  have xL : Tendsto (fun n => (x n : ℝ) / Real.log n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc).comp L
  have invL : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := L.inv_tendsto_atTop
  have qn : Tendsto (fun n : ℕ => Real.log n * q0 / n) atTop (𝓝 0) := by
    have := tendsto_logn_div.mul_const q0
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    ring
  have hiT : Tendsto (fun n : ℕ => hi n * (Real.log n * q0 / n) / (1 - Real.log n * q0 / n)
      / Real.log n) atTop (𝓝 θ) := by
    have h := (hhi.mul_const q0).div (tendsto_const_nhds.sub qn : Tendsto
      (fun n : ℕ => (1:ℝ) - Real.log n * q0 / n) atTop (𝓝 (1 - 0))) (by norm_num)
    rw [sub_zero, div_one, ← hθ] at h
    refine h.congr' ?_
    filter_upwards [L.eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply]
    have := hn.ne'
    field_simp
  have mainT : Tendsto (fun n : ℕ => ((x n : ℝ) * Real.log ((lo n - x n) * (Real.log n * q0 / n))
      - (x n : ℝ) * Real.log (x n : ℝ)) / Real.log n) atTop (𝓝 (c * Real.log (θ / c))) ∧
      Tendsto (fun n : ℕ => Real.log (x n : ℝ) / Real.log n) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hc with h | h
    · have x0 : ∀ n, x n = 0 := fun n => by simp [hx, ← h]
      simp [x0, ← h]
    have xtop : Tendsto (fun n => (x n : ℝ)) atTop atTop := by
      have : Tendsto x atTop atTop :=
        tendsto_nat_floor_atTop.comp (L.const_mul_atTop h)
      exact tendsto_natCast_atTop_atTop.comp this
    have xn : Tendsto (fun n : ℕ => (x n : ℝ) / n) atTop (𝓝 0) := by
      have := xL.mul tendsto_logn_div
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [L.eventually_gt_atTop 0] with n hn
      have := hn.ne'
      field_simp
    have arg : Tendsto (fun n : ℕ => (lo n - x n) * (Real.log n * q0 / n) / x n) atTop
        (𝓝 (θ / c)) := by
      have := ((hlo.sub xn).mul_const q0).div xL h.ne'
      rw [sub_zero, ← hθ] at this
      refine this.congr' ?_
      filter_upwards [L.eventually_gt_atTop 0, xtop.eventually_gt_atTop 0,
        eventually_gt_atTop 0] with n hn hxn hn0
      simp only [Pi.div_apply]
      have := hn.ne'
      have := hxn.ne'
      have : (n:ℝ) ≠ 0 := by positivity
      field_simp
    have θ0 : 0 < θ := by rw [hθ]; positivity
    have argpos : ∀ᶠ n : ℕ in atTop, 0 < (lo n - x n) * (Real.log n * q0 / n) / x n :=
      arg.eventually (lt_mem_nhds (div_pos θ0 h))
    constructor
    · have := xL.mul (arg.log (div_pos θ0 h).ne')
      refine this.congr' ?_
      filter_upwards [argpos, xtop.eventually_gt_atTop 0] with n ha hxn
      have num : (lo n - x n) * (Real.log n * q0 / n) ≠ 0 := by
        intro hz
        rw [hz, zero_div] at ha
        exact lt_irrefl _ ha
      rw [Real.log_div num hxn.ne']
      ring
    · have l0 : Tendsto (fun n => Real.log (x n : ℝ) / (x n : ℝ)) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp xtop
      have := l0.mul xL
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [xtop.eventually_gt_atTop 0] with n hxn
      have := hxn.ne'
      field_simp
  have total := (((mainT.1.add xL).sub (mainT.2.div_const 2)).sub invL).sub hiT
  have val : c * Real.log (θ / c) + c - 0 / 2 - 0 - θ = - fDiv θ c := by
    unfold fDiv
    rw [show c / θ = (θ / c)⁻¹ by rw [inv_div], Real.log_inv]
    ring
  rw [val] at total
  refine total.congr fun n => ?_
  simp only [hx]
  ring

/-- Eventual lower bound, uniform over the admissible cluster sizes, for one coordinate. -/
lemma coord_lower (P q0 c η : ℝ) (hP : 0 ≤ P) (hq : 0 ≤ q0) (hc : 0 ≤ c)
    (hsupp : P * q0 = 0 → c = 0) (hη : 0 < η)
    (lo hi : ℕ → ℝ) (hlo : Tendsto (fun n => lo n / n) atTop (𝓝 P))
    (hhi : Tendsto (fun n => hi n / n) atTop (𝓝 P)) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, lo n ≤ N → (N:ℝ) ≤ hi n → (P = 0 → N = 0) →
      ⌊c * Real.log n⌋₊ ≤ N ∧
      0 < (min 1 (Real.log n * q0 / n)) ^ ⌊c * Real.log n⌋₊ *
        (1 - min 1 (Real.log n * q0 / n)) ^ (N - ⌊c * Real.log n⌋₊) ∧
      Real.exp (-(fDiv (P * q0) c + η) * Real.log n)
        ≤ (N.choose ⌊c * Real.log n⌋₊ : ℝ) *
          ((min 1 (Real.log n * q0 / n)) ^ ⌊c * Real.log n⌋₊ *
            (1 - min 1 (Real.log n * q0 / n)) ^ (N - ⌊c * Real.log n⌋₊)) := by
  have L := tendsto_logn
  have qn : Tendsto (fun n : ℕ => Real.log n * q0 / n) atTop (𝓝 0) := by
    have := tendsto_logn_div.mul_const q0
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    ring
  have qlt : ∀ᶠ n : ℕ in atTop, Real.log n * q0 / n < 1 := qn.eventually (gt_mem_nhds one_pos)
  by_cases hθ : P * q0 = 0
  · have c0 := hsupp hθ
    filter_upwards [qlt, L.eventually_ge_atTop 0] with n hn hL N _ _ hN
    have x0 : ⌊c * Real.log n⌋₊ = 0 := by simp [c0]
    have one : (1 - min 1 (Real.log n * q0 / n)) ^ N = 1 := by
      rcases mul_eq_zero.1 hθ with h | h
      · rw [hN h, pow_zero]
      · simp [h]
    simp only [x0, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one]
    refine ⟨Nat.zero_le _, one_pos, ?_⟩
    rw [Real.exp_le_one_iff]
    have f0 : fDiv (P * q0) c = 0 := by simp [fDiv, hθ, c0]
    rw [f0, zero_add]
    nlinarith
  have P0 : 0 < P := lt_of_le_of_ne hP fun h => hθ (by rw [← h, zero_mul])
  have Q0 : 0 < q0 := lt_of_le_of_ne hq fun h => hθ (by rw [← h, mul_zero])
  have lim := exponent_limit (P * q0) P q0 c P0 Q0 rfl hc lo hi hlo hhi
  have ev := lim.eventually (lt_mem_nhds (show - fDiv (P * q0) c - η < - fDiv (P * q0) c by
    linarith))
  have small : ∀ᶠ n : ℕ in atTop, (⌊c * Real.log n⌋₊ : ℝ) < lo n := by
    have xn : Tendsto (fun n : ℕ => (⌊c * Real.log n⌋₊ : ℝ) / n) atTop (𝓝 0) := by
      have xL : Tendsto (fun n : ℕ => (⌊c * Real.log n⌋₊ : ℝ) / Real.log n) atTop (𝓝 c) :=
        (tendsto_nat_floor_mul_div_atTop hc).comp L
      have := xL.mul tendsto_logn_div
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [L.eventually_gt_atTop 0] with n hn
      have := hn.ne'
      field_simp
    have := (hlo.sub xn).eventually (lt_mem_nhds (show (0:ℝ) < P - 0 by linarith))
    filter_upwards [this, eventually_gt_atTop 0] with n hn hn0
    have nr : (0:ℝ) < n := by exact_mod_cast hn0
    rw [← sub_div] at hn
    have := (div_pos_iff_of_pos_right nr).1 hn
    linarith
  filter_upwards [ev, small, qlt, L.eventually_gt_atTop 0, eventually_gt_atTop 0]
    with n hn hs hq1 hL hn0 N h1 h2 _
  have nr : (0:ℝ) < n := by exact_mod_cast hn0
  have qpos : 0 < Real.log n * q0 / n := div_pos (mul_pos hL Q0) nr
  rw [min_eq_right hq1.le]
  obtain ⟨a, b, d⟩ := binom_lower N ⌊c * Real.log n⌋₊ _ (lo n) (hi n) qpos hq1 h1 h2 hs
  refine ⟨a, b, le_trans (Real.exp_le_exp.2 ?_) d⟩
  rw [lt_div_iff₀ hL] at hn
  have e : -(fDiv (P * q0) c + η) = - fDiv (P * q0) c - η := by ring
  rw [e]
  exact hn.le

end PrivBayesTest.Dev.T17
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! The success probability for a fixed target labelling tends to zero. -/

namespace PrivBayesTest.Dev.T17

open Finset Filter Topology

variable {k : ℕ}

noncomputable def mS (n : ℕ) : ℕ := ⌊(n:ℝ) / Real.log n ^ 3⌋₊

noncomputable def Tn (n : ℕ) : Finset (Fin n) := (univ.filter (fun v : Fin n => v.val < mS n))ᶜ

lemma card_compl_Tn (n : ℕ) (h : mS n ≤ n) : (Tn n)ᶜ.card = mS n := by
  unfold Tn
  rw [compl_compl, Fin.card_filter_val_lt, min_eq_right h]

lemma card_Tn (n : ℕ) (h : mS n ≤ n) : ((Tn n).card : ℝ) = n - mS n := by
  have h1 := card_compl_add_card (Tn n)
  rw [card_compl_Tn n h, Fintype.card_fin] at h1
  have : (mS n : ℝ) + (Tn n).card = n := by exact_mod_cast h1
  linarith

lemma log_pow_small (a : ℝ) (ha : 0 < a) (K : ℝ) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * Real.log n ^ b ≤ (n:ℝ) ^ a := by
  have h : Tendsto (fun x : ℝ => K * (Real.log x ^ (b:ℝ) / x ^ a)) atTop (𝓝 (K * 0)) :=
    ((isLittleO_log_rpow_rpow_atTop (b:ℝ) ha).tendsto_div_nhds_zero).const_mul K
  rw [mul_zero] at h
  have := (h.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds one_pos)
  filter_upwards [this, eventually_gt_atTop 0] with n hn hn0
  have : (0:ℝ) < (n:ℝ) ^ a := by
    have : (0:ℝ) < n := by exact_mod_cast hn0
    positivity
  simp only [Function.comp, Real.rpow_natCast] at hn
  rw [← mul_div_assoc, div_lt_one this] at hn
  exact hn.le

lemma mS_le : ∀ᶠ n : ℕ in atTop, mS n ≤ n ∧ (mS n : ℝ) ≤ n / Real.log n ^ 3 := by
  filter_upwards [tendsto_logn.eventually_ge_atTop 1] with n hn
  have l3 : (1:ℝ) ≤ Real.log n ^ 3 := one_le_pow₀ hn
  have h1 : (mS n : ℝ) ≤ n / Real.log n ^ 3 :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (by linarith))
  refine ⟨?_, h1⟩
  have : (mS n : ℝ) ≤ n := h1.trans (div_le_self (Nat.cast_nonneg _) l3)
  exact_mod_cast this

lemma mS_lower (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (1 - a) ≤ mS n := by
  filter_upwards [log_pow_small a ha 2 3, tendsto_logn.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n h hl hn
  have n0 : (0:ℝ) < n := by linarith
  have l3 : (1:ℝ) ≤ Real.log n ^ 3 := one_le_pow₀ hl
  have na : (0:ℝ) < (n:ℝ) ^ a := Real.rpow_pos_of_pos n0 _
  have key : 2 * (n:ℝ) ^ (1 - a) ≤ n / Real.log n ^ 3 := by
    rw [Real.rpow_sub n0, Real.rpow_one, le_div_iff₀ (by linarith)]
    have e : 2 * ((n:ℝ) / (n:ℝ) ^ a) * Real.log n ^ 3
        = (n / (n:ℝ) ^ a) * (2 * Real.log n ^ 3) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left h (div_nonneg n0.le na.le)).trans (le_of_eq ?_)
    exact div_mul_cancel₀ _ na.ne'
  have fl := Nat.lt_floor_add_one ((n:ℝ) / Real.log n ^ 3)
  have big : (1:ℝ) ≤ (n:ℝ) ^ (1 - a) := Real.one_le_rpow hn (by linarith)
  unfold mS
  linarith

lemma mS_div : Tendsto (fun n : ℕ => (mS n : ℝ) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := tendsto_logn.inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [mS_le, tendsto_logn.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n hm hl hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have l0 : (0:ℝ) < Real.log n := by linarith
  rw [div_le_iff₀ n0, inv_mul_eq_div]
  refine hm.2.trans (div_le_div_of_nonneg_left n0.le l0 ?_)
  exact le_self_pow₀ hl (by norm_num)

lemma rpow34_div : Tendsto (fun n : ℕ => (n:ℝ) ^ (3/4 : ℝ) / n) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [eq_div_iff n0.ne']
  conv_lhs => arg 2; rw [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_add n0]
  norm_num

/-- Lower bound on the profile probability, uniform over typical cluster sizes. -/
lemma pif_lower (p : Fin k → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ0 : ∀ a b, 0 ≤ Q a b) (a : Fin k) (c : Fin k → ℝ) (c0 : ∀ ℓ, 0 ≤ c ℓ)
    (hsupp : ∀ ℓ, p ℓ * Q a ℓ = 0 → c ℓ = 0) (η : ℝ) (hη : 0 < η)
    (W : ℕ → Matrix (Fin k) (Fin k) ℝ) (hW : ∀ n a b, W n a b = min 1 (Real.log n * Q a b / n)) :
    ∀ᶠ n : ℕ in atTop, ∀ N : Fin k → ℕ, Good p (Tn n).card ((n:ℝ) ^ (3/4 : ℝ)) N →
      (∀ ℓ, ⌊c ℓ * Real.log n⌋₊ ≤ N ℓ) ∧
      0 < Bf (W n) a N (fun ℓ => ⌊c ℓ * Real.log n⌋₊) ∧
      Real.exp (-((∑ ℓ, fDiv (p ℓ * Q a ℓ) (c ℓ)) + η) * Real.log n)
        ≤ pif (W n) a N (fun ℓ => ⌊c ℓ * Real.log n⌋₊) := by
  set η' := η / (k + 1) with hη'
  have η'0 : 0 < η' := by positivity
  have lim : ∀ ℓ, ∀ sg : ℝ, Tendsto (fun n : ℕ =>
      (p ℓ * ((n:ℝ) - mS n) + sg * (n:ℝ) ^ (3/4 : ℝ)) / n) atTop (𝓝 (p ℓ)) := by
    intro ℓ sg
    have h := (((tendsto_const_nhds (x := (1:ℝ))).sub mS_div).const_mul (p ℓ)).add
      (rpow34_div.const_mul sg)
    rw [sub_zero, mul_one, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (n:ℝ) ≠ 0 := by positivity
    field_simp
  have all := fun ℓ => coord_lower (p ℓ) (Q a ℓ) (c ℓ) η' (hp0 ℓ) (hQ0 a ℓ) (c0 ℓ) (hsupp ℓ)
    η'0 _ _ (lim ℓ (-1)) (lim ℓ 1)
  filter_upwards [eventually_all.2 all, mS_le, tendsto_logn.eventually_ge_atTop 0]
    with n hn hm hl N hN
  have Tc := card_Tn n hm.1
  have each : ∀ ℓ, ⌊c ℓ * Real.log n⌋₊ ≤ N ℓ ∧
      0 < W n a ℓ ^ ⌊c ℓ * Real.log n⌋₊ * (1 - W n a ℓ) ^ (N ℓ - ⌊c ℓ * Real.log n⌋₊) ∧
      Real.exp (-(fDiv (p ℓ * Q a ℓ) (c ℓ) + η') * Real.log n)
        ≤ ((N ℓ).choose ⌊c ℓ * Real.log n⌋₊ : ℝ) *
          (W n a ℓ ^ ⌊c ℓ * Real.log n⌋₊ * (1 - W n a ℓ) ^ (N ℓ - ⌊c ℓ * Real.log n⌋₊)) := by
    intro ℓ
    have g := hN ℓ
    rw [Tc, abs_le] at g
    rw [hW]
    exact hn ℓ (N ℓ) (by linarith [g.1.1]) (by linarith [g.1.2]) g.2
  refine ⟨fun ℓ => (each ℓ).1, prod_pos fun ℓ _ => (each ℓ).2.1, ?_⟩
  unfold pif
  refine le_trans ?_ (prod_le_prod (fun ℓ _ => (Real.exp_pos _).le) fun ℓ _ => (each ℓ).2.2)
  rw [← Real.exp_sum, Real.exp_le_exp, ← sum_mul, sum_neg_distrib, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add le_rfl ?_)) hl
  rw [hη', mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

lemma dist_floor_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Nat.dist ⌊a⌋₊ ⌊b⌋₊ : ℝ) ≤ |b - a| + 1 := by
  have a1 := Nat.floor_le ha
  have a2 := Nat.lt_floor_add_one a
  have b1 := Nat.floor_le hb
  have b2 := Nat.lt_floor_add_one b
  rcases le_total ⌊a⌋₊ ⌊b⌋₊ with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    have := le_abs_self (b - a)
    linarith
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    have := neg_le_abs (b - a)
    linarith

lemma core (p : Fin k → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1)
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQs : ∀ a b, Q a b = Q b a) (hQ0 : ∀ a b, 0 ≤ Q a b)
    (ε : ℝ) (hε : 0 < ε) (i j : Fin k) (hij : i ≠ j) (hpi : 0 < p i) (hpj : 0 < p j)
    (r s : Fin k → ℝ) (r0 : ∀ ℓ, 0 ≤ r ℓ) (s0 : ∀ ℓ, 0 ≤ s ℓ)
    (hr : ∀ ℓ, p ℓ * Q i ℓ = 0 → r ℓ = 0) (hs : ∀ ℓ, p ℓ * Q j ℓ = 0 → s ℓ = 0)
    (hI : ∑ ℓ, fDiv (p ℓ * Q i ℓ) (r ℓ) + ε * ∑ ℓ, |r ℓ - s ℓ| < 1)
    (hJ : ∑ ℓ, fDiv (p ℓ * Q j ℓ) (s ℓ) < 1)
    (W : ℕ → Matrix (Fin k) (Fin k) ℝ) (hW : ∀ n a b, W n a b = min 1 (Real.log n * Q a b / n))
    (P : ∀ n : ℕ, (Ed n → Bool) → (Fin n → Fin k) → ℝ) (P0 : ∀ n x τ, 0 ≤ P n x τ)
    (P1 : ∀ n x (F : Finset (Fin n → Fin k)), ∑ τ ∈ F, P n x τ ≤ 1)
    (hP : ∀ (n : ℕ) (x x' : Ed n → Bool) (d : ℕ), (univ.filter (fun e => x e ≠ x' e)).card ≤ d →
      ∀ τ, P n x τ ≤ Real.exp (d * ε) * P n x' τ) :
    Tendsto (fun n => ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool,
      lw p σ * ew (W n) σ x * P n x σ) atTop (𝓝 0) := by
  set I := ∑ ℓ, fDiv (p ℓ * Q i ℓ) (r ℓ) with hIdef
  set J := ∑ ℓ, fDiv (p ℓ * Q j ℓ) (s ℓ) with hJdef
  set D := ∑ ℓ, |r ℓ - s ℓ| with hDdef
  obtain ⟨η, η0, η1, ηI, ηJ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ I + ε * D + 3 * η ≤ 1 ∧
      J + 3 * η ≤ 1 := by
    refine ⟨min 1 (min ((1 - (I + ε * D)) / 3) ((1 - J) / 3)), ?_, min_le_left _ _, ?_, ?_⟩
    · exact lt_min one_pos (lt_min (by linarith) (by linarith))
    · have := (min_le_right (1:ℝ) _).trans (min_le_left ((1 - (I + ε * D)) / 3) ((1 - J) / 3))
      linarith
    · have := (min_le_right (1:ℝ) _).trans (min_le_right ((1 - (I + ε * D)) / 3) ((1 - J) / 3))
      linarith
  set Qs := ∑ a, ∑ b, Q a b with hQs'
  have Qs0 : 0 ≤ Qs := sum_nonneg fun a _ => sum_nonneg fun b _ => hQ0 a b
  have Qle : ∀ a b, Q a b ≤ Qs := fun a b =>
    (single_le_sum (fun b _ => hQ0 a b) (mem_univ b)).trans
      (single_le_sum (f := fun a => ∑ b, Q a b) (fun a _ => sum_nonneg fun b _ => hQ0 a b)
        (mem_univ a))
  set B1 : ℕ → ℝ := fun n => (n:ℝ) ^ (-(1/2) : ℝ) with hB1
  set B2 : ℕ → ℝ := fun n => 4 / (mS n * p j) with hB2
  set B3 : ℕ → ℝ := fun n => 8 / p j * (n:ℝ) ^ (-η) with hB3
  set B4 : ℕ → ℝ := fun n => 4 * Qs * (Real.log n)⁻¹ with hB4
  set B5 : ℕ → ℝ := fun n => 16 * Real.exp (ε * k) / p i * (n:ℝ) ^ (-η) with hB5
  have npow : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => (n:ℝ) ^ (-a)) atTop (𝓝 0) := fun a ha =>
    (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have mtop : Tendsto (fun n => (mS n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (mS_lower (1/2) (by norm_num) (by norm_num)) ?_
    exact (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have T2 : Tendsto B2 atTop (𝓝 0) := (mtop.atTop_mul_const hpj).const_div_atTop 4
  have T4 : Tendsto B4 atTop (𝓝 0) := by
    have := tendsto_logn.inv_tendsto_atTop.const_mul (4 * Qs)
    rwa [mul_zero] at this
  have T3 : Tendsto B3 atTop (𝓝 0) := by
    have := (npow η η0).const_mul (8 / p j)
    rwa [mul_zero] at this
  have T5 : Tendsto B5 atTop (𝓝 0) := by
    have := (npow η η0).const_mul (16 * Real.exp (ε * k) / p i)
    rwa [mul_zero] at this
  have total : Tendsto (fun n => B1 n + B2 n + B3 n + B4 n + B5 n) atTop (𝓝 0) := by
    have := ((((npow (1/2) (by norm_num)).add T2).add T3).add T4).add T5
    simpa only [add_zero] using this
  have lw0 : ∀ (n : ℕ) (σ : Fin n → Fin k), 0 ≤ lw p σ := fun n σ => prod_nonneg fun v _ => hp0 _
  have Wb : ∀ n a b, 0 ≤ W n a b ∧ W n a b ≤ 1 := by
    intro n a b
    rw [hW]
    refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    exact div_nonneg (mul_nonneg (Real.log_natCast_nonneg n) (hQ0 a b)) (Nat.cast_nonneg _)
  refine squeeze_zero' ?_ ?_ total
  · refine Eventually.of_forall fun n => sum_nonneg fun σ _ => sum_nonneg fun x _ => ?_
    refine mul_nonneg (mul_nonneg (lw0 n σ) ?_) (P0 _ _ _)
    exact prod_nonneg fun e _ => bw_nonneg
      (ep_mem (W n) (fun a b => (Wb n a b).1) (fun a b => (Wb n a b).2) σ e).1
      (ep_mem (W n) (fun a b => (Wb n a b).1) (fun a b => (Wb n a b).2) σ e).2 _
  filter_upwards [pif_lower p hp0 Q hQ0 i r r0 hr η η0 W hW,
    pif_lower p hp0 Q hQ0 j s s0 hs η η0 W hW, mS_le, mS_lower η η0 η1,
    tendsto_logn.eventually_ge_atTop (max 1 (2 * Qs)), eventually_gt_atTop 0]
    with n hi hj hm hml hl hn0
  have n0 : (0:ℝ) < n := by exact_mod_cast hn0
  have l1 : 1 ≤ Real.log n := (le_max_left _ _).trans hl
  have l2 : 2 * Qs ≤ Real.log n := (le_max_right _ _).trans hl
  have l0 : 0 < Real.log n := by linarith
  have mpos : (0:ℝ) < mS n := lt_of_lt_of_le (Real.rpow_pos_of_pos n0 _) hml
  have mposN : 0 < mS n := by exact_mod_cast mpos
  set Wm := Real.log n * Qs / n with hWmdef
  have hWm : ∀ a b, W n a b ≤ Wm := by
    intro a b
    rw [hW]
    refine (min_le_right _ _).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Qle a b) l0.le) n0.le
  have mW : (mS n : ℝ) * Wm ≤ Qs * (Real.log n)⁻¹ * (Real.log n)⁻¹ := by
    have h1 : (mS n : ℝ) * Wm ≤ (n / Real.log n ^ 3) * Wm :=
      mul_le_mul_of_nonneg_right hm.2 (div_nonneg (mul_nonneg l0.le Qs0) n0.le)
    refine h1.trans (le_of_eq ?_)
    rw [hWmdef]
    have := l0.ne'
    have := n0.ne'
    field_simp
  have linv : (Real.log n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ l1
  have linv0 : 0 ≤ (Real.log n)⁻¹ := inv_nonneg.2 l0.le
  have QL : Qs * (Real.log n)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ l0]
    linarith
  have small : (mS n : ℝ) * Wm ≤ 1 / 2 :=
    mW.trans ((mul_le_of_le_one_right (mul_nonneg Qs0 linv0) linv).trans QL)
  set rn : Fin k → ℕ := fun ℓ => ⌊r ℓ * Real.log n⌋₊ with hrn
  set sn : Fin k → ℕ := fun ℓ => ⌊s ℓ * Real.log n⌋₊ with hsn
  set Li := Real.exp (-(I + η) * Real.log n) with hLi
  set Lj := Real.exp (-(J + η) * Real.log n) with hLj
  set h := ∑ ℓ, Nat.dist (sn ℓ) (rn ℓ) with hh
  set C := Real.exp (h * ε) with hC
  set τ := (n:ℝ) ^ (3/4 : ℝ) with hτ
  have τ0 : 0 < τ := Real.rpow_pos_of_pos n0 _
  have fb := finite_bound (W n) (fun a b => by rw [hW, hW, hQs]) (fun a b => (Wb n a b).1)
    (fun a b => (Wb n a b).2) p hp0 hp1 Wm hWm (Tn n) (mS n) (card_compl_Tn n hm.1) mposN small
    i j hij hpi hpj rn sn τ τ0 Li Lj (Real.exp_pos _) (Real.exp_pos _)
    (fun N hN => ⟨(hi N hN).1, (hj N hN).1, (hi N hN).2.1, (hi N hN).2.2, (hj N hN).2.2⟩)
    (P n) (P0 n) (P1 n) C (Real.exp_pos _).le (fun x x' hc => hP n x x' h hc)
  refine fb.trans (add_le_add (add_le_add (add_le_add (add_le_add ?_ le_rfl) ?_) ?_) ?_)
  · have c1 : ((Tn n).card : ℝ) ≤ n := by
      have := card_le_univ (Tn n)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    refine (div_le_div_of_nonneg_right c1 (sq_nonneg τ)).trans (le_of_eq ?_)
    simp only [hB1, hτ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]
    conv_lhs => arg 1; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_sub n0]
    norm_num
  · have key : (n:ℝ) ^ η ≤ mS n * Lj := by
      have e : Lj = (n:ℝ) ^ (-(J + η)) := by
        rw [hLj, Real.rpow_def_of_pos n0, mul_comm]
      rw [e]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hml (Real.rpow_nonneg n0.le _))
      rw [← Real.rpow_add n0]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0) (by linarith)
    have nη : (0:ℝ) < (n:ℝ) ^ η := Real.rpow_pos_of_pos n0 _
    have e1 : 8 / (mS n * p j * Lj) = 8 / p j / (mS n * Lj) := by
      rw [div_div]
      ring_nf
    have e2 : B3 n = 8 / p j / (n:ℝ) ^ η := by
      simp only [hB3]
      rw [Real.rpow_neg n0.le, ← div_eq_mul_inv]
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (div_nonneg (by norm_num) hpj.le) nη key
  · have h1 : (mS n : ℝ) * Wm ≤ Qs * (Real.log n)⁻¹ :=
      mW.trans (mul_le_of_le_one_right (mul_nonneg Qs0 linv0) linv)
    simp only [hB4]
    linarith
  · have hbound : (h:ℝ) ≤ D * Real.log n + k := by
      have each : ∀ ℓ, (Nat.dist (sn ℓ) (rn ℓ) : ℝ) ≤ |r ℓ - s ℓ| * Real.log n + 1 := by
        intro ℓ
        refine (dist_floor_le _ _ (mul_nonneg (s0 ℓ) l0.le) (mul_nonneg (r0 ℓ) l0.le)).trans
          (le_of_eq ?_)
        rw [← sub_mul, abs_mul, abs_of_pos l0]
      rw [hh, Nat.cast_sum]
      refine (sum_le_sum fun ℓ _ => each ℓ).trans (le_of_eq ?_)
      rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    have hCb : C ≤ Real.exp (ε * k) * (n:ℝ) ^ (ε * D) := by
      rw [hC, Real.rpow_def_of_pos n0, ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right hbound hε.le
      linarith
    have key : (n:ℝ) ^ (ε * D) * (n:ℝ) ^ η ≤ mS n * Li := by
      have e : Li = (n:ℝ) ^ (-(I + η)) := by
        rw [hLi, Real.rpow_def_of_pos n0, mul_comm]
      rw [e]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hml (Real.rpow_nonneg n0.le _))
      rw [← Real.rpow_add n0, ← Real.rpow_add n0]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0) (by linarith)
    have nη : (0:ℝ) < (n:ℝ) ^ η := Real.rpow_pos_of_pos n0 _
    have Li0 : 0 < Li := Real.exp_pos _
    have e2 : B5 n = 16 * Real.exp (ε * k) / p i / (n:ℝ) ^ η := by
      simp only [hB5]
      rw [Real.rpow_neg n0.le, ← div_eq_mul_inv]
    rw [e2, div_le_iff₀ (mul_pos (mul_pos mpos hpi) Li0), div_div, div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos hpi nη)]
    have a := mul_le_mul_of_nonneg_right hCb nη.le
    have b := mul_le_mul_of_nonneg_left key (Real.exp_pos (ε * k)).le
    have c : C * (n:ℝ) ^ η ≤ Real.exp (ε * k) * (mS n * Li) := by
      refine a.trans (le_trans (le_of_eq ?_) b)
      ring
    have d := mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ 16 * p i by positivity)
    linear_combination d

end PrivBayesTest.Dev.T17
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! From `d_ε(i → j) < 1` to a pair `(r, s)` of optimisers (Corollary C.3). -/

namespace PrivBayesTest.Dev.T17

open Finset PrivBayesTest.Supplement
open scoped ENNReal

variable {k : ℕ}

lemma fDiv_continuous (t : ℝ) : Continuous (fDiv t) := by
  unfold fDiv
  by_cases ht : t = 0
  · subst ht
    simp only [div_zero, Real.log_zero, mul_zero, zero_sub, add_zero]
    exact continuous_neg
  · have e : (fun x => x * Real.log (x / t) - x + t)
        = fun x => t * ((x / t) * Real.log (x / t)) - x + t := by
      funext x
      rw [← mul_assoc, mul_div_cancel₀ x ht]
    rw [e]
    exact ((continuous_const.mul (Real.continuous_mul_log.comp
      (continuous_id.div_const t))).sub continuous_id).add continuous_const

lemma fDiv_nonneg (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (h : t = 0 → x = 0) : 0 ≤ fDiv t x := by
  unfold fDiv
  rcases eq_or_lt_of_le ht with ht' | ht'
  · simp [h ht'.symm, ← ht']
  rcases eq_or_lt_of_le hx with hx' | hx'
  · simp [← hx', ht]
  have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hx' ht')) hx
  have e : x * (1 - (x / t)⁻¹) = x - t := by
    rw [inv_div]
    have := hx'.ne'
    field_simp
  linarith

lemma fDiv_coercive (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (h : t = 0 → x = 0) :
    x - 2 * t ≤ fDiv t x := by
  unfold fDiv
  rcases eq_or_lt_of_le ht with ht' | ht'
  · simp [h ht'.symm, ← ht']
  rcases eq_or_lt_of_le hx with hx' | hx'
  · simp [← hx']
    linarith
  have e1 : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  have := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos hx' (mul_pos ht' e1))) hx
  have e : x * (1 - (x / (t * Real.exp 1))⁻¹) = x - t * Real.exp 1 := by
    rw [inv_div]
    have := hx'.ne'
    field_simp
  have el : Real.log (x / (t * Real.exp 1)) = Real.log (x / t) - 1 := by
    rw [← div_div, Real.log_div (div_pos hx' ht').ne' e1.ne', Real.log_exp]
  rw [e, el] at this
  have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have := mul_le_mul_of_nonneg_left e3 ht
  linarith

lemma fDiv_convex (t : ℝ) (ht : 0 ≤ t) : ConvexOn ℝ (Set.Ici 0) (fDiv t) := by
  rcases eq_or_lt_of_le ht with ht' | ht'
  · have e : fDiv t = fun x => -x := by
      funext x
      simp [fDiv, ← ht']
    rw [e]
    exact (concaveOn_id (convex_Ici (0:ℝ))).neg
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0:ℝ) ≤ x / t := div_nonneg hx ht'.le
  have hy' : (0:ℝ) ≤ y / t := div_nonneg hy ht'.le
  have key := Real.convexOn_mul_log.2 hx' hy' ha hb hab
  have e : ∀ z, fDiv t z = t * ((z / t) * Real.log (z / t)) - z + t := by
    intro z
    unfold fDiv
    rw [← mul_assoc, mul_div_cancel₀ z ht'.ne']
  simp only [smul_eq_mul] at key ⊢
  rw [e, e, e]
  have e2 : (a * x + b * y) / t = a * (x / t) + b * (y / t) := by ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left key ht'.le
  have et : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
  linear_combination this - et

def Zset (θ θ' : Fin k → ℝ) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  {z | (∀ ℓ, 0 ≤ z.1 ℓ ∧ (θ ℓ = 0 → z.1 ℓ = 0)) ∧ (∀ ℓ, 0 ≤ z.2 ℓ ∧ (θ' ℓ = 0 → z.2 ℓ = 0))}

noncomputable def Dsum (θ r : Fin k → ℝ) : ℝ := ∑ ℓ, fDiv (θ ℓ) (r ℓ)

lemma measDiv_eq (θ r : Fin k → ℝ) (hθ : ∀ ℓ, 0 ≤ θ ℓ)
    (h : ∀ ℓ, 0 ≤ r ℓ ∧ (θ ℓ = 0 → r ℓ = 0)) :
    measDiv θ r = ENNReal.ofReal (Dsum θ r) := by
  unfold measDiv Dsum
  rw [ENNReal.ofReal_sum_of_nonneg fun ℓ _ => fDiv_nonneg _ _ (hθ ℓ) (h ℓ).1 (h ℓ).2]
  refine sum_congr rfl fun ℓ _ => ?_
  unfold poisDiv
  split_ifs with h1 h2
  · rfl
  · have t0 : θ ℓ = 0 := le_antisymm (not_lt.1 h1) (hθ ℓ)
    simp [fDiv, t0, h2]
  · have t0 : θ ℓ = 0 := le_antisymm (not_lt.1 h1) (hθ ℓ)
    exact absurd ((h ℓ).2 t0) h2

lemma measDiv_top (θ r : Fin k → ℝ) (hθ : ∀ ℓ, 0 ≤ θ ℓ) (hr : 0 ≤ r)
    (h : ¬ ∀ ℓ, 0 ≤ r ℓ ∧ (θ ℓ = 0 → r ℓ = 0)) : measDiv θ r = ⊤ := by
  rw [not_forall] at h
  obtain ⟨ℓ, hℓ⟩ := h
  rw [not_and, Classical.not_imp] at hℓ
  obtain ⟨t0, r0⟩ := hℓ (hr ℓ)
  unfold measDiv
  refine ENNReal.sum_eq_top.2 ⟨ℓ, mem_univ _, ?_⟩
  unfold poisDiv
  rw [if_neg (by rw [t0]; exact lt_irrefl _), if_neg r0]

lemma optimisers (θ θ' : Fin k → ℝ) (hθ : ∀ ℓ, 0 ≤ θ ℓ) (hθ' : ∀ ℓ, 0 ≤ θ' ℓ) (ε : ℝ)
    (hε : 0 < ε) (hd : privCH (fun α => α) θ θ' ε < 1) :
    ∃ r s : Fin k → ℝ, (∀ ℓ, 0 ≤ r ℓ) ∧ (∀ ℓ, 0 ≤ s ℓ) ∧ (∀ ℓ, θ ℓ = 0 → r ℓ = 0) ∧
      (∀ ℓ, θ' ℓ = 0 → s ℓ = 0) ∧ Dsum θ r + ε * ∑ ℓ, |r ℓ - s ℓ| < 1 ∧ Dsum θ' s < 1 := by
  set Z := Zset θ θ' with hZ
  set A : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun z => Dsum θ z.1 with hA
  set B : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun z => Dsum θ' z.2 with hB
  set Wf : (Fin k → ℝ) × (Fin k → ℝ) → ℝ := fun z => ∑ ℓ, |z.1 ℓ - z.2 ℓ| with hWf
  have A0 : ∀ z ∈ Z, 0 ≤ A z := fun z hz =>
    sum_nonneg fun ℓ _ => fDiv_nonneg _ _ (hθ ℓ) (hz.1 ℓ).1 (hz.1 ℓ).2
  have B0 : ∀ z ∈ Z, 0 ≤ B z := fun z hz =>
    sum_nonneg fun ℓ _ => fDiv_nonneg _ _ (hθ' ℓ) (hz.2 ℓ).1 (hz.2 ℓ).2
  have W0 : ∀ z ∈ Z, 0 ≤ Wf z := fun z _ => sum_nonneg fun ℓ _ => abs_nonneg _
  have Zc : Convex ℝ Z := by
    intro x hx y hy a b ha hb _
    refine ⟨fun ℓ => ⟨?_, fun h => ?_⟩, fun ℓ => ⟨?_, fun h => ?_⟩⟩
    · exact add_nonneg (mul_nonneg ha (hx.1 ℓ).1) (mul_nonneg hb (hy.1 ℓ).1)
    · change a * x.1 ℓ + b * y.1 ℓ = 0
      rw [(hx.1 ℓ).2 h, (hy.1 ℓ).2 h, mul_zero, mul_zero, add_zero]
    · exact add_nonneg (mul_nonneg ha (hx.2 ℓ).1) (mul_nonneg hb (hy.2 ℓ).1)
    · change a * x.2 ℓ + b * y.2 ℓ = 0
      rw [(hx.2 ℓ).2 h, (hy.2 ℓ).2 h, mul_zero, mul_zero, add_zero]
  have Zne : Z.Nonempty := ⟨(0, 0), fun _ => ⟨le_rfl, fun _ => rfl⟩, fun _ => ⟨le_rfl, fun _ => rfl⟩⟩
  have Ac : ConvexOn ℝ Z A := by
    refine ⟨Zc, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [hA, Dsum, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun ℓ _ =>
      (fDiv_convex _ (hθ ℓ)).2 (hx.1 ℓ).1 (hy.1 ℓ).1 ha hb hab
  have Bc : ConvexOn ℝ Z B := by
    refine ⟨Zc, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [hB, Dsum, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun ℓ _ =>
      (fDiv_convex _ (hθ' ℓ)).2 (hx.2 ℓ).1 (hy.2 ℓ).1 ha hb hab
  have Wc : ConvexOn ℝ Z Wf := by
    refine ⟨Zc, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [hWf, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ℓ _ => ?_
    have e : (a • x + b • y).1 ℓ - (a • x + b • y).2 ℓ
        = a * (x.1 ℓ - x.2 ℓ) + b * (y.1 ℓ - y.2 ℓ) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have c1 : ∀ ℓ, Continuous fun z : (Fin k → ℝ) × (Fin k → ℝ) => z.1 ℓ := fun ℓ =>
    (continuous_apply ℓ).comp continuous_fst
  have c2 : ∀ ℓ, Continuous fun z : (Fin k → ℝ) × (Fin k → ℝ) => z.2 ℓ := fun ℓ =>
    (continuous_apply ℓ).comp continuous_snd
  have Acont : Continuous A :=
    continuous_finsetSum _ fun ℓ _ => (fDiv_continuous _).comp (c1 ℓ)
  have Bcont : Continuous B :=
    continuous_finsetSum _ fun ℓ _ => (fDiv_continuous _).comp (c2 ℓ)
  have Wcont : Continuous Wf :=
    continuous_finsetSum _ fun ℓ _ => ((c1 ℓ).sub (c2 ℓ)).abs
  have Zcl : IsClosed Z := by
    have part : ∀ (f : (Fin k → ℝ) × (Fin k → ℝ) → ℝ), Continuous f → ∀ t : ℝ,
        IsClosed {z | 0 ≤ f z ∧ (t = 0 → f z = 0)} := by
      intro f hf t
      refine (isClosed_le continuous_const hf).inter ?_
      by_cases ht : t = 0
      · simp only [ht, true_implies]
        exact isClosed_eq hf continuous_const
      · have : {z : (Fin k → ℝ) × (Fin k → ℝ) | t = 0 → f z = 0} = Set.univ := by
          ext
          simp [ht]
        change IsClosed {z : (Fin k → ℝ) × (Fin k → ℝ) | t = 0 → f z = 0}
        rw [this]
        exact isClosed_univ
    have e : Z = (⋂ ℓ, {z | 0 ≤ z.1 ℓ ∧ (θ ℓ = 0 → z.1 ℓ = 0)}) ∩
        (⋂ ℓ, {z | 0 ≤ z.2 ℓ ∧ (θ' ℓ = 0 → z.2 ℓ = 0)}) := by
      ext z
      simp [hZ, Zset]
    rw [e]
    exact (isClosed_iInter fun ℓ => part _ (c1 ℓ) _).inter
      (isClosed_iInter fun ℓ => part _ (c2 ℓ) _)
  have cpt : ∀ t : ℝ, IsCompact {z ∈ Z | ∀ α ∈ Set.Icc (0 : ℝ) 1,
      saddleObj id ε A B Wf α z ≤ t} := by
    intro t
    set box : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
      (Set.univ.pi fun ℓ => Set.Icc 0 (t + 2 * θ ℓ)) ×ˢ
      (Set.univ.pi fun ℓ => Set.Icc 0 (t + 2 * θ' ℓ)) with hbox
    have boxc : IsCompact box :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have cl : IsClosed {z ∈ Z | ∀ α ∈ Set.Icc (0 : ℝ) 1, saddleObj id ε A B Wf α z ≤ t} := by
      have e : {z ∈ Z | ∀ α ∈ Set.Icc (0 : ℝ) 1, saddleObj id ε A B Wf α z ≤ t}
          = Z ∩ ⋂ α ∈ Set.Icc (0:ℝ) 1, {z | saddleObj id ε A B Wf α z ≤ t} := by
        ext z
        simp
      rw [e]
      refine Zcl.inter (isClosed_biInter fun α _ => isClosed_le ?_ continuous_const)
      unfold saddleObj
      exact ((continuous_const.mul Acont).add (continuous_const.mul Bcont)).add
        (continuous_const.mul Wcont)
    refine boxc.of_isClosed_subset cl ?_
    rintro z ⟨hz, h⟩
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    simp only [saddleObj, id, one_mul, sub_self, zero_mul, add_zero, zero_add, sub_zero] at h1 h0
    have Ab : A z ≤ t := by
      have := mul_nonneg hε.le (W0 z hz)
      linarith
    have coer : ∀ (φ x : Fin k → ℝ), (∀ ℓ, 0 ≤ φ ℓ) → (∀ ℓ, 0 ≤ x ℓ ∧ (φ ℓ = 0 → x ℓ = 0)) →
        Dsum φ x ≤ t → ∀ ℓ, x ℓ ∈ Set.Icc 0 (t + 2 * φ ℓ) := by
      intro φ x hφ hx hD ℓ
      refine ⟨(hx ℓ).1, ?_⟩
      have a := fDiv_coercive _ _ (hφ ℓ) (hx ℓ).1 (hx ℓ).2
      have b : fDiv (φ ℓ) (x ℓ) ≤ Dsum φ x := single_le_sum
        (f := fun ℓ => fDiv (φ ℓ) (x ℓ))
        (fun m _ => fDiv_nonneg _ _ (hφ m) (hx m).1 (hx m).2) (mem_univ ℓ)
      linarith
    exact ⟨fun ℓ _ => coer θ z.1 hθ hz.1 Ab ℓ, fun ℓ _ => coer θ' z.2 hθ' hz.2 h0 ℓ⟩
  have C1 := (PrivBayesTest.lemma_C_1 ε hε id (Or.inr rfl) Z Zc Zne A B Wf A0 B0 W0 Ac Bc Wc
    (Acont.continuousOn.lowerSemicontinuousOn) (Bcont.continuousOn.lowerSemicontinuousOn)
    (Wcont.continuousOn.lowerSemicontinuousOn) cpt).1
  obtain ⟨α₀, hα₀, z₀, hz₀, hmin, hmax⟩ := C1
  set V := saddleObj id ε A B Wf α₀ z₀ with hV
  set d := (privCH (fun α => α) θ θ' ε).toReal with hdd
  have dtop : privCH (fun α => α) θ θ' ε ≠ ⊤ := (hd.trans ENNReal.one_lt_top).ne
  have d1 : d < 1 := by
    have := (ENNReal.toReal_lt_toReal dtop ENNReal.one_ne_top).2 hd
    simpa using this
  have d0 : 0 ≤ d := ENNReal.toReal_nonneg
  -- every `α ∈ (0,1)` has near-optimal points of `Z`
  have near : ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ η > 0, ∃ z ∈ Z, saddleObj id ε A B Wf α z < d + η := by
    intro α hα η hη
    have le1 : (⨅ (r : Fin k → ℝ) (_ : 0 ≤ r) (s : Fin k → ℝ) (_ : 0 ≤ s),
        ENNReal.ofReal α * measDiv θ r + ENNReal.ofReal (1 - α) * measDiv θ' s +
          ENNReal.ofReal (α * ε * ∑ ℓ, |r ℓ - s ℓ|)) ≤ privCH (fun α => α) θ θ' ε := by
      unfold privCH
      exact le_iSup₂ (f := fun α (_ : α ∈ Set.Ioo (0:ℝ) 1) =>
        ⨅ (r : Fin k → ℝ) (_ : 0 ≤ r) (s : Fin k → ℝ) (_ : 0 ≤ s),
          ENNReal.ofReal α * measDiv θ r + ENNReal.ofReal (1 - α) * measDiv θ' s +
            ENNReal.ofReal (α * ε * ∑ ℓ, |r ℓ - s ℓ|)) α hα
    have lt : privCH (fun α => α) θ θ' ε < ENNReal.ofReal (d + η) := by
      rw [← ENNReal.ofReal_toReal dtop, ← hdd]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    have := le1.trans_lt lt
    simp only [iInf_lt_iff] at this
    obtain ⟨r, hr, s, hs, h⟩ := this
    have hr' : ∀ ℓ, 0 ≤ r ℓ ∧ (θ ℓ = 0 → r ℓ = 0) := by
      by_contra hc
      rw [measDiv_top θ r hθ hr hc, ENNReal.mul_top (ENNReal.ofReal_pos.2 hα.1).ne',
        top_add, top_add] at h
      exact not_top_lt h
    have hs' : ∀ ℓ, 0 ≤ s ℓ ∧ (θ' ℓ = 0 → s ℓ = 0) := by
      by_contra hc
      rw [measDiv_top θ' s hθ' hs hc,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 (sub_pos.2 hα.2)).ne', add_top, top_add] at h
      exact not_top_lt h
    have hz : (r, s) ∈ Z := ⟨hr', hs'⟩
    refine ⟨(r, s), hz, ?_⟩
    have a := A0 _ hz
    have b := B0 _ hz
    have w := W0 _ hz
    have α0 : 0 ≤ α := hα.1.le
    have α1 : 0 ≤ 1 - α := sub_nonneg.2 hα.2.le
    have t3 : 0 ≤ α * ε * Wf (r, s) := mul_nonneg (mul_nonneg α0 hε.le) w
    have e : ENNReal.ofReal α * measDiv θ r + ENNReal.ofReal (1 - α) * measDiv θ' s +
          ENNReal.ofReal (α * ε * ∑ ℓ, |r ℓ - s ℓ|)
        = ENNReal.ofReal (saddleObj id ε A B Wf α (r, s)) := by
      rw [measDiv_eq θ r hθ hr', measDiv_eq θ' s hθ' hs', ← ENNReal.ofReal_mul α0,
        ← ENNReal.ofReal_mul α1, ← ENNReal.ofReal_add (mul_nonneg α0 a) (mul_nonneg α1 b),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg α0 a) (mul_nonneg α1 b)) t3]
      rfl
    rw [e] at h
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h
  have gle : ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ c : ℝ, (∀ z ∈ Z, c ≤ saddleObj id ε A B Wf α z) → c ≤ d := by
    intro α hα c hc
    refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨z, hz, h⟩ := near α hα η hη
    exact (hc z hz).trans_lt h
  have Vd : V ≤ d := by
    by_cases h0 : α₀ = 0
    · have hz : (0, θ') ∈ Z := ⟨fun _ => ⟨le_rfl, fun _ => rfl⟩, fun ℓ => ⟨hθ' ℓ, fun h => h⟩⟩
      have := hmin _ hz
      have Bz : B (0, θ') = 0 := by
        refine sum_eq_zero fun ℓ _ => ?_
        change fDiv (θ' ℓ) (θ' ℓ) = 0
        unfold fDiv
        rcases eq_or_ne (θ' ℓ) 0 with h | h
        · simp [h]
        · rw [div_self h]
          simp
      refine this.trans ?_
      simp only [saddleObj, h0, id, zero_mul, zero_add, sub_zero, one_mul, add_zero, Bz]
      exact d0
    have αpos : 0 < α₀ := lt_of_le_of_ne hα₀.1 (Ne.symm h0)
    by_cases h1 : α₀ = 1
    · -- the minimum at the endpoint is controlled from the interior
      have key : ∀ α ∈ Set.Ioo (0:ℝ) 1, α * V ≤ d := by
        intro α hα
        refine gle α hα _ fun z hz => ?_
        have h : V ≤ saddleObj id ε A B Wf α₀ z := hmin z hz
        simp only [saddleObj, h1, id, one_mul, sub_self, zero_mul, add_zero] at h
        have e : saddleObj id ε A B Wf α z = α * (A z + ε * Wf z) + (1 - α) * B z := by
          simp only [saddleObj, id]
          ring
        rw [e]
        have a := mul_le_mul_of_nonneg_left h hα.1.le
        have b := mul_nonneg (sub_nonneg.2 hα.2.le) (B0 z hz)
        linarith
      by_contra hc
      rw [not_le] at hc
      have Vpos : 0 < V := d0.trans_lt hc
      have q : d / V < 1 := (div_lt_one Vpos).2 hc
      have qq : 0 ≤ d / V := div_nonneg d0 Vpos.le
      have := key ((d / V + 1) / 2) ⟨by linarith, by linarith⟩
      have e : (d / V + 1) / 2 * V = (d + V) / 2 := by
        have := Vpos.ne'
        field_simp
      linarith
    exact gle α₀ ⟨αpos, lt_of_le_of_ne hα₀.2 h1⟩ V hmin
  have M1 := hmax 1 ⟨zero_le_one, le_rfl⟩
  have M0 := hmax 0 ⟨le_rfl, zero_le_one⟩
  simp only [saddleObj, id, one_mul, sub_self, zero_mul, add_zero, zero_add, sub_zero] at M1 M0
  exact ⟨z₀.1, z₀.2, fun ℓ => (hz₀.1 ℓ).1, fun ℓ => (hz₀.2 ℓ).1, fun ℓ => (hz₀.1 ℓ).2,
    fun ℓ => (hz₀.2 ℓ).2, (M1.trans Vd).trans_lt d1, (M0.trans Vd).trans_lt d1⟩

end PrivBayesTest.Dev.T17
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology

namespace PrivBayesTest.Dev.T17

open Finset MeasureTheory PrivBayesTest.Supplement

variable {n k : ℕ}

/-- Group privacy for edge-DP labelling algorithms, from Lemma B.1. -/
lemma group_privacy (ε : ℝ) (hε : 0 < ε) (A : SimpleGraph (Fin n) → PMF (Fin n → Fin k))
    (hA : IsEdgeDP ε A) (x x' : Ed n → Bool) (d : ℕ)
    (hd : (univ.filter (fun e => x e ≠ x' e)).card ≤ d) (τ : Fin n → Fin k) :
    ((A (graph x)) τ).toReal ≤ Real.exp (d * ε) * ((A (graph x')) τ).toReal := by
  set M := Fintype.card (Ed n) with hM
  set e : Ed n ≃ Fin M := Fintype.equivFin (Ed n) with he
  set A' : (Fin M → Bool) → Measure (Fin n → Fin k) :=
    fun z => (A (graph (fun d => z (e d)))).toMeasure with hA'
  have : ∀ z, IsFiniteMeasure (A' z) := fun z => by
    simp only [hA']
    infer_instance
  have dp : PrivLearn.Generic.IsDP A' ε := by
    intro z z' hz S hS
    obtain ⟨m, hm, hrest⟩ := hz
    simp only [hA']
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS]
    refine hA _ _ ?_ S
    refine ⟨(e.symm m).1, ?_⟩
    ext c
    rw [Set.mem_symmDiff, Set.mem_singleton_iff]
    by_cases hc : c.IsDiag
    · constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd hc (SimpleGraph.not_isDiag_of_mem_edgeSet _ h)
        · exact absurd hc (SimpleGraph.not_isDiag_of_mem_edgeSet _ h)
      · intro h
        exact absurd (h ▸ hc) (e.symm m).2
    have h1 := graph_edge (fun d => z (e d)) ⟨c, hc⟩
    have h2 := graph_edge (fun d => z' (e d)) ⟨c, hc⟩
    change c ∈ _ ↔ _ at h1
    change c ∈ _ ↔ _ at h2
    rw [h1, h2]
    have iff : c = (e.symm m).1 ↔ e ⟨c, hc⟩ = m := by
      constructor
      · intro h
        have : (⟨c, hc⟩ : Ed n) = e.symm m := Subtype.ext h
        rw [this, e.apply_symm_apply]
      · intro h
        rw [← h, e.symm_apply_apply]
    rw [iff]
    constructor
    · intro h
      by_contra hne
      have := hrest _ hne
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact b (this ▸ a)
      · exact b (this.symm ▸ a)
    · intro h
      rw [h]
      revert hm
      cases z m <;> cases z' m <;> simp
  have ncard : {i : Fin M | x (e.symm i) ≠ x' (e.symm i)}.ncard ≤ d := by
    refine le_trans ?_ hd
    have : {i : Fin M | x (e.symm i) ≠ x' (e.symm i)}
        = e '' (univ.filter (fun a => x a ≠ x' a) : Set (Ed n)) := by
      ext i
      rw [e.image_eq_preimage_symm]
      simp
    rw [this, Set.ncard_image_of_injective _ e.injective, Set.ncard_coe_finset]
  have gp := (PrivBayesTest.lemma_B_1 A' ε hε dp d (fun i => x (e.symm i))
    (fun i => x' (e.symm i)) ncard).1 {τ} (measurableSet_singleton _)
  simp only [hA', Equiv.symm_apply_apply] at gp
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at gp
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) gp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

lemma sum_pmf_le_one {α : Type*} (μ : PMF α) (F : Finset α) : ∑ a ∈ F, (μ a).toReal ≤ 1 := by
  rw [← ENNReal.toReal_sum fun a _ => μ.apply_ne_top a]
  have : ∑ a ∈ F, μ a ≤ 1 := by
    rw [← μ.tsum_coe]
    exact ENNReal.sum_le_tsum F
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top this

/-- The algorithm followed by a relabelling of the communities. -/
noncomputable def relabel (A : SimpleGraph (Fin n) → PMF (Fin n → Fin k))
    (π : Equiv.Perm (Fin k)) : SimpleGraph (Fin n) → PMF (Fin n → Fin k) :=
  fun G => (A G).map (fun τ v => π.symm (τ v))

lemma relabel_dp (ε : ℝ) (A : SimpleGraph (Fin n) → PMF (Fin n → Fin k))
    (hA : IsEdgeDP ε A) (π : Equiv.Perm (Fin k)) : IsEdgeDP ε (relabel A π) := by
  intro G G' h S
  unfold relabel
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact hA G G' h _

lemma relabel_apply (A : SimpleGraph (Fin n) → PMF (Fin n → Fin k))
    (π : Equiv.Perm (Fin k)) (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) :
    (relabel A π G) σ = (A G) (fun v => π (σ v)) := by
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton (A G)]
  unfold relabel
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  exact forall_congr' fun v => π.symm_apply_eq

lemma recovers_le (A : SimpleGraph (Fin n) → PMF (Fin n → Fin k)) (G : SimpleGraph (Fin n))
    (σ : Fin n → Fin k) :
    ((A G).toOuterMeasure (recovers σ)).toReal
      ≤ ∑ π : Equiv.Perm (Fin k), ((relabel A π G) σ).toReal := by
  have e : recovers σ = ⋃ π : Equiv.Perm (Fin k), {fun v => π (σ v)} := by
    ext τ
    simp only [recovers, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_singleton_iff, funext_iff]
  have h : (A G).toOuterMeasure (recovers σ) ≤ ∑ π : Equiv.Perm (Fin k), (relabel A π G) σ := by
    rw [e]
    refine (measure_iUnion_fintype_le _ _).trans (le_of_eq (sum_congr rfl fun π _ => ?_))
    rw [PMF.toOuterMeasure_apply_singleton, relabel_apply]
  have fin : ∑ π : Equiv.Perm (Fin k), (relabel A π G) σ ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun π _ => PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_sum fun π _ => PMF.apply_ne_top _ _]
  exact ENNReal.toReal_mono fin h

end PrivBayesTest.Dev.T17

namespace PrivBayesTest

namespace Supplement

open PrivBayesTest.Dev.T17 Finset

theorem chk_theorem_1_7 {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1)
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQsymm : Q.IsSymm) (hQ0 : ∀ a b, 0 ≤ Q a b)
    (ε : ℝ) (hε : 0 < ε) (i j : Fin k) (hij : i ≠ j) (hpi : 0 < p i) (hpj : 0 < p j)
    (hd : dEps p Q ε i j < 1)
    (A : ∀ n : ℕ, SimpleGraph (Fin n) → PMF (Fin n → Fin k)) (hA : ∀ n, IsEdgeDP ε (A n)) :
    Tendsto (fun n => exactRecoveryProb p (logRegime Q n) (A n)) atTop (𝓝 0) := by
  classical
  have hQs : ∀ a b, Q a b = Q b a := fun a b => hQsymm.apply b a
  have prof : ∀ a ℓ, profile p Q a ℓ = p ℓ * Q a ℓ := fun a ℓ => by
    unfold profile
    rw [hQs]
  have prof0 : ∀ a ℓ, 0 ≤ profile p Q a ℓ := fun a ℓ => mul_nonneg (hp0 ℓ) (hQ0 _ _)
  obtain ⟨r, s, r0, s0, hr, hs, hI, hJ⟩ :=
    optimisers (profile p Q i) (profile p Q j) (prof0 i) (prof0 j) ε hε hd
  have Di : Dsum (profile p Q i) r = ∑ ℓ, fDiv (p ℓ * Q i ℓ) (r ℓ) :=
    sum_congr rfl fun ℓ _ => by rw [prof]
  have Dj : Dsum (profile p Q j) s = ∑ ℓ, fDiv (p ℓ * Q j ℓ) (s ℓ) :=
    sum_congr rfl fun ℓ _ => by rw [prof]
  rw [Di] at hI
  rw [Dj] at hJ
  have Wsym : ∀ n a b, logRegime Q n a b = logRegime Q n b a := fun n a b => by
    unfold logRegime
    rw [hQs]
  have W0 : ∀ n a b, 0 ≤ logRegime Q n a b := fun n a b =>
    le_min zero_le_one
      (div_nonneg (mul_nonneg (Real.log_natCast_nonneg n) (hQ0 a b)) (Nat.cast_nonneg _))
  have W1 : ∀ n a b, logRegime Q n a b ≤ 1 := fun n a b => min_le_left _ _
  have lw0 : ∀ (n : ℕ) (σ : Fin n → Fin k), 0 ≤ lw p σ := fun n σ =>
    prod_nonneg fun v _ => hp0 _
  have ew0 : ∀ (n : ℕ) (σ : Fin n → Fin k) (x : Ed n → Bool), 0 ≤ ew (logRegime Q n) σ x :=
    fun n σ x => prod_nonneg fun e _ => bw_nonneg (ep_mem _ (W0 n) (W1 n) σ e).1
      (ep_mem _ (W0 n) (W1 n) σ e).2 _
  -- the success probability for each fixed relabelling tends to zero
  have each : ∀ π : Equiv.Perm (Fin k), Tendsto (fun n => ∑ σ : Fin n → Fin k,
      ∑ x : Ed n → Bool, lw p σ * ew (logRegime Q n) σ x *
        ((relabel (A n) π (graph x)) σ).toReal) atTop (𝓝 0) := by
    intro π
    refine core p hp0 hp1 Q hQs hQ0 ε hε i j hij hpi hpj r s r0 s0
      (fun ℓ h => hr ℓ (by rw [prof]; exact h)) (fun ℓ h => hs ℓ (by rw [prof]; exact h)) hI hJ
      (logRegime Q) (fun _ _ _ => rfl)
      (fun n x τ => ((relabel (A n) π (graph x)) τ).toReal)
      (fun _ _ _ => ENNReal.toReal_nonneg) (fun _ _ F => sum_pmf_le_one _ F)
      (fun n x x' d h τ => group_privacy ε hε _ (relabel_dp ε (A n) (hA n) π) x x' d h τ)
  have total := tendsto_finsetSum (univ : Finset (Equiv.Perm (Fin k))) fun π _ => each π
  rw [sum_const_zero] at total
  have eq : ∀ n, exactRecoveryProb p (logRegime Q n) (A n)
      = ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool, lw p σ * ew (logRegime Q n) σ x *
          ((A n (graph x)).toOuterMeasure (recovers σ)).toReal := by
    intro n
    unfold exactRecoveryProb
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_graph]
    exact sum_congr rfl fun x _ => by rw [sbm_eq p _ (Wsym n)]
  refine squeeze_zero (fun n => ?_) (fun n => ?_) total
  · rw [eq]
    exact sum_nonneg fun σ _ => sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (lw0 n σ) (ew0 n σ x)) ENNReal.toReal_nonneg
  · rw [eq]
    have swap : ∑ π : Equiv.Perm (Fin k), ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool,
          lw p σ * ew (logRegime Q n) σ x * ((relabel (A n) π (graph x)) σ).toReal
        = ∑ σ : Fin n → Fin k, ∑ x : Ed n → Bool, lw p σ * ew (logRegime Q n) σ x *
            ∑ π : Equiv.Perm (Fin k), ((relabel (A n) π (graph x)) σ).toReal := by
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    rw [swap]
    exact sum_le_sum fun σ _ => sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (recovers_le (A n) (graph x) σ)
        (mul_nonneg (lw0 n σ) (ew0 n σ x))

end Supplement

end PrivBayesTest

end

theorem solution : type_of% @PrivBayesTest.Supplement.chk_theorem_1_7 := @PrivBayesTest.Supplement.chk_theorem_1_7
