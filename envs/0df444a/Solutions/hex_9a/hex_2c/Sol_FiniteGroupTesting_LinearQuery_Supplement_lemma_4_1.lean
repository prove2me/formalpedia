-- Prove2me | solution 1 for FiniteGroupTesting.LinearQuery.Supplement.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:45:55.422677+00:00
-- url     : https://prove2.me/submissions/8499dd5f-0fbf-437a-9bea-66f4c53143e2

import Definitions.hex_ab.hex_06.Def_FiniteGroupTesting_LinearQuery_Supplement_UpperTester

set_option autoImplicit false

open FiniteGroupTesting.LinearQuery FiniteGroupTesting.LinearQuery.Supplement

namespace P2M_9a2cfbbc

section Comb

variable {G : Type} [Group G] [DecidableEq G]

/-- Number of pairs `i < j` with equal entries. -/
def coll : List G → ℕ
  | [] => 0
  | a :: L => L.count a + coll L

lemma length_le_card_add_coll (L : List G) : L.length ≤ L.toFinset.card + coll L := by
  induction L with
  | nil => simp [coll]
  | cons a L ih =>
    simp only [List.length_cons, List.toFinset_cons, coll]
    by_cases ha : a ∈ L
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
      have := List.count_pos_iff.mpr ha
      omega
    · rw [Finset.card_insert_of_notMem (by simpa using ha)]
      omega

lemma coll_map_inj (f : G → G) (hf : Function.Injective f) (L : List G) :
    coll (L.map f) = coll L := by
  induction L with
  | nil => simp [coll]
  | cons a L ih => simp [coll, ih, List.count_map_of_injective _ _ hf]

variable {k : ℕ}

lemma walk_nil (u : Signed k → G) (x : G) : walk (· * ·) u x [] = [x] := rfl

lemma walk_cons (u : Signed k → G) (x : G) (j : Signed k) (L : List (Signed k)) :
    walk (· * ·) u x (j :: L) = x :: walk (· * ·) u (x * u j) L := by
  simp [walk, List.scanl_cons]

lemma walk_mul (u : Signed k → G) (y : G) (L : List (Signed k)) :
    ∀ x : G, walk (· * ·) u (y * x) L = (walk (· * ·) u x L).map (y * ·) := by
  induction L with
  | nil => intro x; rfl
  | cons j L ih =>
    intro x
    rw [walk_cons, walk_cons, mul_assoc, ih, List.map_cons]

lemma walk_eq_map (u : Signed k → G) (x : G) (L : List (Signed k)) :
    walk (· * ·) u x L = (walk (· * ·) u 1 L).map (x * ·) := by
  rw [← walk_mul, mul_one]

lemma walk_length (u : Signed k → G) (x : G) (L : List (Signed k)) :
    (walk (· * ·) u x L).length = L.length + 1 := by
  simp [walk]

lemma coll_walk (u : Signed k → G) (x : G) (L : List (Signed k)) :
    coll (walk (· * ·) u x L) = coll (walk (· * ·) u 1 L) := by
  rw [walk_eq_map, coll_map_inj _ (mul_right_injective x)]

lemma count_map_mul (y g : G) (W : List G) :
    (W.map (y * ·)).count g = W.count (y⁻¹ * g) := by
  have : g = y * (y⁻¹ * g) := by group
  conv_lhs => rw [this]
  exact List.count_map_of_injective _ _ (mul_right_injective y) _

lemma coll_walk_cons (u : Signed k → G) (j : Signed k) (L : List (Signed k)) :
    coll (walk (· * ·) u 1 (j :: L)) =
      (walk (· * ·) u 1 L).count (u j)⁻¹ + coll (walk (· * ·) u 1 L) := by
  rw [walk_cons, coll, one_mul, coll_walk u (u j) L, walk_eq_map u (u j), count_map_mul,
    mul_one]

lemma count_walk_cons (u : Signed k → G) (g : G) (j : Signed k) (L : List (Signed k)) :
    (walk (· * ·) u 1 (j :: L)).count g =
      (walk (· * ·) u 1 L).count ((u j)⁻¹ * g) + (if (1 : G) = g then 1 else 0) := by
  rw [walk_cons, one_mul, List.count_cons, walk_eq_map u (u j), count_map_mul]
  simp

lemma count_walk_nil (u : Signed k → G) (g : G) :
    (walk (· * ·) u 1 []).count g = if (1 : G) = g then 1 else 0 := by
  rw [walk_nil, List.count_singleton]
  simp

end Comb


section Sums

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : ℕ}

lemma sum_cons_split (m : ℕ) (F : (Fin (m+1) → Signed k) → ℝ) :
    ∑ w, F w = ∑ a : Signed k, ∑ w : Fin m → Signed k, F (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Signed k)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma ofFn_cons' {m : ℕ} (a : Signed k) (w : Fin m → Signed k) :
    List.ofFn (Fin.cons a w : Fin (m+1) → Signed k) = a :: List.ofFn w := by
  simp [List.ofFn_succ]

/-- normalized count of words of length `t` with product `g` -/
noncomputable def q (u : Signed k → G) (t : ℕ) (g : G) : ℝ :=
  (∑ v : Fin t → Signed k, if ((List.ofFn v).map u).prod = g then (1:ℝ) else 0) /
    (Fintype.card (Signed k) : ℝ) ^ t

omit [Fintype G] in
lemma q_zero (u : Signed k → G) (g : G) : q u 0 g = if (1 : G) = g then 1 else 0 := by
  simp [q]

omit [Fintype G] in
lemma q_succ (u : Signed k → G) (t : ℕ) (g : G) :
    q u (t+1) g = (∑ b, q u t ((u b)⁻¹ * g)) / (Fintype.card (Signed k) : ℝ) := by
  unfold q
  rw [sum_cons_split]
  simp_rw [Finset.sum_div, div_div, ← pow_succ]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun v _ => ?_))
  have hiff : (u b * (List.map u (List.ofFn v)).prod = g) ↔
      ((List.map u (List.ofFn v)).prod = (u b)⁻¹ * g) := by
    constructor
    · intro h; rw [← h]; group
    · intro h; rw [h]; group
  rw [ofFn_cons']
  simp only [List.map_cons, List.prod_cons, hiff]

noncomputable def nC (u : Signed k → G) (m : ℕ) (g : G) : ℝ :=
  (∑ w : Fin m → Signed k, ((walk (· * ·) u 1 (List.ofFn w)).count g : ℝ)) /
    (Fintype.card (Signed k) : ℝ) ^ m

omit [Fintype G] in
lemma nC_succ (u : Signed k → G) (hK : (Fintype.card (Signed k) : ℝ) ≠ 0) (m : ℕ) (g : G) :
    nC u (m+1) g = (∑ b, nC u m ((u b)⁻¹ * g)) / (Fintype.card (Signed k) : ℝ) +
      (if (1 : G) = g then 1 else 0) := by
  unfold nC
  rw [sum_cons_split]
  simp_rw [ofFn_cons', count_walk_cons]
  push_cast
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin]
  rw [← Finset.sum_div]
  push_cast
  field_simp
  ring

omit [Fintype G] in
lemma nC_eq (u : Signed k → G) (hK : (Fintype.card (Signed k) : ℝ) ≠ 0) :
    ∀ m : ℕ, ∀ g : G, nC u m g = ∑ t ∈ Finset.range (m+1), q u t g := by
  intro m
  induction m with
  | zero =>
    intro g
    rw [Finset.sum_range_one, q_zero]
    unfold nC
    rw [Fintype.sum_unique, pow_zero, div_one, List.ofFn_zero, count_walk_nil]
    split_ifs <;> simp
  | succ m ih =>
    intro g
    rw [Finset.sum_range_succ', q_zero, nC_succ u hK]
    congr 1
    simp_rw [ih, q_succ]
    rw [Finset.sum_comm, Finset.sum_div]

noncomputable def cC (u : Signed k → G) (m : ℕ) : ℝ :=
  (∑ w : Fin m → Signed k, (coll (walk (· * ·) u 1 (List.ofFn w)) : ℝ)) /
    (Fintype.card (Signed k) : ℝ) ^ m

omit [Fintype G] in
lemma cC_zero (u : Signed k → G) : cC u 0 = 0 := by
  simp [cC, walk_nil, coll]

omit [Fintype G] in
lemma cC_mul (u : Signed k → G) (hK : (Fintype.card (Signed k) : ℝ) ≠ 0) (m : ℕ) :
    (∑ w : Fin m → Signed k, (coll (walk (· * ·) u 1 (List.ofFn w)) : ℝ)) =
      (Fintype.card (Signed k) : ℝ) ^ m * cC u m := by
  unfold cC
  field_simp

omit [Fintype G] in
lemma cC_succ (u : Signed k → G) (hK : (Fintype.card (Signed k) : ℝ) ≠ 0) (m : ℕ) :
    cC u (m+1) = cC u m + ∑ t ∈ Finset.range (m+1), q u (t+1) 1 := by
  have e1 : cC u (m+1) = (∑ b, nC u m ((u b)⁻¹)) / (Fintype.card (Signed k) : ℝ) + cC u m := by
    unfold cC nC
    rw [sum_cons_split]
    simp_rw [ofFn_cons', coll_walk_cons]
    push_cast
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_div]
    field_simp
    ring
  rw [e1, add_comm]
  congr 1
  simp_rw [q_succ, mul_one, nC_eq u hK]
  rw [Finset.sum_comm, Finset.sum_div]

end Sums


section Spectral

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : ℕ}

lemma card_signed : (Fintype.card (Signed k) : ℝ) = 2 * k := by
  simp [Signed, Fintype.card_prod, Fintype.card_bool]
  ring

omit [DecidableEq G] in
lemma P_apply (s : Fin k → G) (hk : 0 < k) (f : G → ℝ) (x : G) :
    rightCayley s f x = (∑ a : Signed k, f (x * signedMark s a)) / (2 * k) := by
  rw [rightCayley, if_neg hk.ne']
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [signedMark, Fintype.sum_bool, add_comm]

omit [DecidableEq G] in
lemma P_iter (s : Fin k → G) (hk : 0 < k) : ∀ (t : ℕ) (f : G → ℝ) (x : G),
    (rightCayley s)^[t] f x =
      (∑ v : Fin t → Signed k, f (x * ((List.ofFn v).map (signedMark s)).prod)) / (2 * k) ^ t := by
  intro t
  induction t with
  | zero => intro f x; simp
  | succ t ih =>
    intro f x
    rw [Function.iterate_succ_apply', P_apply s hk, sum_cons_split]
    simp_rw [ih, ofFn_cons', List.map_cons, List.prod_cons, mul_assoc]
    rw [← Finset.sum_div, div_div, pow_succ]

omit [DecidableEq G] in
lemma P_sum (s : Fin k → G) (hk : 0 < k) (f : G → ℝ) :
    ∑ x, rightCayley s f x = ∑ x, f x := by
  simp_rw [P_apply s hk]
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∀ a : Signed k, ∑ x, f (x * signedMark s a) = ∑ x, f x :=
    fun a => Equiv.sum_comp (Equiv.mulRight (signedMark s a)) f
  simp_rw [this]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_signed]
  have : (0:ℝ) < k := by exact_mod_cast hk
  field_simp

omit [DecidableEq G] in
lemma P_add_const (s : Fin k → G) (hk : 0 < k) (c : ℝ) (f : G → ℝ) :
    rightCayley s (fun y => c + f y) = fun x => c + rightCayley s f x := by
  funext x
  rw [P_apply s hk, P_apply s hk, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_signed]
  have : (0:ℝ) < k := by exact_mod_cast hk
  field_simp

omit [DecidableEq G] in
lemma iter_add_const (s : Fin k → G) (hk : 0 < k) (c : ℝ) : ∀ (t : ℕ) (f : G → ℝ),
    (rightCayley s)^[t] (fun y => c + f y) = fun x => c + (rightCayley s)^[t] f x := by
  intro t
  induction t with
  | zero => intro f; rfl
  | succ t ih =>
    intro f
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, P_add_const s hk]

omit [DecidableEq G] in
lemma P_contract (s : Fin k → G) (lam : ℝ) (hs : CayleyExpansion s lam) (f : G → ℝ)
    (hf : ∑ x, f x = 0) : euclideanNorm (rightCayley s f) ≤ lam * euclideanNorm f := by
  have := hs f
  simp only [hf, zero_div, sub_zero] at this
  exact this

omit [DecidableEq G] in
lemma iter_contract (s : Fin k → G) (hk : 0 < k) (lam : ℝ) (hlam : 0 ≤ lam)
    (hs : CayleyExpansion s lam) : ∀ (t : ℕ) (f : G → ℝ), ∑ x, f x = 0 →
      (∑ x, (rightCayley s)^[t] f x = 0) ∧
        euclideanNorm ((rightCayley s)^[t] f) ≤ lam ^ t * euclideanNorm f := by
  intro t
  induction t with
  | zero => intro f hf; simp [hf]
  | succ t ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih f hf
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [P_sum s hk]; exact h1, ?_⟩
    calc euclideanNorm (rightCayley s ((rightCayley s)^[t] f))
        ≤ lam * euclideanNorm ((rightCayley s)^[t] f) := P_contract s lam hs _ h1
      _ ≤ lam * (lam ^ t * euclideanNorm f) := mul_le_mul_of_nonneg_left h2 hlam
      _ = lam ^ (t+1) * euclideanNorm f := by ring

omit [Group G] [DecidableEq G] in
lemma coord_le (h : G → ℝ) (x : G) : |h x| ≤ euclideanNorm h := by
  unfold euclideanNorm
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun y => h y ^ 2) (fun y _ => sq_nonneg (h y))
    (Finset.mem_univ x)

omit [Group G] [DecidableEq G] in
lemma euclideanNorm_nonneg (h : G → ℝ) : 0 ≤ euclideanNorm h := Real.sqrt_nonneg _

lemma q_bound (s : Fin k → G) (hk : 0 < k) (lam : ℝ) (hlam : 0 ≤ lam)
    (hs : CayleyExpansion s lam) (t : ℕ) :
    q (signedMark s) t 1 ≤ 1 / Fintype.card G + lam ^ t := by
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hq : q (signedMark s) t 1 =
      (rightCayley s)^[t] (fun y => if y = 1 then (1:ℝ) else 0) 1 := by
    rw [P_iter s hk]
    unfold q
    rw [card_signed]
    simp only [one_mul]
  set f₀ : G → ℝ := fun y => (if y = 1 then (1:ℝ) else 0) - 1 / Fintype.card G with hf₀
  have hδ : (fun y : G => if y = 1 then (1:ℝ) else 0) = fun y => 1 / Fintype.card G + f₀ y := by
    funext y
    simp [f₀]
  have hsum : ∑ y, f₀ y = 0 := by
    simp only [f₀, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hnorm : euclideanNorm f₀ ≤ 1 := by
    unfold euclideanNorm
    apply Real.sqrt_le_one.mpr
    have : ∀ y, f₀ y ^ 2 = (if y = 1 then (1 - 2 / (Fintype.card G : ℝ)) else 0) +
        1 / (Fintype.card G : ℝ) ^ 2 := by
      intro y
      simp only [f₀]
      split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card G : ℝ) * (1 / (Fintype.card G : ℝ) ^ 2) = 1 / Fintype.card G := by
      field_simp
    rw [this]
    have : 0 < 1 / (Fintype.card G : ℝ) := by positivity
    have e2 : (2:ℝ) / Fintype.card G = 2 * (1 / Fintype.card G) := by ring
    linarith
  obtain ⟨-, h2⟩ := iter_contract s hk lam hlam hs t f₀ hsum
  have h3 := coord_le ((rightCayley s)^[t] f₀) 1
  have h4 : lam ^ t * euclideanNorm f₀ ≤ lam ^ t := by
    have := pow_nonneg hlam t
    have := euclideanNorm_nonneg f₀
    nlinarith
  rw [hq, hδ, iter_add_const s hk]
  have := le_abs_self ((rightCayley s)^[t] f₀ 1)
  linarith

lemma geom_bound (lam : ℝ) (hlam : 0 ≤ lam) (hlam1 : lam < 1) :
    ∀ N : ℕ, ∑ t ∈ Finset.range N, lam ^ (t+1) ≤ lam / (1 - lam) := by
  have h1 : 0 < 1 - lam := by linarith
  have key : ∀ N : ℕ, ∑ t ∈ Finset.range N, lam ^ (t+1) = (lam - lam ^ (N+1)) / (1 - lam) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp
      ring
  intro N
  rw [key]
  apply div_le_div_of_nonneg_right _ h1.le
  have := pow_nonneg hlam (N+1)
  linarith

lemma cC_bound (s : Fin k → G) (hk : 0 < k) (lam : ℝ) (hlam : 0 ≤ lam) (hlam1 : lam < 1)
    (hs : CayleyExpansion s lam) : ∀ m : ℕ,
    cC (signedMark s) m ≤ (m * (m + 1)) / (2 * Fintype.card G) + m * (lam / (1 - lam)) := by
  have hK : (Fintype.card (Signed k) : ℝ) ≠ 0 := by
    rw [card_signed]; have : (0:ℝ) < k := by exact_mod_cast hk
    positivity
  have hn : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  intro m
  induction m with
  | zero => simp [cC_zero]
  | succ m ih =>
    rw [cC_succ _ hK]
    have hsum : ∑ t ∈ Finset.range (m+1), q (signedMark s) (t+1) 1 ≤
        (m+1) / Fintype.card G + lam / (1 - lam) := by
      calc ∑ t ∈ Finset.range (m+1), q (signedMark s) (t+1) 1
          ≤ ∑ t ∈ Finset.range (m+1), (1 / Fintype.card G + lam ^ (t+1)) :=
            Finset.sum_le_sum (fun t _ => q_bound s hk lam hlam hs (t+1))
        _ = (m+1) / Fintype.card G + ∑ t ∈ Finset.range (m+1), lam ^ (t+1) := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ (m+1) / Fintype.card G + lam / (1 - lam) := by
            linarith [geom_bound lam hlam hlam1 (m+1)]
    have hid : ((m:ℝ) + 1) * ((m:ℝ) + 1 + 1) / (2 * Fintype.card G) =
        (m:ℝ) * (m + 1) / (2 * Fintype.card G) + (m + 1) / Fintype.card G := by
      field_simp
      ring
    push_cast
    rw [hid]
    nlinarith

end Spectral

lemma uP_markov {Ω : Type*} [Fintype Ω] (E : Ω → Prop) (X : Ω → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hX : ∀ ω, 0 ≤ X ω) (hbad : ∀ ω, ¬ E ω → θ ≤ X ω)
    (hsum : ∑ ω, X ω ≤ θ * Fintype.card Ω / 100) (hΩ : 0 < Fintype.card Ω) :
    (99/100 : ℝ) ≤ uniformProbability E := by
  classical
  have hu : uniformProbability E =
      ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
    unfold uniformProbability
    convert rfl
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) E
  have hB : ((Finset.univ.filter (fun ω => ¬ E ω)).card : ℝ) * θ ≤
      θ * Fintype.card Ω / 100 := by
    calc ((Finset.univ.filter (fun ω => ¬ E ω)).card : ℝ) * θ
        = ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), θ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), X ω :=
          Finset.sum_le_sum (fun ω hω => hbad ω (Finset.mem_filter.mp hω).2)
      _ ≤ ∑ ω, X ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ω _ _ => hX ω)
      _ ≤ θ * Fintype.card Ω / 100 := hsum
  have hB' : ((Finset.univ.filter (fun ω => ¬ E ω)).card : ℝ) ≤ Fintype.card Ω / 100 := by
    have h2 : ((Finset.univ.filter (fun ω => ¬ E ω)).card : ℝ) * θ ≤
        (Fintype.card Ω / 100) * θ := by linarith
    exact le_of_mul_le_mul_right h2 hθ
  have hN : (0:ℝ) < Fintype.card Ω := by exact_mod_cast hΩ
  have hcardR : ((Finset.univ.filter E).card : ℝ) +
      ((Finset.univ.filter (fun ω => ¬ E ω)).card : ℝ) = Fintype.card Ω := by
    rw [← Finset.card_univ]; exact_mod_cast hcard
  rw [hu, le_div_iff₀ hN]
  linarith

end P2M_9a2cfbbc

open P2M_9a2cfbbc

theorem solution {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hn : 1500 ≤ Fintype.card G) {k : ℕ} (hk : 0 < k) (s : Fin k → G)
    (hs : CayleyExpansion s spectralAccuracy) (m : ℕ) (hm : 1 ≤ m)
    (hmn : (m : ℝ) ≤ (Fintype.card G : ℝ) / 500) :
    (99/100 : ℝ) ≤ uniformProbability (fun sample : G × (Fin m → Signed k) =>
      (m : ℝ) / 2 ≤ ((walk (· * ·) (signedMark s) sample.1
        (List.ofFn sample.2)).toFinset.card : ℝ)) := by
  have hK : (Fintype.card (Signed k) : ℝ) ≠ 0 := by
    rw [card_signed]; have : (0:ℝ) < k := by exact_mod_cast hk
    positivity
  have hnR : (1500:ℝ) ≤ Fintype.card G := by exact_mod_cast hn
  have hnpos : (0:ℝ) < Fintype.card G := by linarith
  have hbound := cC_bound s hk spectralAccuracy (by norm_num [spectralAccuracy])
    (by norm_num [spectralAccuracy]) hs m
  have hlamv : spectralAccuracy / (1 - spectralAccuracy) = 1 / 2999 := by
    norm_num [spectralAccuracy]
  rw [hlamv] at hbound
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m:ℝ) * (m + 1) / (2 * Fintype.card G) ≤ (m + 1) / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcC : cC (signedMark s) m ≤ ((m:ℝ) / 2 + 1) / 100 := by
    nlinarith
  have hΩ : 0 < Fintype.card (G × (Fin m → Signed k)) :=
    Fintype.card_pos_iff.mpr ⟨(1, fun _ => (⟨0, hk⟩, true))⟩
  apply uP_markov _ (fun ω => (coll (walk (· * ·) (signedMark s) ω.1 (List.ofFn ω.2)) : ℝ))
    ((m:ℝ) / 2 + 1) (by positivity) (fun _ => Nat.cast_nonneg _) ?_ ?_ hΩ
  · intro ω hω
    simp only [not_le] at hω
    have hlen := length_le_card_add_coll (walk (· * ·) (signedMark s) ω.1 (List.ofFn ω.2))
    rw [walk_length, List.length_ofFn] at hlen
    have : ((m:ℝ) + 1) ≤
        ((walk (· * ·) (signedMark s) ω.1 (List.ofFn ω.2)).toFinset.card : ℝ) +
        (coll (walk (· * ·) (signedMark s) ω.1 (List.ofFn ω.2)) : ℝ) := by
      exact_mod_cast hlen
    show (m:ℝ) / 2 + 1 ≤ (coll (walk (· * ·) (signedMark s) ω.1 (List.ofFn ω.2)) : ℝ)
    linarith
  · show ∑ ω : G × (Fin m → Signed k),
        (coll (walk (· * ·) (signedMark s) ω.1 (List.ofFn ω.2)) : ℝ) ≤
        ((m:ℝ) / 2 + 1) * (Fintype.card (G × (Fin m → Signed k)) : ℝ) / 100
    have hsum : ∑ ω : G × (Fin m → Signed k),
        (coll (walk (· * ·) (signedMark s) ω.1 (List.ofFn ω.2)) : ℝ) =
        Fintype.card G * ((Fintype.card (Signed k) : ℝ) ^ m * cC (signedMark s) m) := by
      rw [Fintype.sum_prod_type]
      simp_rw [coll_walk]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cC_mul _ hK]
    rw [hsum, Fintype.card_prod G (Fin m → Signed k), Fintype.card_fun, Fintype.card_fin]
    push_cast
    have hKm : (0:ℝ) ≤ (Fintype.card (Signed k) : ℝ) ^ m := by positivity
    have := mul_le_mul_of_nonneg_left hcC (mul_nonneg hnpos.le hKm)
    linarith
