-- Prove2me | solution 1 for GenSort.claim_3_3
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:18:03.7651+00:00
-- url     : https://prove2.me/submissions/6330792d-60bd-42fe-b047-563990ce5309

import Mathlib
import Definitions.hex_98.hex_0e.Def_GenSort_k0
import Definitions.hex_c2.hex_9f.Def_GenSort_dPar
import Definitions.hex_21.hex_07.Def_GenSort_Split
import Definitions.hex_c6.hex_bb.Def_GenSort_Hedges
import Definitions.hex_a8.hex_9f.Def_PunctSketch_coinProb
import Definitions.hex_54.hex_01.Def_GenSort_flagged
import Definitions.hex_de.hex_6e.Def_GenSort_FlagGood

/- Khanna, Putterman and Song, §3.3, Claim 3.3. We keep the ceilings in
   both parameters. In particular the upper bound on the small mean is
   relaxed to 300 log₂ n to allow for rounding. -/
open GenSort Finset
open Real (exp log logb exp_pos exp_add exp_le_exp exp_nat_mul exp_log exp_neg
  add_one_le_exp log_pos log_le_log log_le_sub_one_of_pos logb_pos)

private lemma exp_count {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (k : ℕ) (a : ℝ) :
    (∑ x : Fin k → A, exp (a * (univ.filter fun i => p (x i)).card)) =
      ((Fintype.card A : ℝ) + (univ.filter p).card * (exp a - 1)) ^ k := by
  let g (b : A) := exp (if p b then a else 0)
  have one : ∑ b, g b = (Fintype.card A : ℝ) + (univ.filter p).card * (exp a - 1) := by
    calc
      _ = ∑ b, ((1:ℝ) + if p b then exp a - 1 else 0) := by
        apply sum_congr rfl
        intro b _
        by_cases h : p b <;> simp [g,h]
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp; ring
  calc
    _ = ∑ x : Fin k → A, ∏ i, g (x i) := by
      apply sum_congr rfl
      intro x _
      unfold g
      rw [← Real.exp_sum, ← sum_filter]
      simp [mul_comm]
    _ = ∏ _i : Fin k, ∑ b, g b :=
      (Fintype.prod_sum (κ := fun _ : Fin k => A) (fun _ b => g b)).symm
    _ = _ := by simp [one]

private lemma mgf_bound {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (k : ℕ) (a c : ℝ) (T : Finset (Fin k → A)) (ha : 0 < (Fintype.card A : ℝ))
    (hc : ∀ x ∈ T, c ≤ a * (univ.filter fun i => p (x i)).card) :
    (T.card : ℝ) ≤ exp ((k:ℝ) * (univ.filter p).card / Fintype.card A * (exp a - 1) - c)
      * (Fintype.card A : ℝ)^k := by
  let N := (Fintype.card A : ℝ)
  let b := ((univ.filter p).card : ℝ)
  let u := b / N * (exp a - 1)
  have hp : 0 ≤ N + b * (exp a - 1) := by
    have h : b ≤ N := Nat.cast_le.mpr (card_le_univ (univ.filter p))
    nlinarith [mul_nonneg (show 0 ≤ b by positivity) (exp_pos a).le]
  have part : N + b * (exp a - 1) ≤ exp u * N := by
    calc
      _ = (u + 1) * N := by
        have hn : N ≠ 0 := ha.ne'
        unfold u
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) ha.le
  apply le_of_mul_le_mul_right _ (exp_pos c)
  calc
    _ = ∑ _x ∈ T, exp c := by simp
    _ ≤ ∑ x ∈ T, exp (a * (univ.filter fun i => p (x i)).card) :=
      sum_le_sum (fun x hx => exp_le_exp.mpr (hc x hx))
    _ ≤ ∑ x : Fin k → A, exp (a * (univ.filter fun i => p (x i)).card) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    _ = (N + b * (exp a - 1)) ^ k := exp_count p k a
    _ ≤ (exp u * N)^k := pow_le_pow_left₀ hp part k
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_right_comm _ _ (exp c), ← exp_add, sub_add_cancel]
      unfold u b N
      ring_nf

private lemma tails {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (k : ℕ) (l : ℝ) (T : Finset (Fin k → A)) (ha : 0 < (Fintype.card A : ℝ))
    (h : ((k:ℝ) * (univ.filter p).card / Fintype.card A ≤ 300 * l ∧
      ∀ x ∈ T, 512 * l ≤ ((univ.filter fun i => p (x i)).card : ℝ)) ∨
      (1024 * l ≤ (k:ℝ) * (univ.filter p).card / Fintype.card A ∧
      ∀ x ∈ T, ((univ.filter fun i => p (x i)).card : ℝ) < 512 * l))
    (hl : 0 < l) :
    (T.card : ℝ) ≤ exp (-12 * l) * (Fintype.card A : ℝ)^k := by
  let μ := (k:ℝ) * (univ.filter p).card / Fintype.card A
  have hμ : 0 ≤ μ := by unfold μ; positivity
  rcases h with ⟨hsmall,high⟩ | ⟨hbig,low⟩
  · have he : exp (1/2) ≤ 17/10 := by
      have eq : exp (1/2) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
      nlinarith [Real.exp_one_lt_d9, exp_pos (1/2)]
    refine (mgf_bound p k (1/2) (256*l) T ha (fun x hx => by linarith [high x hx])).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    change μ * _ - _ ≤ _
    change μ ≤ _ at hsmall
    nlinarith [mul_le_mul_of_nonneg_left he hμ]
  · have he : exp (-(1/2)) ≤ 2/3 := by
      rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (1/2)]
    refine (mgf_bound p k (-(1/2)) (-256*l) T ha (fun x hx => by linarith [low x hx])).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    change μ * _ - _ ≤ _
    change _ ≤ μ at hbig
    nlinarith [mul_le_mul_of_nonneg_left he hμ]
private lemma mean_bounds {n f : ℕ} (hn : 2 ≤ n)
    (hf : (2:ℝ)^24 * n * logb 2 n ^ 2 < f) :
    let d := (dPar n f : ℝ)
    let D := (2:ℝ)^24 * logb 2 n ^ 2
    let k := (k0 n : ℝ)
    k * (d / D) / f ≤ 300 * logb 2 n ∧
      1024 * logb 2 n ≤ k * (4*d / D) / f := by
  let l := logb 2 n
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 1 ≤ l := by
    unfold l Real.logb
    exact (le_div_iff₀ (log_pos (by norm_num))).mpr
      (by simpa using log_le_log (by norm_num) hn2)
  have hl0 : 0 < l := by linarith
  have fp : (0:ℝ) < f := lt_of_le_of_lt (by positivity) hf
  let b := (2:ℝ)^32 * n * l^3
  let D := (2:ℝ)^24 * l^2
  have hp : 0 < D := by unfold D; positivity
  have hl2 : 1 ≤ l^2 := one_le_pow₀ hl
  have hl3 : 1 ≤ l^3 := one_le_pow₀ hl
  have hfn : 16 ≤ (f:ℝ)/n := by
    rw [le_div_iff₀ hn0]
    change (2:ℝ)^24 * n * l^2 < f at hf
    nlinarith [mul_le_mul_of_nonneg_left hl2 hn0.le]
  have hb : 16 ≤ b := by
    unfold b
    nlinarith [mul_le_mul_of_nonneg_left hl3 hn0.le]
  have hd : (f:ℝ)/n ≤ dPar n f := Nat.le_ceil _
  have hd' : (dPar n f : ℝ) ≤ (17/16) * ((f:ℝ)/n) := by
    have h : (dPar n f : ℝ) < (f:ℝ)/n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hk : b ≤ (k0 n : ℝ) := Nat.le_ceil _
  have hk' : (k0 n : ℝ) ≤ (17/16)*b := by
    have h : (k0 n : ℝ) < b + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have eq : b * ((f:ℝ)/n) / D / f = 256*l := by
    unfold D b
    field_simp
    <;> ring
  dsimp only
  constructor
  · calc
      _ ≤ (17/16*b) * (17/16*((f:ℝ)/n) / D) / f := by
        apply div_le_div_of_nonneg_right _ fp.le
        exact mul_le_mul hk' (div_le_div_of_nonneg_right hd' hp.le) (by positivity) (by positivity)
      _ = (17/16)^2 * (b * ((f:ℝ)/n) / D / f) := by ring
      _ ≤ _ := by rw [eq]; change _ ≤ 300*l; linarith
  · calc
      _ = 4 * (b * ((f:ℝ)/n) / D / f) := by rw [eq]; change 1024*l = _; ring
      _ = b * (4 * ((f:ℝ)/n) / D) / f := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ fp.le
        exact mul_le_mul hk (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (by norm_num)) hp.le) (by positivity) (by positivity)

private lemma edges_card {n d : ℕ} {F : Finset (Sym2 (Fin n))}
    {σ : Equiv.Perm (Fin n)} (G : SimpleGraph (Fin n))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (sp : Split F σ d) :
    (Hedges sp).card = F.card := by
  have eq : (orient F σ).image (fun p => s(p.1,p.2)) = F := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hp).2.1
    · induction e using Sym2.inductionOn with
      | _ a b =>
        intro he
        have ne := σ.symm.injective.ne (G.ne_of_adj (show G.Adj a b from hFG he))
        rcases lt_or_gt_of_ne ne with lt | gt
        · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,he,lt⟩,rfl⟩
        · have swap : s(b,a) = s(a,b) := Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)
          exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_univ _,swap.symm ▸ he,gt⟩,swap⟩
  unfold Hedges
  rw [card_image_iff.mpr (by
    intro a _ b _ h
    exact Prod.ext (congrArg (fun q => q.1.1) h) (congrArg (fun q => q.2.1) h))]
  refine (card_image_iff.mpr ?_).symm.trans (congrArg Finset.card eq)
  intro p hp q hq he
  rcases Sym2.eq_iff.mp he with h | ⟨h₁,h₂⟩
  · exact Prod.ext h.1 h.2
  · have lt := (mem_filter.mp hp).2.2
    rw [h₁,h₂] at lt
    exact (lt_asymm lt (mem_filter.mp hq).2.2).elim
private lemma union_estimate {Ω I : Type*} [Fintype Ω] [Fintype I]
    (good : Ω → Prop) (events : I → Finset Ω)
    (cover : ∀ x, ¬ good x → ∃ i, x ∈ events i)
    (ε N : ℝ) (hε : 0 ≤ ε) (hN : 0 < N) (hi : (Fintype.card I : ℝ) ≤ N)
    (hΩ : 0 < (Fintype.card Ω : ℝ))
    (h : ∀ i, N * (events i).card ≤ ε * Fintype.card Ω) :
    1 - ε ≤ PunctSketch.coinProb good := by
  classical
  let bad := univ.filter (fun x => ¬good x)
  have sub : bad ⊆ univ.biUnion events := by
    intro x hx
    obtain ⟨i, he⟩ := cover x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  have cnt : (bad.card : ℝ) ≤ ε * Fintype.card Ω := by
    apply le_of_mul_le_mul_left _ hN
    calc
      _ ≤ N * ↑(∑ i, (events i).card) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) hN.le
      _ = ∑ i, N * (events i).card := by rw [Nat.cast_sum, mul_sum]
      _ ≤ ∑ _i : I, ε * Fintype.card Ω := sum_le_sum (fun i _ => h i)
      _ = (Fintype.card I : ℝ) * (ε * Fintype.card Ω) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)
  have partition : ((univ.filter good).card : ℝ) + bad.card = Fintype.card Ω := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast ((card_filter_add_card_filter_not (s := univ) good).trans card_univ)
  unfold PunctSketch.coinProb
  apply (le_div_iff₀ hΩ).mpr
  linarith

private lemma subtype_filter_card {A : Type*} (E : Finset A) (p : A → Prop) [DecidablePred p] :
    (univ.filter fun x : ↥E => p x.val).card = (E.filter p).card := by
  classical
  let e : ↥(univ.filter fun x : ↥E => p x.val) ≃ ↥(E.filter p) :=
    { toFun := fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.property,(mem_filter.mp x.property).2⟩⟩
      invFun := fun y => ⟨⟨y.val,(mem_filter.mp y.property).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp y.property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hf : (2 : ℝ) ^ 24 * n * Real.logb 2 n ^ 2 < F.card) (π σ : Equiv.Perm (Fin n)) (sp : Split F σ (dPar n F.card)) :
    1 - 1 / (n : ℝ) ^ 10 ≤ PunctSketch.coinProb (Ω := Fin (k0 n) → Hedges sp) fun z =>
      FlagGood (Hedges sp) Prod.fst Prod.fst π (dPar n F.card)
        (flagged (Hedges sp) Prod.fst Prod.fst π (k0 n) z) := by
  classical
  have edges : F.card ≤ n.choose 2 := by
    have sub : F ⊆ G.edgeFinset := fun _ he => SimpleGraph.mem_edgeFinset.mpr (hFG he)
    simpa using (card_le_card sub).trans (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  have pos : 0 < (F.card : ℝ) := lt_of_le_of_lt (by positivity) hf
  have hn : 2 ≤ n := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at edges
    exact (Nat.ne_of_gt (show 0 < F.card by exact_mod_cast pos)) (by omega)
  let E := Hedges sp
  let k := k0 n
  let d := dPar n F.card
  let l := logb 2 n
  let D := (2:ℝ)^24 * l^2
  let R := Fin n × Fin n
  let B := badEdges E Prod.fst Prod.fst π
  let freq (v : R) := ((@filter _ (fun e : R × R => e.2 = v)
    (fun _ => Classical.propDecidable _) B).card : ℝ)
  let flag (x : Fin k → E) := flagged E Prod.fst Prod.fst π k x
  let ok (x : Fin k → E) (v : R) :=
    (flag x v → (d:ℝ) / D ≤ freq v) ∧ (¬ flag x v → freq v ≤ 4*d / D)
  let T := fun v : R => univ.filter fun x : Fin k → E => ¬ ok x v
  have cardE : Fintype.card ↥E = F.card := (Fintype.card_coe _).trans (edges_card G hFG sp)
  have hp : 0 < (Fintype.card ↥E : ℝ) := by rwa [cardE]
  have cardΩ : (Fintype.card (Fin k → E) : ℝ) = (Fintype.card ↥E : ℝ)^k := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hn' : 0 < (n : ℝ) := by positivity
  have hl : 0 < l := logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hl' : log n ≤ l := by
    have h2 := log_pos (by norm_num : (1:ℝ) < 2)
    have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ = l * log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_of_le_one_right hl.le h2'
  have ident (x : Fin k → E) :
      FlagGood E Prod.fst Prod.fst π d (flag x) ↔ ∀ v, ok x v := by
    rfl
  refine union_estimate _ T ?_ _ ((n:ℝ)^2) (by positivity) (by positivity) ?_ ?_ ?_
  · intro x hx
    rw [ident] at hx
    obtain ⟨v,hv⟩ := not_forall.mp hx
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  · simp [R,sq]
  · rw [cardΩ]; positivity
  intro v
  let P := fun e : R × R => e.2 = v ∧ π.symm e.2.1 < π.symm e.1.1
  let p := fun e : ↥E => P e.val
  have count : ((univ.filter p).card : ℝ) = freq v := by
    unfold freq
    have eq : (univ.filter p).card = (E.filter P).card := subtype_filter_card E P
    rw [eq]
    apply congrArg (fun s : Finset (R × R) => (s.card : ℝ))
    ext e
    simp [B, badEdges, P, and_assoc, and_comm, and_left_comm]
  have flag_iff (x : Fin k → E) : flag x v ↔
      512*l ≤ ((univ.filter fun i => p (x i)).card : ℝ) := by
    unfold flag flagged
    norm_num
    apply iff_of_eq
    apply congrArg (fun s : Finset (Fin k) => 512*l ≤ (s.card : ℝ))
    ext i
    simp [p,P]
  have tail : ((T v).card : ℝ) ≤ exp (-12*l) * (Fintype.card ↥E : ℝ)^k := by
    by_cases empty : T v = ∅
    · rw [empty, card_empty, Nat.cast_zero]
      positivity
    apply tails p k l (T v) hp _ hl
    rw [count, cardE]
    obtain ⟨small,large⟩ := mean_bounds hn hf
    by_cases low : freq v < (d:ℝ) / D
    · left
      refine ⟨le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low.le
        (Nat.cast_nonneg k)) pos.le) small, ?_⟩
      intro x hx
      apply (flag_iff x).mp
      by_contra h
      exact (mem_filter.mp hx).2 ⟨fun hf => (h hf).elim,fun _ =>
        low.le.trans (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d])
          (by unfold D; positivity))⟩
    · by_cases high : 4*(d:ℝ) / D < freq v
      · right
        refine ⟨large.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg k)) pos.le), ?_⟩
        intro x hx
        apply lt_of_not_ge
        intro hh
        exact (mem_filter.mp hx).2 ⟨fun _ => le_of_not_gt low,
          fun h => (h ((flag_iff x).mpr hh)).elim⟩
      · exact (empty (eq_empty_iff_forall_notMem.mpr
          (fun x hx => (mem_filter.mp hx).2 ⟨fun _ => le_of_not_gt low, fun _ => le_of_not_gt high⟩))).elim
  rw [cardΩ]
  have factor : (n:ℝ)^2 * exp (-12*l) ≤ 1 / (n:ℝ)^10 := by
    have he : exp (-12*l) ≤ 1 / (n:ℝ)^12 := by
      calc
        _ ≤ exp (-((12:ℕ) * log n)) := exp_le_exp.mpr (by push_cast; linarith)
        _ = _ := by rw [exp_neg, exp_nat_mul, exp_log hn', one_div]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℝ))).trans ?_
    exact le_of_eq (by field_simp)
  exact (mul_le_mul_of_nonneg_left tail (sq_nonneg (n:ℝ))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right factor (by positivity))
