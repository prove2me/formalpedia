-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.all_query_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:10:14.857113+00:00
-- url     : https://prove2.me/submissions/769083d8-827e-4fb3-9829-49ff729bbe70

import Theorems.hex_ab.hex_8d.Thm_SubsetSumPartialMatch_SubsetSum_structured_column_circuit
import Theorems.hex_9b.hex_ad.Thm_ThreeSum_BinomialEntropy_log_choose_entropy_bounds

open SubsetSumPartialMatch.SubsetSum Finset

namespace S38


lemma xlog2_eq (x : ℝ) : xlog2 x = x * Real.log x / Real.log 2 := by
  unfold xlog2; rw [Real.logb]; ring

lemma continuous_xlog2 : Continuous xlog2 := by
  have : xlog2 = fun x => x * Real.log x / Real.log 2 := funext xlog2_eq
  rw [this]; exact Real.continuous_mul_log.div_const _

lemma continuous_hgen : Continuous (fun p : ℝ × ℝ => hgen p.1 p.2) := by
  unfold hgen
  exact ((continuous_xlog2.comp continuous_fst).sub (continuous_xlog2.comp continuous_snd)).sub
    (continuous_xlog2.comp (continuous_fst.sub continuous_snd))

lemma xlog2_mul {c : ℝ} (hc : 0 < c) (x : ℝ) :
    xlog2 (c * x) = c * x * Real.logb 2 c + c * xlog2 x := by
  unfold xlog2
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.logb_mul hc.ne' hx]; ring

lemma hgen_mul {c : ℝ} (hc : 0 < c) (u v : ℝ) : hgen (c * u) (c * v) = c * hgen u v := by
  unfold hgen
  rw [show c * u - c * v = c * (u - v) by ring, xlog2_mul hc, xlog2_mul hc, xlog2_mul hc]; ring

lemma mul_log_div (x u : ℝ) (hu : u ≠ 0) :
    x * Real.log (x / u) = x * Real.log x - x * Real.log u := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [Real.log_div hx hu]; ring

lemma hgen_eq_binEntropy {u v : ℝ} (hu : 0 < u) :
    hgen u v = u * Real.binEntropy (v / u) / Real.log 2 := by
  unfold hgen; simp only [xlog2_eq]
  have e1 : 1 - v / u = (u - v) / u := by field_simp
  rw [Real.binEntropy, Real.log_inv, Real.log_inv, e1]
  have : u * (v / u * -Real.log (v / u) + (u - v) / u * -Real.log ((u - v) / u)) =
      -(v * Real.log (v / u)) - ((u - v) * Real.log ((u - v) / u)) := by
    field_simp; ring
  rw [this, mul_log_div _ _ hu.ne', mul_log_div _ _ hu.ne']
  ring

lemma hgen_nonneg {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) : 0 ≤ hgen u v := by
  rcases eq_or_lt_of_le (hv.trans hvu) with h | hu
  · have : v = 0 := le_antisymm (h ▸ hvu) hv
    subst this; rw [← h]; simp [hgen, xlog2]
  rw [hgen_eq_binEntropy hu]
  apply div_nonneg _ (Real.log_pos one_lt_two).le
  apply mul_nonneg hu.le
  apply Real.binEntropy_nonneg (div_nonneg hv hu.le)
  rw [div_le_one hu]; exact hvu

lemma hgen_le {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) : hgen u v ≤ u := by
  rcases eq_or_lt_of_le (hv.trans hvu) with h | hu
  · have : v = 0 := le_antisymm (h ▸ hvu) hv
    subst this; rw [← h]; simp [hgen, xlog2]
  rw [hgen_eq_binEntropy hu, div_le_iff₀ (Real.log_pos one_lt_two)]
  have := Real.binEntropy_le_log_two (p := v / u)
  nlinarith

lemma hgen_nat_log {n m : ℕ} (hn : 0 < n) :
    hgen n m * Real.log 2 = (n : ℝ) * Real.binEntropy ((m : ℝ) / n) := by
  rw [hgen_eq_binEntropy (by exact_mod_cast hn)]
  field_simp

lemma choose_le_hgen {n m : ℕ} (h : m ≤ n) : (n.choose m : ℝ) ≤ (2 : ℝ) ^ hgen n m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : m = 0 := by omega
    subst this; simp [hgen, xlog2]
  have hb := (ThreeSum.BinomialEntropy.log_choose_entropy_bounds h).2
  have hc : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos h
  rw [Real.rpow_def_of_pos two_pos, mul_comm, hgen_nat_log hn, ← Real.exp_log hc]
  exact Real.exp_le_exp.2 hb

lemma hgen_le_choose {n m : ℕ} (h : m ≤ n) :
    (2 : ℝ) ^ hgen n m ≤ ((n : ℝ) + 1) * n.choose m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : m = 0 := by omega
    subst this; simp [hgen, xlog2]
  have hb := (ThreeSum.BinomialEntropy.log_choose_entropy_bounds h).1
  have hc : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos h
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  rw [Real.rpow_def_of_pos two_pos, mul_comm, hgen_nat_log hn,
    ← Real.exp_log (mul_pos hn1 hc), Real.log_mul hn1.ne' hc.ne']
  exact Real.exp_le_exp.2 (by linarith)



/-- Flip the specified bits of a query by `z`. -/
def flipQ {k : ℕ} (y : QueryStr k) (z : BinStr k) : QueryStr k :=
  fun i => (y i).map (fun v => xor v (z i))

lemma specified_flipQ {k : ℕ} (y : QueryStr k) (z : BinStr k) :
    specified (flipQ y z) = specified y := by
  ext i; simp [specified, flipQ]

lemma pmEntry_flip {k : ℕ} (x z : BinStr k) (y : QueryStr k) :
    pmEntry (xorStr x z) (flipQ y z) = pmEntry x y := by
  unfold pmEntry
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [flipQ, xorStr]
  cases h : y i with
  | none => simp [P1]
  | some v => cases v <;> cases x i <;> cases z i <;> simp [P1]

open Classical in
lemma part_degLAt {I J Z : Type} (C : ColoredCircuit I J Z) (ζ : Z) (x : I) :
    (C.part ζ).degLAt x = (Finset.univ.filter fun e => C.color e = ζ ∧ C.L x e ≠ 0).card := by
  unfold LinCircuit.degLAt
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨e.2, he⟩
  · intro e1 _ e2 _ h; exact Subtype.ext h
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨⟨e, he.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩, rfl⟩

open Classical in
lemma part_degRAt {I J Z : Type} (C : ColoredCircuit I J Z) (ζ : Z) (y : J) :
    (C.part ζ).degRAt y = (Finset.univ.filter fun e => C.color e = ζ ∧ C.R e y ≠ 0).card := by
  unfold LinCircuit.degRAt
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨e.2, he⟩
  · intro e1 _ e2 _ h; exact Subtype.ext h
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨⟨e, he.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩, rfl⟩

lemma part_degLAt_eq_zero {I J Z : Type} (C : ColoredCircuit I J Z) (ζ : Z) (x : I)
    (hζ : ζ ∉ C.colors) : (C.part ζ).degLAt x = 0 := by
  classical
  rw [part_degLAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  exact hζ (by simp [ColoredCircuit.colors]; exact ⟨e, h.1⟩)

lemma part_degRAt_eq_zero {I J Z : Type} (C : ColoredCircuit I J Z) (ζ : Z) (y : J)
    (hζ : ζ ∉ C.colors) : (C.part ζ).degRAt y = 0 := by
  classical
  rw [part_degRAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  exact hζ (by simp [ColoredCircuit.colors]; exact ⟨e, h.1⟩)

section combined
variable {k : ℕ} {a' : ℝ} {T : ℕ} (B : Fin T → Finset (Fin k)) (z : Fin T → BinStr k)
    (Cs : ∀ j, ColoredCircuit (BinStr k) (structuredCols k a' (B j)) (ℝ × ℝ))
    (σ : PMCol k (1 / 2) → Fin T)
    (hcov : ∀ y : PMCol k (1 / 2), flipQ y.1 (z (σ y)) ∈ structuredCols k a' (B (σ y)))
    (g : ℝ × ℝ → ℝ × ℝ)

/-- The sum of the flipped circuits; each query uses the circuit of its assigned sample. -/
noncomputable def combined : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) (ℝ × ℝ) where
  Mid := Σ j, (Cs j).Mid
  midFintype := inferInstance
  L := fun x m => (Cs m.1).L (xorStr x (z m.1)) m.2
  R := fun m y => if h : σ y = m.1 then (Cs m.1).R m.2 ⟨flipQ y.1 (z m.1), h ▸ hcov y⟩ else 0
  color := fun m => g ((Cs m.1).color m.2)

lemma combined_sum {M : Type} [AddCommMonoid M] (f : (combined B z Cs σ hcov g).Mid → M) :
    ∑ m, f m = ∑ j, ∑ e : (Cs j).Mid, f ⟨j, e⟩ :=
  Fintype.sum_sigma f

lemma combined_computes
    (hC : ∀ j, (Cs j).toLinCircuit.Computes (pmRestrict (structuredCols k a' (B j)))) :
    (combined B z Cs σ hcov g).toLinCircuit.Computes (pm k (1 / 2)) := by
  unfold LinCircuit.Computes
  ext x y
  rw [Matrix.mul_apply]
  rw [combined_sum]
  rw [Finset.sum_eq_single (σ y)]
  · have := congrFun (congrFun (hC (σ y)) (xorStr x (z (σ y)))) ⟨flipQ y.1 (z (σ y)), hcov y⟩
    rw [Matrix.mul_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (this.trans ?_)
    · simp [combined]
    · simp [pmRestrict, pm, pmEntry_flip]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro e _
    simp [combined, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma combined_degLAt (ζ' : ℝ × ℝ) (x : BinStr k) :
    ((combined B z Cs σ hcov g).part ζ').degLAt x =
      ∑ j, (Finset.univ.filter fun e =>
        g ((Cs j).color e) = ζ' ∧ (Cs j).L (xorStr x (z j)) e ≠ 0).card := by
  rw [part_degLAt, Finset.card_filter, combined_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [combined]
  congr

open Classical in
lemma combined_degRAt (ζ' : ℝ × ℝ) (y : PMCol k (1 / 2)) :
    ((combined B z Cs σ hcov g).part ζ').degRAt y =
      (Finset.univ.filter fun e => g ((Cs (σ y)).color e) = ζ' ∧
        (Cs (σ y)).R e ⟨flipQ y.1 (z (σ y)), hcov y⟩ ≠ 0).card := by
  rw [part_degRAt, Finset.card_filter, combined_sum, Finset.sum_eq_single (σ y)]
  · rw [Finset.card_filter]; simp [combined]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro e _
    simp [combined, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

end combined



lemma exp_le_one_add_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have := Real.exp_bound' h0 h1 (n := 1) one_pos
  norm_num [Finset.sum_range_one] at this; linarith

/-- Counting form of the exponential-moment (Chernoff) bound for i.i.d. uniform samples. -/
lemma chernoff_count {α : Type} [DecidableEq α] (Ω1 : Finset α) (T : ℕ) (X : α → ℝ)
    (hX0 : ∀ a ∈ Ω1, 0 ≤ X a) (hX1 : ∀ a ∈ Ω1, X a ≤ 1) (μ M : ℝ) (hμ : 0 ≤ μ)
    (hmean : ∑ a ∈ Ω1, X a ≤ Ω1.card * μ) (hM : T * μ ≤ M) :
    (((Fintype.piFinset fun _ : Fin T => Ω1).filter
        fun ω => 3 * M ≤ ∑ j, X (ω j)).card : ℝ) ≤ (Ω1.card : ℝ) ^ T * Real.exp (-M) := by
  set Ω := Fintype.piFinset fun _ : Fin T => Ω1
  have key : ((Ω.filter fun ω => 3 * M ≤ ∑ j, X (ω j)).card : ℝ) * Real.exp (3 * M) ≤
      ∑ ω ∈ Ω, Real.exp (∑ j, X (ω j)) := by
    calc ((Ω.filter fun ω => 3 * M ≤ ∑ j, X (ω j)).card : ℝ) * Real.exp (3 * M)
        = ∑ ω ∈ Ω.filter (fun ω => 3 * M ≤ ∑ j, X (ω j)), Real.exp (3 * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Ω.filter (fun ω => 3 * M ≤ ∑ j, X (ω j)), Real.exp (∑ j, X (ω j)) := by
          apply Finset.sum_le_sum; intro ω hω
          exact Real.exp_le_exp.2 (Finset.mem_filter.1 hω).2
      _ ≤ ∑ ω ∈ Ω, Real.exp (∑ j, X (ω j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have hprod : ∑ ω ∈ Ω, Real.exp (∑ j, X (ω j)) = (∑ a ∈ Ω1, Real.exp (X a)) ^ T := by
    simp_rw [Real.exp_sum]
    simp only [Ω]
    rw [Finset.sum_prod_piFinset Ω1 (fun _ a => Real.exp (X a))]; simp
  have hsum : ∑ a ∈ Ω1, Real.exp (X a) ≤ Ω1.card * Real.exp (2 * μ) := by
    calc ∑ a ∈ Ω1, Real.exp (X a) ≤ ∑ a ∈ Ω1, (1 + 2 * X a) :=
          Finset.sum_le_sum fun a ha => exp_le_one_add_two (hX0 a ha) (hX1 a ha)
      _ = Ω1.card + 2 * ∑ a ∈ Ω1, X a := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
      _ ≤ Ω1.card * (1 + 2 * μ) := by nlinarith
      _ ≤ Ω1.card * Real.exp (2 * μ) := by
          gcongr; linarith [Real.add_one_le_exp (2 * μ)]
  have hpow : (∑ a ∈ Ω1, Real.exp (X a)) ^ T ≤ (Ω1.card : ℝ) ^ T * Real.exp (2 * M) := by
    calc (∑ a ∈ Ω1, Real.exp (X a)) ^ T ≤ (Ω1.card * Real.exp (2 * μ)) ^ T :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hsum T
      _ = (Ω1.card : ℝ) ^ T * Real.exp (T * (2 * μ)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
      _ ≤ (Ω1.card : ℝ) ^ T * Real.exp (2 * M) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
  have h3 := key.trans (hprod ▸ hpow)
  have he : Real.exp (-M) * Real.exp (3 * M) = Real.exp (2 * M) := by
    rw [← Real.exp_add]; ring_nf
  rw [← mul_le_mul_iff_of_pos_right (Real.exp_pos (3 * M)), mul_assoc, he]
  exact h3

/-- The probability that `T` i.i.d. samples all miss an event. -/
lemma miss_count {α : Type} [DecidableEq α] (Ω1 : Finset α) (T : ℕ) (P : α → Prop)
    [DecidablePred P] :
    ((Fintype.piFinset fun _ : Fin T => Ω1).filter fun ω => ∀ j, ¬ P (ω j)).card =
      ((Ω1.filter fun a => ¬ P a).card) ^ T := by
  have : ((Fintype.piFinset fun _ : Fin T => Ω1).filter fun ω => ∀ j, ¬ P (ω j)) =
      Fintype.piFinset fun _ : Fin T => Ω1.filter fun a => ¬ P a := by
    ext ω; simp [Fintype.mem_piFinset, forall_and]
  rw [this, Fintype.card_piFinset]; simp

lemma miss_bound {α : Type} [DecidableEq α] (Ω1 : Finset α) (T : ℕ) (P : α → Prop)
    [DecidablePred P] (p0 : ℝ) (hp : p0 * Ω1.card ≤ (Ω1.filter P).card) (K : ℝ)
    (hT : K ≤ p0 * T) :
    (((Fintype.piFinset fun _ : Fin T => Ω1).filter fun ω => ∀ j, ¬ P (ω j)).card : ℝ) ≤
      (Ω1.card : ℝ) ^ T * Real.exp (-K) := by
  rw [miss_count]
  have hc : ((Ω1.filter fun a => ¬ P a).card : ℝ) = Ω1.card - (Ω1.filter P).card := by
    have := Finset.card_filter_add_card_filter_not (s := Ω1) P
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
  push_cast; rw [hc]
  have hle : ((Ω1.filter P).card : ℝ) ≤ Ω1.card := by exact_mod_cast Finset.card_filter_le _ _
  have h0 : (0 : ℝ) ≤ Ω1.card := by positivity
  calc ((Ω1.card : ℝ) - (Ω1.filter P).card) ^ T ≤ ((Ω1.card : ℝ) * Real.exp (-p0)) ^ T := by
        apply pow_le_pow_left₀ (by linarith)
        nlinarith [Real.add_one_le_exp (-p0)]
    _ = (Ω1.card : ℝ) ^ T * Real.exp (-(p0 * T)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    _ ≤ (Ω1.card : ℝ) ^ T * Real.exp (-K) := by
        gcongr



lemma xorStr_assoc {k : ℕ} (x u w : BinStr k) :
    xorStr x (xorStr u w) = xorStr (xorStr x u) w := by
  funext i; simp [xorStr]

/-- Splitting a uniform `z` into its parts on `B` and off `B`. -/
lemma sum_split {k : ℕ} (B : Finset (Fin k)) (G : BinStr k → ℝ) :
    ∑ z, G z = ∑ u ∈ (univ.filter fun u : BinStr k => ∀ i, i ∉ B → u i = false),
      ∑ w ∈ (univ.filter fun w : BinStr k => ∀ i ∈ B, w i = false), G (xorStr u w) := by
  classical
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (fun z => ((fun i => if i ∈ B then z i else false),
      (fun i => if i ∈ B then false else z i))) (fun p => xorStr p.1 p.2)
  · intro z _
    simp only [mem_product, mem_filter, mem_univ, true_and]
    constructor
    · intro i hi; simp [hi]
    · intro i hi; simp [hi]
  · intro p _; exact mem_univ _
  · intro z _
    funext i; by_cases hi : i ∈ B <;> simp [xorStr, hi]
  · intro p hp
    have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    simp only [mem_filter, mem_univ, true_and] at hp'
    replace hp := hp'
    ext i
    · by_cases hi : i ∈ B
      · simp [xorStr, hi, hp.2 i hi]
      · simp [xorStr, hi, hp.1 i hi]
    · by_cases hi : i ∈ B
      · simp [hi, hp.2 i hi]
      · simp [xorStr, hi, hp.1 i hi]
  · intro z _
    congr 1
    funext i; by_cases hi : i ∈ B <;> simp [xorStr, hi]

/-- If every off-`B` average of `f(x' ⊕ ·)` is at most `q`, then the uniform sum of `f(x ⊕ ·)`
is at most `2^k q`. -/
lemma sum_le_of_offAverage {k : ℕ} (B : Finset (Fin k)) (f : BinStr k → ℝ) (q : ℝ)
    (hq : ∀ x', offAverage B (fun w => f (xorStr x' w)) ≤ q) (x : BinStr k) :
    ∑ z, f (xorStr x z) ≤ 2 ^ k * q := by
  classical
  set U := (univ.filter fun u : BinStr k => ∀ i, i ∉ B → u i = false)
  set Z := (univ.filter fun w : BinStr k => ∀ i ∈ B, w i = false)
  have hZ : 0 < Z.card := Finset.card_pos.2 ⟨fun _ => false, by simp [Z]⟩
  have hcard : (U.card : ℝ) * Z.card = 2 ^ k := by
    have := sum_split B (fun _ => (1 : ℝ))
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    simp only [U, Z]; push_cast at this ⊢; linarith
  rw [sum_split B]
  calc ∑ u ∈ U, ∑ w ∈ Z, f (xorStr x (xorStr u w))
      = ∑ u ∈ U, (Z.card : ℝ) * offAverage B (fun w => f (xorStr (xorStr x u) w)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold offAverage
        rw [mul_div_cancel₀ _ (by exact_mod_cast hZ.ne')]
        exact Finset.sum_congr rfl fun w _ => by rw [xorStr_assoc]
    _ ≤ ∑ u ∈ U, (Z.card : ℝ) * q :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hq _) (by positivity)
    _ = 2 ^ k * q := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, hcard]




open Classical in
lemma block_count {k A : ℕ} {a' : ℝ} (ha' : a' * k = A) (y : QueryStr k)
    (hy : 2 * (specified y).card = k) (B : Finset (Fin k))
    (hD : (specified y \ B).card = 2 * A) :
    (2 * A).choose A * 2 ^ (k - 2 * A) ≤
      (univ.filter fun z : BinStr k => flipQ y z ∈ structuredCols k a' B).card := by
  classical
  set D := specified y \ B with hDdef
  let yb : Fin k → Bool := fun i => (y i).getD false
  let f : Finset (Fin k) × Finset (Fin k) → BinStr k := fun p i =>
    if i ∈ D then xor (yb i) (decide (i ∈ p.1)) else decide (i ∈ p.2)
  have hcard : (D.powersetCard A ×ˢ (univ \ D).powerset).card = (2 * A).choose A * 2 ^ (k - 2 * A) := by
    rw [card_product, card_powersetCard, hD, card_powerset, card_univ_sdiff, hD, Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have hp' := Finset.mem_product.1 hp
    rw [mem_powersetCard] at hp'
    rw [mem_powerset] at hp'
    obtain ⟨⟨hTD, hTc⟩, hE⟩ := hp'
    refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    -- key: on `D`, the flipped bit is membership in `T`
    have htrue : (univ.filter fun i => i ∉ B ∧ flipQ y (f p) i = some true) = p.1 := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hiB, hi⟩
        cases hyi : y i with
        | none => simp [flipQ, hyi] at hi
        | some v =>
          have hiD : i ∈ D := by simp [hDdef, specified, hyi, hiB]
          simp [flipQ, hyi, f, hiD, yb] at hi
          exact hi
      · intro hiT
        have hiD := hTD hiT
        have hiD' := hiD
        simp only [hDdef, mem_sdiff, specified, mem_filter, mem_univ, true_and] at hiD'
        refine ⟨hiD'.2, ?_⟩
        cases hyi : y i with
        | none => exact absurd hyi hiD'.1
        | some v => simp [flipQ, hyi, f, hiD, yb, hiT]
    have hfalse : (univ.filter fun i => i ∉ B ∧ flipQ y (f p) i = some false) = D \ p.1 := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨hiB, hi⟩
        cases hyi : y i with
        | none => simp [flipQ, hyi] at hi
        | some v =>
          have hiD : i ∈ D := by simp [hDdef, specified, hyi, hiB]
          simp [flipQ, hyi, f, hiD, yb] at hi
          exact ⟨hiD, hi⟩
      · rintro ⟨hiD, hiT⟩
        have hiD' := hiD
        simp only [hDdef, mem_sdiff, specified, mem_filter, mem_univ, true_and] at hiD'
        refine ⟨hiD'.2, ?_⟩
        cases hyi : y i with
        | none => exact absurd hyi hiD'.1
        | some v => simp [flipQ, hyi, f, hiD, yb, hiT]
    show 2 * (specified (flipQ y (f p))).card = k ∧ _ ∧ _
    refine ⟨by rw [specified_flipQ]; exact hy, ?_, ?_⟩
    · rw [htrue, hTc, ha']
    · rw [hfalse, card_sdiff_of_subset hTD, hTc, hD, ha', show 2 * A - A = A by omega]
  · intro p hp q hq hpq
    have hp' := Finset.mem_product.1 hp
    have hq' := Finset.mem_product.1 hq
    rw [mem_powersetCard, mem_powerset] at hp' hq'
    have h1 : p.1 = q.1 := by
      ext i
      by_cases hiD : i ∈ D
      · have := congrFun hpq i
        simp only [f, hiD, if_true] at this
        revert this; cases yb i <;> simp
      · exact ⟨fun h => absurd (hp'.1.1 h) hiD, fun h => absurd (hq'.1.1 h) hiD⟩
    have h2 : p.2 = q.2 := by
      ext i
      by_cases hiD : i ∈ D
      · constructor
        · intro h; exact absurd hiD (mem_sdiff.1 (hp'.2 h)).2
        · intro h; exact absurd hiD (mem_sdiff.1 (hq'.2 h)).2
      · have := congrFun hpq i
        simp only [f, hiD, if_false] at this
        simpa using this
    exact Prod.ext h1 h2

lemma B_count {k A Bn : ℕ} (S : Finset (Fin k)) (hS : 2 * S.card = k) (h1 : 2 * A ≤ k / 2)
    (h2 : k / 2 ≤ Bn + 2 * A) (h3 : Bn + 2 * A ≤ k) :
    (k / 2).choose (2 * A) * (k / 2).choose (k - Bn - 2 * A) ≤
      ((univ.powersetCard Bn).filter fun B : Finset (Fin k) => (S \ B).card = 2 * A).card := by
  classical
  have hSc : S.card = k / 2 := by omega
  have hSc' : (univ \ S).card = k / 2 := by rw [card_univ_sdiff, Fintype.card_fin]; omega
  have hcard : (S.powersetCard (k / 2 - 2 * A) ×ˢ (univ \ S).powersetCard (Bn + 2 * A - k / 2)).card
      = (k / 2).choose (2 * A) * (k / 2).choose (k - Bn - 2 * A) := by
    rw [card_product, card_powersetCard, card_powersetCard, hSc, hSc',
      Nat.choose_symm h1, show k - Bn - 2 * A = k / 2 - (Bn + 2 * A - k / 2) by omega,
      Nat.choose_symm (by omega)]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun p => p.1 ∪ p.2)
  · intro p hp
    have hp' := Finset.mem_product.1 hp
    rw [mem_powersetCard, mem_powersetCard] at hp'
    obtain ⟨⟨hU, hUc⟩, ⟨hV, hVc⟩⟩ := hp'
    have hdisj : Disjoint p.1 p.2 := by
      rw [Finset.disjoint_left]; intro i hi hi2
      exact (mem_sdiff.1 (hV hi2)).2 (hU hi)
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
      rw [card_union_of_disjoint hdisj, hUc, hVc]; omega
    · have : S \ (p.1 ∪ p.2) = S \ p.1 := by
        ext i; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h' (Or.inl h'')⟩
        · rintro ⟨h, h'⟩
          refine ⟨h, fun h'' => h''.elim h' fun h3 => (mem_sdiff.1 (hV h3)).2 h⟩
      rw [this, card_sdiff_of_subset hU, hUc, hSc]; omega
  · intro p hp q hq hpq
    have hp' := Finset.mem_product.1 hp
    have hq' := Finset.mem_product.1 hq
    rw [mem_powersetCard, mem_powersetCard] at hp' hq'
    have hpq' : p.1 ∪ p.2 = q.1 ∪ q.2 := hpq
    have e1 : ∀ r : Finset (Fin k) × Finset (Fin k), r.1 ⊆ S → r.2 ⊆ univ \ S →
        (r.1 ∪ r.2) ∩ S = r.1 ∧ (r.1 ∪ r.2) \ S = r.2 := by
      intro r h1 h2
      constructor
      · ext i; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h, hs⟩
          · exact h
          · exact absurd hs (mem_sdiff.1 (h2 h)).2
        · intro h; exact ⟨Or.inl h, h1 h⟩
      · ext i; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h | h, hs⟩
          · exact absurd (h1 h) hs
          · exact h
        · intro h; exact ⟨Or.inr h, (mem_sdiff.1 (h2 h)).2⟩
    have ep := e1 p hp'.1.1 hp'.2.1
    have eq := e1 q hq'.1.1 hq'.2.1
    exact Prod.ext (by rw [← ep.1, ← eq.1, hpq']) (by rw [← ep.2, ← eq.2, hpq'])

open Classical in
lemma cover_count {k A Bn : ℕ} {a' : ℝ} (ha' : a' * k = A) (y : QueryStr k)
    (hy : 2 * (specified y).card = k) (h1 : 2 * A ≤ k / 2) (h2 : k / 2 ≤ Bn + 2 * A)
    (h3 : Bn + 2 * A ≤ k) :
    (k / 2).choose (2 * A) * (k / 2).choose (k - Bn - 2 * A) * ((2 * A).choose A * 2 ^ (k - 2 * A)) ≤
      ((univ.powersetCard Bn ×ˢ (univ : Finset (BinStr k))).filter
        (fun p => flipQ y p.2 ∈ structuredCols k a' p.1)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  have hsplit : ∀ B : Finset (Fin k), (∑ z : BinStr k,
      if flipQ y z ∈ structuredCols k a' B then 1 else 0) =
      (univ.filter fun z : BinStr k => flipQ y z ∈ structuredCols k a' B).card := by
    intro B; rw [Finset.card_filter]
  simp_rw [hsplit]
  set 𝓑 := (univ.powersetCard Bn).filter fun B : Finset (Fin k) => (specified y \ B).card = 2 * A
  calc (k / 2).choose (2 * A) * (k / 2).choose (k - Bn - 2 * A) * ((2 * A).choose A * 2 ^ (k - 2 * A))
      ≤ 𝓑.card * ((2 * A).choose A * 2 ^ (k - 2 * A)) :=
        Nat.mul_le_mul_right _ (B_count _ hy h1 h2 h3)
    _ ≤ ∑ B ∈ 𝓑, (univ.filter fun z : BinStr k => flipQ y z ∈ structuredCols k a' B).card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun B hB => block_count ha' y hy B (Finset.mem_filter.1 hB).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)


end S38

open SubsetSumPartialMatch.SubsetSum Finset

namespace S38

noncomputable def trivCC (I J Z : Type) : ColoredCircuit I J Z :=
  { Mid := Empty, midFintype := inferInstance, L := 0, R := 0, color := fun e => e.elim }

lemma card_PMCol_le (k : ℕ) : Fintype.card (PMCol k (1 / 2)) ≤ 3 ^ k := by
  calc Fintype.card (PMCol k (1 / 2)) ≤ Fintype.card (QueryStr k) := Fintype.card_subtype_le _
    _ = 3 ^ k := by simp [QueryStr, Fintype.card_fun]

lemma exp_big (k : ℕ) (hk : 4 ≤ k) :
    (3 : ℝ) ^ k + 2 ^ k * ((k : ℝ) + 1) ^ 2 < Real.exp ((k : ℝ) ^ 2) := by
  have h1 : (3 : ℝ) ^ k ≤ 2 ^ (2 * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h2 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : (2 : ℝ) ^ (2 * k) + 2 ^ k * ((k : ℝ) + 1) ^ 2 ≤ 2 ^ (3 * k + 1) := by
    have e1 : (2 : ℝ) ^ (3 * k + 1) = 2 * (2 ^ k * (2 ^ k) ^ 2) := by ring
    have e2 : (2 : ℝ) ^ (2 * k) ≤ 2 ^ k * (2 ^ k) ^ 2 := by
      rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e3 : ((k : ℝ) + 1) ^ 2 ≤ (2 ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [e1]; nlinarith [pow_pos (two_pos (α := ℝ)) k]
  have h4 : (2 : ℝ) ^ (3 * k + 1) < 2 ^ (k ^ 2) :=
    pow_lt_pow_right₀ (by norm_num) (by nlinarith)
  have h5 : (2 : ℝ) ^ (k ^ 2) ≤ Real.exp ((k : ℝ) ^ 2) := by
    have : Real.exp ((k : ℝ) ^ 2) = Real.exp 1 ^ (k ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  linarith

lemma sup_le_real {α : Type} [Fintype α] (f : α → ℕ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ a, (f a : ℝ) ≤ R) : ((univ.sup f : ℕ) : ℝ) ≤ R := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Finset.univ_eq_empty, hR]
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup univ univ_nonempty f
    rw [ha]; exact h a

lemma floor_half (k : ℕ) (hk : Even k) : ⌊(1 / 2 : ℝ) * k⌋₊ = k / 2 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show (1 / 2 : ℝ) * ((m + m : ℕ) : ℝ) = (m : ℝ) by push_cast; ring, Nat.floor_natCast]
  omega

open Classical in
lemma core {k A Bn : ℕ} {a' : ℝ} (hk : Even k) (hk4 : 4 ≤ k) (hka : a' * k = A) (hA : 0 < A)
    (h1 : 2 * A ≤ k / 2) (h2 : k / 2 ≤ Bn + 2 * A) (h3 : Bn + 2 * A ≤ k)
    (Nf qf Rf : ℝ × ℝ → ℝ) (hN : ∀ ζ, 0 < Nf ζ) (hq : ∀ ζ, 0 ≤ qf ζ) (hR : ∀ ζ, 0 ≤ Rf ζ)
    (g : ℝ × ℝ → ℝ × ℝ) (hg : Function.Injective g)
    (Cs : ∀ B : Finset (Fin k), ColoredCircuit (BinStr k) (structuredCols k a' B) (ℝ × ℝ))
    (hCs : ∀ B : Finset (Fin k), B.card = Bn →
      (Cs B).toLinCircuit.Computes (pmRestrict (structuredCols k a' B)) ∧
      ∀ ζ ∈ (Cs B).colors, ζ ∈ colorDomain a' ∧ (∃ u : ℕ, ζ.1 * k = u) ∧ (∃ v : ℕ, ζ.2 * k = v) ∧
        (((Cs B).part ζ).degL : ℝ) ≤ Nf ζ ∧
        (∀ x : BinStr k, offAverage B (fun z => (((Cs B).part ζ).degLAt (xorStr x z) : ℝ)) ≤
          qf ζ) ∧
        (((Cs B).part ζ).degR : ℝ) ≤ Rf ζ) :
    ∃ C : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) (ℝ × ℝ),
      C.toLinCircuit.Computes (pm k (1 / 2)) ∧ C.colors.card ≤ (k + 1) ^ 2 ∧
      ∀ ζ' ∈ C.colors, ∃ ζ ∈ colorDomain a', ζ' = g ζ ∧
        ((C.part ζ').degL : ℝ) ≤ 3 * (((k : ℝ) ^ 2 *
          (((k.choose Bn * 2 ^ k : ℕ) : ℝ) / ((k / 2).choose (2 * A) *
            (k / 2).choose (k - Bn - 2 * A) * ((2 * A).choose A * 2 ^ (k - 2 * A)) : ℕ)) + 1) *
              qf ζ + (k : ℝ) ^ 2 * Nf ζ) ∧
        ((C.part ζ').degR : ℝ) ≤ Rf ζ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : k / 2 * 2 = k := Nat.div_two_mul_two_of_even hk
  set Ω1 : Finset (Finset (Fin k) × BinStr k) := univ.powersetCard Bn ×ˢ univ with hΩ1
  have hΩ1c : Ω1.card = k.choose Bn * 2 ^ k := by
    simp [Ω1, card_product, card_powersetCard, Fintype.card_fun]
  have hΩ1pos : 0 < Ω1.card := by rw [hΩ1c]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hmemΩ1 : ∀ p ∈ Ω1, p.1.card = Bn := fun p hp =>
    (mem_powersetCard.1 (mem_product.1 hp).1).2
  set Cp : ℕ := (k / 2).choose (2 * A) * (k / 2).choose (k - Bn - 2 * A) *
    ((2 * A).choose A * 2 ^ (k - 2 * A)) with hCpdef
  have hCp : 0 < Cp := by
    apply Nat.mul_pos (Nat.mul_pos (Nat.choose_pos h1) (Nat.choose_pos (by omega)))
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  set Xr : ℝ := ((k.choose Bn * 2 ^ k : ℕ) : ℝ) / (Cp : ℝ) with hXr
  have hXr0 : 0 ≤ Xr := by positivity
  set p0 : ℝ := (Cp : ℝ) / Ω1.card with hp0
  have hp0X : p0 * Xr = 1 := by
    rw [hp0, hXr, ← hΩ1c]
    have : (Ω1.card : ℝ) ≠ 0 := by exact_mod_cast hΩ1pos.ne'
    have : (Cp : ℝ) ≠ 0 := by exact_mod_cast hCp.ne'
    field_simp
  set T : ℕ := ⌈(k : ℝ) ^ 2 * Xr⌉₊ with hT
  have hT1 : (T : ℝ) ≤ (k : ℝ) ^ 2 * Xr + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hT2 : (k : ℝ) ^ 2 ≤ p0 * T := by
    have := Nat.le_ceil ((k : ℝ) ^ 2 * Xr)
    have hp0pos : 0 ≤ p0 := by positivity
    calc (k : ℝ) ^ 2 = p0 * ((k : ℝ) ^ 2 * Xr) := by rw [mul_left_comm, hp0X, mul_one]
      _ ≤ p0 * T := mul_le_mul_of_nonneg_left this hp0pos
  -- the grid of possible colors
  set G : Finset (ℝ × ℝ) := (range (k + 1) ×ˢ range (k + 1)).image
    fun uv => ((uv.1 : ℝ) / k, (uv.2 : ℝ) / k) with hG
  have hGc : G.card ≤ (k + 1) ^ 2 := by
    refine card_image_le.trans ?_
    simp [card_product, sq]
  have hcolG : ∀ B : Finset (Fin k), B.card = Bn → ∀ ζ ∈ (Cs B).colors, ζ ∈ G := by
    intro B hB ζ hζ
    obtain ⟨hdom, ⟨u, hu⟩, ⟨v, hv⟩, -⟩ := (hCs B hB).2 ζ hζ
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hdom
    have hu' : (u : ℝ) ≤ k := by
      rw [← hu]
      have : ζ.1 * k ≤ 2 * a' * k := mul_le_mul_of_nonneg_right hd2 hkpos.le
      have h1' : (2 * A : ℝ) ≤ k := by exact_mod_cast (show 2 * A ≤ k by omega)
      nlinarith
    have hv' : (v : ℝ) ≤ k := by
      rw [← hv]
      have : ζ.2 * k ≤ 2 * (2 * a') * k := by
        apply mul_le_mul_of_nonneg_right _ hkpos.le; linarith
      have h1' : (4 * A : ℝ) ≤ k := by exact_mod_cast (show 4 * A ≤ k by omega)
      nlinarith
    rw [hG, mem_image]
    refine ⟨(u, v), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      constructor
      · have : u ≤ k := by exact_mod_cast hu'
        omega
      · have : v ≤ k := by exact_mod_cast hv'
        omega
    · ext
      · simp only; rw [← hu]; field_simp
      · simp only; rw [← hv]; field_simp
  -- bad events
  let cov : PMCol k (1 / 2) → Finset (Fin k) × BinStr k → Prop :=
    fun y p => flipQ y.1 p.2 ∈ structuredCols k a' p.1
  let Xf : BinStr k → ℝ × ℝ → Finset (Fin k) × BinStr k → ℝ :=
    fun x ζ p => (((Cs p.1).part ζ).degLAt (xorStr x p.2) : ℝ) / Nf ζ
  let M : ℝ × ℝ → ℝ := fun ζ => T * (qf ζ / Nf ζ) + (k : ℝ) ^ 2
  have hMk : ∀ ζ, (k : ℝ) ^ 2 ≤ M ζ := fun ζ => by
    have : 0 ≤ (T : ℝ) * (qf ζ / Nf ζ) := mul_nonneg (by positivity) (div_nonneg (hq ζ) (hN ζ).le)
    simp only [M]; linarith
  set Ω := Fintype.piFinset fun _ : Fin T => Ω1 with hΩ
  have hΩc : (Ω.card : ℝ) = (Ω1.card : ℝ) ^ T := by
    rw [hΩ, Fintype.card_piFinset]; simp
  have hmiss : ∀ y : PMCol k (1 / 2),
      ((Ω.filter fun ω => ∀ j, ¬ cov y (ω j)).card : ℝ) ≤ (Ω1.card : ℝ) ^ T * Real.exp (-(k : ℝ) ^ 2) := by
    intro y
    refine miss_bound Ω1 T (cov y) p0 ?_ ((k : ℝ) ^ 2) hT2
    have hy : 2 * (specified y.1).card = k := by
      rw [y.2, floor_half k hk]; exact Nat.two_mul_div_two_of_even hk
    have := cover_count hka y.1 hy h1 h2 h3
    rw [hp0, div_mul_cancel₀ _ (by exact_mod_cast hΩ1pos.ne')]
    exact_mod_cast this
  have hheavy : ∀ x ζ, ((Ω.filter fun ω => 3 * M ζ ≤ ∑ j, Xf x ζ (ω j)).card : ℝ) ≤
      (Ω1.card : ℝ) ^ T * Real.exp (-(k : ℝ) ^ 2) := by
    intro x ζ
    refine (chernoff_count Ω1 T (Xf x ζ) ?_ ?_ (qf ζ / Nf ζ) (M ζ)
      (div_nonneg (hq ζ) (hN ζ).le) ?_ (le_add_of_nonneg_right (by positivity))).trans ?_
    · intro p _; exact div_nonneg (by positivity) (hN ζ).le
    · intro p hp
      rw [div_le_one (hN ζ)]
      by_cases hζ : ζ ∈ (Cs p.1).colors
      · refine le_trans ?_ ((hCs p.1 (hmemΩ1 p hp)).2 ζ hζ).2.2.2.1
        exact_mod_cast Finset.le_sup (f := ((Cs p.1).part ζ).degLAt) (mem_univ _)
      · rw [part_degLAt_eq_zero _ _ _ hζ]; simp; exact (hN ζ).le
    · -- mean bound
      rw [hΩ1, Finset.sum_product]
      have hB : ∀ B ∈ univ.powersetCard Bn, ∑ z : BinStr k, Xf x ζ (B, z) ≤ 2 ^ k * (qf ζ / Nf ζ) := by
        intro B hB
        have hBc : B.card = Bn := (mem_powersetCard.1 hB).2
        simp only [Xf]
        rw [← Finset.sum_div, div_le_iff₀ (hN ζ)]
        have := sum_le_of_offAverage B (fun w => (((Cs B).part ζ).degLAt w : ℝ)) (qf ζ) ?_ x
        · calc _ ≤ 2 ^ k * qf ζ := this
            _ = _ := by field_simp [(hN ζ).ne']
        · intro x'
          by_cases hζ : ζ ∈ (Cs B).colors
          · exact ((hCs B hBc).2 ζ hζ).2.2.2.2.1 x'
          · simp only [part_degLAt_eq_zero _ _ _ hζ]
            simp [offAverage, hq ζ]
      calc ∑ B ∈ univ.powersetCard Bn, ∑ z : BinStr k, Xf x ζ (B, z)
          ≤ ∑ B ∈ univ.powersetCard Bn, 2 ^ k * (qf ζ / Nf ζ) := Finset.sum_le_sum hB
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, ← hΩ1, hΩ1c]; push_cast
          rw [card_powersetCard]; simp; ring
    · gcongr; exact hMk ζ
  -- union bound: a good sample exists
  have hgood : ∃ ω ∈ Ω, (∀ y : PMCol k (1 / 2), ∃ j, cov y (ω j)) ∧
      ∀ x, ∀ ζ ∈ G, ∑ j, Xf x ζ (ω j) < 3 * M ζ := by
    by_contra hcon
    have hsub : Ω ⊆ (univ.biUnion fun y => Ω.filter fun ω => ∀ j, ¬ cov y (ω j)) ∪
        (univ.biUnion fun x => G.biUnion fun ζ => Ω.filter fun ω => 3 * M ζ ≤ ∑ j, Xf x ζ (ω j)) := by
      intro ω hω
      by_cases hc : ∀ y, ∃ j, cov y (ω j)
      · have : ¬ ∀ x, ∀ ζ ∈ G, ∑ j, Xf x ζ (ω j) < 3 * M ζ := fun h => hcon ⟨ω, hω, hc, h⟩
        push_neg at this
        obtain ⟨x, ζ, hζ, h⟩ := this
        apply mem_union_right
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨x, ζ, hζ, hω, h⟩
      · push_neg at hc
        obtain ⟨y, hy⟩ := hc
        apply mem_union_left
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨y, hω, hy⟩
    have hcard := card_le_card hsub
    have hcard' : (Ω.card : ℝ) ≤ ∑ y : PMCol k (1 / 2), ((Ω.filter fun ω => ∀ j, ¬ cov y (ω j)).card : ℝ) +
        ∑ x : BinStr k, ∑ ζ ∈ G, ((Ω.filter fun ω => 3 * M ζ ≤ ∑ j, Xf x ζ (ω j)).card : ℝ) := by
      have := hcard.trans (card_union_le _ _)
      have h1 := card_biUnion_le (s := (univ : Finset (PMCol k (1 / 2))))
        (t := fun y => Ω.filter fun ω => ∀ j, ¬ cov y (ω j))
      have h2 := card_biUnion_le (s := (univ : Finset (BinStr k)))
        (t := fun x => G.biUnion fun ζ => Ω.filter fun ω => 3 * M ζ ≤ ∑ j, Xf x ζ (ω j))
      have h3 : ∀ x : BinStr k, (G.biUnion fun ζ => Ω.filter fun ω => 3 * M ζ ≤ ∑ j, Xf x ζ (ω j)).card ≤
          ∑ ζ ∈ G, (Ω.filter fun ω => 3 * M ζ ≤ ∑ j, Xf x ζ (ω j)).card := fun x => card_biUnion_le
      have h4 := (Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (BinStr k))) => h3 x)
      exact_mod_cast this.trans (add_le_add h1 (h2.trans h4))
    set E := (Ω1.card : ℝ) ^ T * Real.exp (-(k : ℝ) ^ 2)
    have hb1 : ∑ y : PMCol k (1 / 2), ((Ω.filter fun ω => ∀ j, ¬ cov y (ω j)).card : ℝ) ≤ 3 ^ k * E := by
      refine (Finset.sum_le_sum fun y _ => hmiss y).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_PMCol_le k
    have hb2 : ∑ x : BinStr k, ∑ ζ ∈ G, ((Ω.filter fun ω => 3 * M ζ ≤ ∑ j, Xf x ζ (ω j)).card : ℝ) ≤
        2 ^ k * ((k : ℝ) + 1) ^ 2 * E := by
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ζ _ => hheavy x ζ).trans ?_
      rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hGc
    have hpos : (0 : ℝ) < (Ω1.card : ℝ) ^ T := by positivity
    have hexp := exp_big k hk4
    have : (Ω1.card : ℝ) ^ T ≤ (3 ^ k + 2 ^ k * ((k : ℝ) + 1) ^ 2) * E := by
      rw [← hΩc]; linarith
    have hE : (3 ^ k + 2 ^ k * ((k : ℝ) + 1) ^ 2) * E < (Ω1.card : ℝ) ^ T := by
      simp only [E]
      rw [Real.exp_neg, mul_comm ((Ω1.card : ℝ) ^ T), ← mul_assoc, ← div_eq_mul_inv]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.exp_pos _)]
      exact mul_lt_mul_of_pos_left hexp hpos |>.trans_eq' (by ring) |>.trans_le (le_of_eq (by ring))
    linarith
  obtain ⟨ω, hωΩ, hcovω, hheavyω⟩ := hgood
  have hωj : ∀ j, ω j ∈ Ω1 := fun j => Fintype.mem_piFinset.1 hωΩ j
  have hBj : ∀ j, (ω j).1.card = Bn := fun j => hmemΩ1 _ (hωj j)
  let σ : PMCol k (1 / 2) → Fin T := fun y => Classical.choose (hcovω y)
  have hσ : ∀ y : PMCol k (1 / 2), flipQ y.1 (ω (σ y)).2 ∈ structuredCols k a' (ω (σ y)).1 :=
    fun y => Classical.choose_spec (hcovω y)
  let C := combined (fun j => (ω j).1) (fun j => (ω j).2) (fun j => Cs (ω j).1) σ hσ g
  refine ⟨C, combined_computes _ _ _ _ _ _ (fun j => (hCs _ (hBj j)).1), ?_, ?_⟩
  · have hsub : C.colors ⊆ G.image g := by
      intro ζ' hζ'
      simp only [ColoredCircuit.colors, mem_image, mem_univ, true_and] at hζ'
      obtain ⟨m, rfl⟩ := hζ'
      apply mem_image_of_mem
      apply hcolG _ (hBj m.1)
      simp [ColoredCircuit.colors]
    exact (card_le_card hsub).trans (card_image_le.trans hGc)
  · intro ζ' hζ'
    obtain ⟨m, hm⟩ : ∃ m : C.Mid, C.color m = ζ' := by simpa [ColoredCircuit.colors] using hζ'
    set ζ := (Cs (ω m.1).1).color m.2 with hζdef
    have hζcol : ζ ∈ (Cs (ω m.1).1).colors := by simp [ColoredCircuit.colors, ζ]
    have hζ'eq : ζ' = g ζ := hm.symm
    have hdom := ((hCs _ (hBj m.1)).2 ζ hζcol).1
    have hζG := hcolG _ (hBj m.1) ζ hζcol
    refine ⟨ζ, hdom, hζ'eq, ?_, ?_⟩
    · unfold LinCircuit.degL
      apply sup_le_real _ _ (by
        have := hq ζ; have := hN ζ; have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * Xr + 1 := by positivity
        positivity)
      intro x
      have hdeg : ((C.part ζ').degLAt x : ℝ) = ∑ j, Nf ζ * Xf x ζ (ω j) := by
        rw [combined_degLAt]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Xf]
        rw [mul_div_cancel₀ _ (hN ζ).ne', part_degLAt]
        simp only [hζ'eq, hg.eq_iff]
        congr 2; ext e; simp
      rw [hdeg, ← Finset.mul_sum]
      have h3 := hheavyω x ζ hζG
      have hNz := hN ζ
      calc Nf ζ * ∑ j, Xf x ζ (ω j) ≤ Nf ζ * (3 * M ζ) := by gcongr
        _ = 3 * (T * qf ζ + (k : ℝ) ^ 2 * Nf ζ) := by
          simp only [M]; field_simp
        _ ≤ _ := by
          have := hq ζ
          gcongr
    · unfold LinCircuit.degR
      apply sup_le_real _ _ (hR ζ)
      intro y
      have hb : ((((Cs (ω (σ y)).1).part ζ).degRAt ⟨flipQ y.1 (ω (σ y)).2, hσ y⟩ : ℕ) : ℝ) ≤
          Rf ζ := by
        by_cases hζc : ζ ∈ (Cs (ω (σ y)).1).colors
        · refine le_trans ?_ ((hCs _ (hBj (σ y))).2 ζ hζc).2.2.2.2.2
          exact_mod_cast Finset.le_sup (f := ((Cs (ω (σ y)).1).part ζ).degRAt) (mem_univ _)
        · rw [part_degRAt_eq_zero _ _ _ hζc]; simpa using hR ζ
      refine le_trans (le_of_eq ?_) hb
      rw [combined_degRAt, part_degRAt]
      simp only [hζ'eq, hg.eq_iff]
      congr 2; ext e; simp

end S38

open SubsetSumPartialMatch.SubsetSum Finset

namespace S38

lemma unif_err (F : ℝ × ℝ → ℝ → ℝ) (hF : Continuous (fun q : (ℝ × ℝ) × ℝ => F q.1 q.2))
    (p : ℕ → ℝ × ℝ) (p0 : ℝ × ℝ) (hp : Filter.Tendsto p Filter.atTop (nhds p0)) :
    ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ k, ∀ s ∈ Set.Icc (1 : ℝ) 2, |F (p k) s - F p0 s| ≤ e k := by
  have hc : ∀ k, ContinuousOn (fun s => |F (p k) s - F p0 s|) (Set.Icc (1 : ℝ) 2) := by
    intro k
    apply Continuous.continuousOn
    exact ((hF.comp (Continuous.prodMk continuous_const continuous_id)).sub
      (hF.comp (Continuous.prodMk continuous_const continuous_id))).abs
  have hbdd : ∀ k, BddAbove ((fun s => |F (p k) s - F p0 s|) '' Set.Icc (1 : ℝ) 2) :=
    fun k => (isCompact_Icc.image_of_continuousOn (hc k)).bddAbove
  refine ⟨fun k => sSup ((fun s => |F (p k) s - F p0 s|) '' Set.Icc (1 : ℝ) 2), ?_, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hK : IsCompact (Metric.closedBall p0 1 ×ˢ Set.Icc (1 : ℝ) 2) :=
      (isCompact_closedBall p0 1).prod isCompact_Icc
    have hUC := hK.uniformContinuousOn_of_continuous hF.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ, hδ, hδ'⟩ := hUC (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hp) (min δ 1) (lt_min hδ one_pos)
    refine ⟨N, fun k hk => ?_⟩
    have hk' := hN k hk
    have hsup : sSup ((fun s => |F (p k) s - F p0 s|) '' Set.Icc (1 : ℝ) 2) ≤ ε / 2 := by
      apply csSup_le ((Set.nonempty_Icc.2 one_le_two).image _)
      rintro _ ⟨s, hs, rfl⟩
      have := hδ' (p k, s) ⟨Metric.mem_closedBall.2 (hk'.le.trans (min_le_right _ _)), hs⟩
        (p0, s) ⟨Metric.mem_closedBall_self zero_le_one, hs⟩
        (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hk'.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at this; exact this.le
    have hnn : 0 ≤ sSup ((fun s => |F (p k) s - F p0 s|) '' Set.Icc (1 : ℝ) 2) :=
      le_trans (abs_nonneg _) (le_csSup (hbdd k) ⟨1, ⟨le_rfl, one_le_two⟩, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  · intro k
    exact le_trans (abs_nonneg _) (le_csSup (hbdd k) ⟨1, ⟨le_rfl, one_le_two⟩, rfl⟩)
  · intro k s hs
    exact le_csSup (hbdd k) ⟨s, hs, rfl⟩

end S38

open SubsetSumPartialMatch.SubsetSum Finset

namespace S38

lemma hgen_two_one : hgen 2 1 = 2 := by
  simp [hgen, xlog2]; norm_num

lemma hgen_double {A : ℝ} (hA : 0 < A) : hgen (2 * A) A = 2 * A := by
  have := hgen_mul hA 2 1
  rw [hgen_two_one] at this
  rw [mul_comm 2 A, ← mul_one A, mul_assoc, one_mul]
  simpa using this

lemma xr_bound {k A Bn : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (hA : 0 < A)
    (h1 : 2 * A ≤ k / 2) (h2 : k / 2 ≤ Bn + 2 * A) (h3 : Bn + 2 * A ≤ k) :
    (((k.choose Bn * 2 ^ k : ℕ) : ℝ) / ((k / 2).choose (2 * A) *
      (k / 2).choose (k - Bn - 2 * A) * ((2 * A).choose A * 2 ^ (k - 2 * A)) : ℕ)) ≤
      ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (kappa ((A : ℝ) / k) ((Bn : ℝ) / k) * k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkk : k / 2 * 2 = k := Nat.div_two_mul_two_of_even hk
  have hk2 : ((k / 2 : ℕ) : ℝ) = (k : ℝ) / 2 := by
    obtain ⟨m, hm⟩ := hk; subst hm
    rw [show (m + m) / 2 = m by omega]; push_cast; ring
  have hsub : ((k - Bn - 2 * A : ℕ) : ℝ) = k - Bn - 2 * A := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hsub2 : ((k - 2 * A : ℕ) : ℝ) = k - 2 * A := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hD1 : 0 < (k / 2).choose (2 * A) := Nat.choose_pos h1
  have hD2 : 0 < (k / 2).choose (k - Bn - 2 * A) := Nat.choose_pos (by omega)
  have hD3 : 0 < (2 * A).choose A := Nat.choose_pos (by omega)
  have hden : (0 : ℝ) < (((k / 2).choose (2 * A) * (k / 2).choose (k - Bn - 2 * A) *
      ((2 * A).choose A * 2 ^ (k - 2 * A)) : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  -- exponent identity
  set E := kappa ((A : ℝ) / k) ((Bn : ℝ) / k)
  have e0 : hgen (k : ℝ) (Bn : ℝ) = k * binEntropy ((Bn : ℝ) / k) := by
    rw [binEntropy, ← hgen_mul hkpos]; congr 1 <;> field_simp
  have e1 : hgen ((k / 2 : ℕ) : ℝ) ((2 * A : ℕ) : ℝ) = k * hgen (1 / 2) (2 * ((A : ℝ) / k)) := by
    rw [← hgen_mul hkpos, hk2]; push_cast; congr 1 <;> field_simp
  have e2 : hgen ((k / 2 : ℕ) : ℝ) ((k - Bn - 2 * A : ℕ) : ℝ) =
      k * hgen (1 / 2) (1 - (Bn : ℝ) / k - 2 * ((A : ℝ) / k)) := by
    rw [← hgen_mul hkpos, hk2, hsub]; congr 1 <;> field_simp
  have e3 : hgen ((2 * A : ℕ) : ℝ) (A : ℝ) = 2 * A := by
    push_cast; exact hgen_double (by exact_mod_cast hA)
  have hexp : hgen (k : ℝ) (Bn : ℝ) + k = E * k + hgen ((k / 2 : ℕ) : ℝ) ((2 * A : ℕ) : ℝ) +
      hgen ((k / 2 : ℕ) : ℝ) ((k - Bn - 2 * A : ℕ) : ℝ) + hgen ((2 * A : ℕ) : ℝ) (A : ℝ) +
      ((k - 2 * A : ℕ) : ℝ) := by
    rw [e0, e1, e2, e3, hsub2]; simp only [E, kappa]; ring
  have two : (1 : ℝ) < 2 := one_lt_two
  have b0 := choose_le_hgen (n := k) (m := Bn) (by omega)
  have b1 := hgen_le_choose (n := k / 2) (m := 2 * A) h1
  have b2 := hgen_le_choose (n := k / 2) (m := k - Bn - 2 * A) (by omega)
  have b3 := hgen_le_choose (n := 2 * A) (m := A) (by omega)
  have hpoly : (((k / 2 : ℕ) : ℝ) + 1) * (((k / 2 : ℕ) : ℝ) + 1) * (((2 * A : ℕ) : ℝ) + 1) ≤
      ((k : ℝ) + 1) ^ 3 := by
    have : ((2 * A : ℕ) : ℝ) ≤ k := by exact_mod_cast (show 2 * A ≤ k by omega)
    rw [hk2]
    have h0 : (0 : ℝ) ≤ k := hkpos.le
    nlinarith [mul_nonneg h0 h0]
  calc (((k.choose Bn * 2 ^ k : ℕ) : ℝ))
      = (k.choose Bn : ℝ) * (2 : ℝ) ^ (k : ℝ) := by push_cast; rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ hgen (k : ℝ) (Bn : ℝ) * (2 : ℝ) ^ (k : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (E * k) * (2 : ℝ) ^ hgen ((k / 2 : ℕ) : ℝ) ((2 * A : ℕ) : ℝ) *
          (2 : ℝ) ^ hgen ((k / 2 : ℕ) : ℝ) ((k - Bn - 2 * A : ℕ) : ℝ) *
          (2 : ℝ) ^ hgen ((2 * A : ℕ) : ℝ) (A : ℝ) * (2 : ℝ) ^ (((k - 2 * A : ℕ) : ℝ)) := by
        rw [← Real.rpow_add two_pos, hexp, Real.rpow_add two_pos, Real.rpow_add two_pos,
          Real.rpow_add two_pos, Real.rpow_add two_pos]
    _ ≤ (2 : ℝ) ^ (E * k) * ((((k / 2 : ℕ) : ℝ) + 1) * ((k / 2).choose (2 * A))) *
          ((((k / 2 : ℕ) : ℝ) + 1) * ((k / 2).choose (k - Bn - 2 * A))) *
          ((((2 * A : ℕ) : ℝ) + 1) * ((2 * A).choose A)) * (2 : ℝ) ^ (((k - 2 * A : ℕ) : ℝ)) := by
        gcongr
    _ = ((((k / 2 : ℕ) : ℝ) + 1) * (((k / 2 : ℕ) : ℝ) + 1) * (((2 * A : ℕ) : ℝ) + 1)) *
          (2 : ℝ) ^ (E * k) * ((((k / 2).choose (2 * A) * (k / 2).choose (k - Bn - 2 * A) *
            ((2 * A).choose A * 2 ^ (k - 2 * A)) : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (E * k) * ((((k / 2).choose (2 * A) *
          (k / 2).choose (k - Bn - 2 * A) * ((2 * A).choose A * 2 ^ (k - 2 * A)) : ℕ) : ℝ)) := by
        gcongr

end S38

open SubsetSumPartialMatch.SubsetSum Finset

namespace S38

set_option maxHeartbeats 2000000 in
lemma step {k A Bn c : ℕ} {a b e1 e2 e3 : ℝ} (hk : Even k) (hk4 : 4 ≤ k) (hA : 0 < A)
    (hBn : k / 2 ≤ Bn) (h4 : 4 * A + Bn ≤ k)
    (H : ∀ B : Finset (Fin k), B.card = Bn →
      ∃ C : ColoredCircuit (BinStr k) (structuredCols k ((A : ℝ) / k) B) (ℝ × ℝ),
        C.toLinCircuit.Computes (pmRestrict (structuredCols k ((A : ℝ) / k) B)) ∧
        ∀ ζ ∈ C.colors, ζ ∈ colorDomain ((A : ℝ) / k) ∧ (∃ u : ℕ, ζ.1 * k = u) ∧
          (∃ v : ℕ, ζ.2 * k = v) ∧
          ((C.part ζ).degL : ℝ) ≤
            ((k : ℝ) + 1) ^ c * (2 : ℝ) ^ ((hgen (1 - (Bn : ℝ) / k) ζ.1 - 2 * ζ.1) * k) ∧
          (∀ x : BinStr k, offAverage B (fun z => ((C.part ζ).degLAt (xorStr x z) : ℝ)) ≤
            ((k : ℝ) + 1) ^ c *
              (2 : ℝ) ^ ((hgen (1 - (Bn : ℝ) / k) ζ.1 + hgen (2 * ζ.1) ζ.2 - 4 * ζ.1) * k)) ∧
          ((C.part ζ).degR : ℝ) ≤
            (2 : ℝ) ^ (((Bn : ℝ) / k - 1 / 2 + 2 * ((A : ℝ) / k) + hgen ((A : ℝ) / k) (ζ.1 - (A : ℝ) / k) +
              hgen ζ.1 (ζ.2 - ζ.1)) * k))
    (haa : (A : ℝ) / k ≤ a) (hbb : (Bn : ℝ) / k ≤ b) (haa' : a - (A : ℝ) / k ≤ 1 / k)
    (hκ : 4 * a < kappa a b)
    (he1 : 9 * ((k : ℝ) + 1) ^ (c + 5) ≤ (2 : ℝ) ^ (e1 * k))
    (he2 : kappa ((A : ℝ) / k) ((Bn : ℝ) / k) ≤ kappa a b + e2) (he2' : 0 ≤ e2)
    (he3 : ∀ s ∈ Set.Icc (1 : ℝ) 2,
      hgen (1 - (Bn : ℝ) / k) (s * ((A : ℝ) / k)) ≤ hgen (1 - b) (s * a) + e3)
    (hnn : 0 ≤ e1 + e2 + e3 + 8 / k) :
    ∃ C : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) (ℝ × ℝ),
      C.toLinCircuit.Computes (pm k (1 / 2)) ∧ C.colors.card ≤ (k + 1) ^ 2 ∧
      ∀ ζ ∈ C.colors, ζ ∈ colorDomain a ∧
        ((C.part ζ).degL : ℝ) ≤ (2 : ℝ) ^ ((VL a b ζ.1 ζ.2 + (e1 + e2 + e3 + 8 / k)) * k) ∧
        ((C.part ζ).degR : ℝ) ≤ (2 : ℝ) ^ ((VR a b ζ.1 ζ.2 + (e1 + e2 + e3 + 8 / k)) * k) := by
  classical
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set a' : ℝ := (A : ℝ) / k with ha'
  set b' : ℝ := (Bn : ℝ) / k with hb'
  have hka : a' * k = A := by rw [ha']; field_simp
  have hkb : b' * k = Bn := by rw [hb']; field_simp
  have ha'pos : 0 < a' := by rw [ha']; positivity
  have hk2 : k / 2 * 2 = k := Nat.div_two_mul_two_of_even hk
  -- the family of circuits
  let Cs : ∀ B : Finset (Fin k), ColoredCircuit (BinStr k) (structuredCols k a' B) (ℝ × ℝ) :=
    fun B => if h : B.card = Bn then Classical.choose (H B h) else trivCC _ _ _
  set ρ : ℝ := a / a' with hρ
  have hρpos : 0 < ρ := div_pos (ha'pos.trans_le haa) ha'pos
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ ha'pos]; linarith
  have hρa : ρ * a' = a := by rw [hρ]; field_simp
  let g : ℝ × ℝ → ℝ × ℝ := fun ζ => (ρ * ζ.1, ρ * ζ.2)
  have hg : Function.Injective g := by
    intro x y hxy
    simp only [g, Prod.mk.injEq] at hxy
    exact Prod.ext (mul_left_cancel₀ hρpos.ne' hxy.1) (mul_left_cancel₀ hρpos.ne' hxy.2)
  obtain ⟨C, hcomp, hcard, hcol⟩ := core (a' := a') (A := A) (Bn := Bn) hk hk4 hka hA (by omega) (by omega) (by omega)
    (fun ζ => ((k : ℝ) + 1) ^ c * (2 : ℝ) ^ ((hgen (1 - b') ζ.1 - 2 * ζ.1) * k))
    (fun ζ => ((k : ℝ) + 1) ^ c *
      (2 : ℝ) ^ ((hgen (1 - b') ζ.1 + hgen (2 * ζ.1) ζ.2 - 4 * ζ.1) * k))
    (fun ζ => (2 : ℝ) ^ ((b' - 1 / 2 + 2 * a' + hgen a' (ζ.1 - a') + hgen ζ.1 (ζ.2 - ζ.1)) * k))
    (fun ζ => by positivity) (fun ζ => by positivity) (fun ζ => by positivity) g hg Cs (fun B h => by
      have := Classical.choose_spec (H B h)
      dsimp only [Cs]; rw [dif_pos h]; exact this)
  refine ⟨C, hcomp, hcard, ?_⟩
  intro ζ' hζ'
  obtain ⟨ζ, hζD, rfl, hL, hR⟩ := hcol ζ' hζ'
  obtain ⟨hμ1, hμ2, hθ1, hθ2⟩ := hζD
  set μ := ζ.1
  set θ := ζ.2
  have hgζ : g ζ = (ρ * μ, ρ * θ) := rfl
  rw [hgζ]
  have hμpos : 0 < μ := ha'pos.trans_le hμ1
  have two1 : (1 : ℝ) ≤ 2 := one_le_two
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show a ≤ ρ * μ; nlinarith
  · show ρ * μ ≤ 2 * a; nlinarith
  · show ρ * μ ≤ ρ * θ; nlinarith
  · show ρ * θ ≤ 2 * (ρ * μ); nlinarith
  · -- left degree
    have hXr := xr_bound (k := k) (A := A) (Bn := Bn) hk hk4 hA (by omega) (by omega) (by omega)
    set Xr := (((k.choose Bn * 2 ^ k : ℕ) : ℝ) / ((k / 2).choose (2 * A) *
      (k / 2).choose (k - Bn - 2 * A) * ((2 * A).choose A * 2 ^ (k - 2 * A)) : ℕ))
    set Xe := (hgen (1 - b') μ + hgen (2 * μ) θ - 4 * μ) * k
    have hh2 : 0 ≤ hgen (2 * μ) θ := hgen_nonneg (by linarith) hθ2
    have hκpos : 0 < kappa a b + e2 := by linarith
    have hXr2 : Xr ≤ ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((kappa a b + e2) * k) := by
      refine hXr.trans ?_
      gcongr
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ ((kappa a b + e2) * k) := Real.one_le_rpow two1 (by positivity)
    have hNf : ((k : ℝ) + 1) ^ c * (2 : ℝ) ^ ((hgen (1 - b') μ - 2 * μ) * k) ≤
        ((k : ℝ) + 1) ^ c * ((2 : ℝ) ^ Xe * (2 : ℝ) ^ ((kappa a b + e2) * k)) := by
      rw [← Real.rpow_add two_pos]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le two1 ?_) (by positivity)
      have hp : 0 ≤ hgen (2 * μ) θ - 2 * μ + (kappa a b + e2) := by linarith
      have := mul_nonneg hp hkpos.le
      simp only [Xe]; linear_combination this
    have hXrnn : 0 ≤ Xr := by positivity
    have hP : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ c := by positivity
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ Xe := by positivity
    have hbig : ((k : ℝ) ^ 2 * (((k : ℝ) + 1) ^ 3) + 1 + (k : ℝ) ^ 2) * 3 ≤ 9 * ((k : ℝ) + 1) ^ 5 := by
      have h0 : (0 : ℝ) ≤ k := hkpos.le
      have t1 : (1 : ℝ) ≤ k + 1 := by linarith
      have q1 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have q2 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 5 := pow_le_pow_right₀ t1 (by norm_num)
      have q3 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 5 := one_le_pow₀ t1
      have q4 : (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 5 := by
        calc (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 3 := by gcongr
          _ = ((k : ℝ) + 1) ^ 5 := by ring
      linarith
    have hstep1 : ((C.part (ρ * μ, ρ * θ)).degL : ℝ) ≤
        9 * ((k : ℝ) + 1) ^ (c + 5) * ((2 : ℝ) ^ Xe * (2 : ℝ) ^ ((kappa a b + e2) * k)) := by
      refine hL.trans ?_
      have e : (9 : ℝ) * ((k : ℝ) + 1) ^ (c + 5) = 9 * ((k : ℝ) + 1) ^ 5 * ((k : ℝ) + 1) ^ c := by
        ring
      rw [e]
      calc 3 * (((k : ℝ) ^ 2 * Xr + 1) * (((k : ℝ) + 1) ^ c * (2 : ℝ) ^ Xe) +
              (k : ℝ) ^ 2 * (((k : ℝ) + 1) ^ c * (2 : ℝ) ^ ((hgen (1 - b') μ - 2 * μ) * k)))
          ≤ 3 * (((k : ℝ) ^ 2 * (((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((kappa a b + e2) * k)) +
              (2 : ℝ) ^ ((kappa a b + e2) * k)) * (((k : ℝ) + 1) ^ c * (2 : ℝ) ^ Xe) +
              (k : ℝ) ^ 2 * (((k : ℝ) + 1) ^ c * ((2 : ℝ) ^ Xe * (2 : ℝ) ^ ((kappa a b + e2) * k)))) := by
            gcongr
        _ = (((k : ℝ) ^ 2 * (((k : ℝ) + 1) ^ 3) + 1 + (k : ℝ) ^ 2) * 3) * ((k : ℝ) + 1) ^ c *
              ((2 : ℝ) ^ Xe * (2 : ℝ) ^ ((kappa a b + e2) * k)) := by ring
        _ ≤ 9 * ((k : ℝ) + 1) ^ 5 * ((k : ℝ) + 1) ^ c *
              ((2 : ℝ) ^ Xe * (2 : ℝ) ^ ((kappa a b + e2) * k)) := by gcongr
    refine hstep1.trans ?_
    refine (mul_le_mul_of_nonneg_right he1 (by positivity)).trans ?_
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    apply Real.rpow_le_rpow_of_exponent_le two1
    -- exponent comparison
    have hs : μ / a' ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨by rw [le_div_iff₀ ha'pos]; linarith, by rw [div_le_iff₀ ha'pos]; linarith⟩
    have h3 := he3 _ hs
    have hsa' : μ / a' * a' = μ := by field_simp
    have hsa : μ / a' * a = ρ * μ := by rw [hρ]; field_simp
    rw [hsa', hsa] at h3
    have hh2' : hgen (2 * (ρ * μ)) (ρ * θ) = ρ * hgen (2 * μ) θ := by
      rw [← hgen_mul hρpos]; ring_nf
    have hρμ : (ρ - 1) * μ ≤ 2 / k := by
      have : (ρ - 1) * a' = a - a' := by rw [sub_mul, hρa, one_mul]
      have h' : (ρ - 1) * μ ≤ (ρ - 1) * (2 * a') :=
        mul_le_mul_of_nonneg_left hμ2 (by linarith)
      calc (ρ - 1) * μ ≤ (ρ - 1) * (2 * a') := h'
        _ = 2 * (a - a') := by rw [← this]; ring
        _ ≤ 2 / k := by rw [ha']; linarith [show 2 * (1 / (k : ℝ)) = 2 / k by ring]
    have hfin : hgen (1 - b') μ + hgen (2 * μ) θ - 4 * μ + (kappa a b + e2) ≤
        VL a b (ρ * μ) (ρ * θ) + (e2 + e3 + 8 / k) := by
      unfold VL
      rw [hh2']
      have : hgen (2 * μ) θ ≤ ρ * hgen (2 * μ) θ := le_mul_of_one_le_left hh2 hρ1
      have h6 : (ρ - 1) * μ = ρ * μ - μ := by ring
      have h5 : ρ * μ - μ ≤ 2 / k := h6 ▸ hρμ
      have h7 : 8 / (k : ℝ) = 4 * (2 / k) := by ring
      linarith only [h3, this, h5, h7]
    have := mul_le_mul_of_nonneg_right hfin hkpos.le
    simp only [Xe]
    linear_combination this
  · -- right degree
    refine hR.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le two1
    apply mul_le_mul_of_nonneg_right _ hkpos.le
    unfold VR
    have e1' : hgen a (ρ * μ - a) = ρ * hgen a' (μ - a') := by
      rw [← hgen_mul hρpos, mul_sub, hρa]
    have e2' : hgen (ρ * μ) (ρ * θ - ρ * μ) = ρ * hgen μ (θ - μ) := by
      rw [← hgen_mul hρpos]; ring_nf
    rw [e1', e2']
    have n1 : 0 ≤ hgen a' (μ - a') := hgen_nonneg (sub_nonneg.2 hμ1) (by linarith only [hμ2])
    have n2 : 0 ≤ hgen μ (θ - μ) := hgen_nonneg (sub_nonneg.2 hθ1) (by linarith only [hθ2])
    have m1 := le_mul_of_one_le_left n1 hρ1
    have m2 := le_mul_of_one_le_left n2 hρ1
    linarith only [m1, m2, hnn, haa, hbb]

end S38

open SubsetSumPartialMatch.SubsetSum Finset Filter

namespace S38

lemma log_succ_div_tendsto :
    Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / k) atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine (h1.comp h2).congr (fun k => ?_)
  simp only [Function.comp, pow_one]
  congr 1; ring

lemma kappa_continuous : Continuous (fun p : ℝ × ℝ => kappa p.1 p.2) := by
  have hc2 : ∀ f g : ℝ × ℝ → ℝ, Continuous f → Continuous g →
      Continuous fun p => hgen (f p) (g p) := fun f g hf hg => continuous_hgen.comp (hf.prodMk hg)
  unfold kappa binEntropy
  exact ((hc2 _ _ continuous_const continuous_snd).sub (hc2 _ _ continuous_const (by fun_prop))).sub
    (hc2 _ _ continuous_const (by fun_prop))

theorem final {a b : ℝ} (ha : 0 < a) (hab : 4 * a ≤ 1 - b) (hb : 1 - b ≤ 1 / 2)
    (hκ : 4 * a < kappa a b) :
    ∃ (err : ℕ → ℝ) (N : ℕ), Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ k ≥ N, Even k →
        ∃ C : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) (ℝ × ℝ),
          C.toLinCircuit.Computes (pm k (1 / 2)) ∧ C.colors.card ≤ (k + 1) ^ 2 ∧
          ∀ ζ ∈ C.colors, ζ ∈ colorDomain a ∧
            ((C.part ζ).degL : ℝ) ≤ (2 : ℝ) ^ ((VL a b ζ.1 ζ.2 + err k) * k) ∧
            ((C.part ζ).degR : ℝ) ≤ (2 : ℝ) ^ ((VR a b ζ.1 ζ.2 + err k) * k) := by
  obtain ⟨c, h37⟩ := structured_column_circuit
  have hb2 : 1 / 2 ≤ b := by linarith
  have hbpos : 0 < b := by linarith
  set a' : ℕ → ℝ := fun k => (⌊a * k⌋₊ : ℝ) / k with ha'
  set b' : ℕ → ℝ := fun k => (⌊b * k⌋₊ : ℝ) / k with hb'
  have ta : Tendsto a' atTop (nhds a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have tb : Tendsto b' atTop (nhds b) :=
    (tendsto_nat_floor_mul_div_atTop hbpos.le).comp tendsto_natCast_atTop_atTop
  have hF : Continuous (fun q : (ℝ × ℝ) × ℝ => (fun p s => hgen p.1 (s * p.2)) q.1 q.2) :=
    continuous_hgen.comp (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))
  obtain ⟨e3, te3, e3nn, he3⟩ := unif_err (fun p s => hgen p.1 (s * p.2)) hF
    (fun k => (1 - b' k, a' k)) (1 - b, a) ((tendsto_const_nhds.sub tb).prodMk_nhds ta)
  set e2 : ℕ → ℝ := fun k => |kappa (a' k) (b' k) - kappa a b| with he2
  have te2 : Tendsto e2 atTop (nhds 0) := by
    have := (kappa_continuous.tendsto (a, b)).comp (ta.prodMk_nhds tb)
    have h := (this.sub_const (kappa a b)).abs
    simpa using h
  set e1 : ℕ → ℝ := fun k => (Real.logb 2 9 + (c + 5) * Real.logb 2 ((k : ℝ) + 1)) / k with he1
  have te1 : Tendsto e1 atTop (nhds 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (Real.logb 2 9)
    have h2 := (log_succ_div_tendsto.div_const (Real.log 2)).const_mul ((c : ℝ) + 5)
    have h3 := h1.add h2
    simp only [zero_div, mul_zero, add_zero] at h3
    refine h3.congr (fun k => ?_)
    simp only [e1, Real.logb]; ring
  refine ⟨fun k => e1 k + e2 k + e3 k + 8 / k, max 4 ⌈1 / a⌉₊, ?_, ?_⟩
  · have := ((te1.add te2).add te3).add (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 8)
    simpa using this
  intro k hk hke
  have hk4 : 4 ≤ k := le_of_max_le_left hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set A := ⌊a * k⌋₊ with hAdef
  set Bn := ⌊b * k⌋₊ with hBdef
  have hak : 1 ≤ a * k := by
    have h1 : ((⌈1 / a⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
    have h2 : 1 / a ≤ k := (Nat.le_ceil _).trans h1
    rw [div_le_iff₀ ha] at h2; linarith
  have hA : 0 < A := Nat.floor_pos.2 hak
  have hBn : k / 2 ≤ Bn := by
    apply Nat.le_floor
    have : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
    nlinarith
  have hAle : (A : ℝ) ≤ a * k := Nat.floor_le (by positivity)
  have hBle : (Bn : ℝ) ≤ b * k := Nat.floor_le (by positivity)
  have h4 : 4 * A + Bn ≤ k := by
    have : ((4 * A + Bn : ℕ) : ℝ) ≤ k := by push_cast; nlinarith
    exact_mod_cast this
  have hApos : (0 : ℝ) < (A : ℝ) / k := by
    have : (0 : ℝ) < A := by exact_mod_cast hA
    positivity
  have hBpos : (0 : ℝ) < (Bn : ℝ) / k := by
    have : (0 : ℝ) < Bn := by exact_mod_cast (show 0 < Bn by omega)
    positivity
  have hka : (A : ℝ) / k * k = A := by field_simp
  have hkb : (Bn : ℝ) / k * k = Bn := by field_simp
  have h4' : 4 * ((A : ℝ) / k) * k ≤ k - (Bn : ℝ) / k * k := by
    rw [mul_assoc, hka, hkb]
    have : ((4 * A + Bn : ℕ) : ℝ) ≤ k := by exact_mod_cast h4
    push_cast at this; linarith
  have H := fun (B : Finset (Fin k)) (hB : B.card = Bn) =>
    h37 k ((A : ℝ) / k) ((Bn : ℝ) / k) hke hApos hBpos ⟨A, hka⟩ ⟨Bn, hkb⟩ h4' B
      (by rw [hkb]; exact_mod_cast hB)
  have haa : (A : ℝ) / k ≤ a := by rw [div_le_iff₀ hkpos]; exact hAle
  have hbb : (Bn : ℝ) / k ≤ b := by rw [div_le_iff₀ hkpos]; exact hBle
  have haa' : a - (A : ℝ) / k ≤ 1 / k := by
    have h1 : a * k < A + 1 := Nat.lt_floor_add_one _
    have : a - (A : ℝ) / k = (a * k - A) / k := by field_simp
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) hkpos.le
  have he1k : 9 * ((k : ℝ) + 1) ^ (c + 5) ≤ (2 : ℝ) ^ (e1 k * k) := by
    have : e1 k * k = Real.logb 2 9 + Real.logb 2 ((k : ℝ) + 1) * ((c + 5 : ℕ) : ℝ) := by
      simp only [e1]; field_simp; push_cast; ring
    rw [this, Real.rpow_add two_pos, Real.rpow_mul zero_le_two,
      Real.rpow_logb two_pos (by norm_num) (by norm_num),
      Real.rpow_logb two_pos (by norm_num) (by positivity), Real.rpow_natCast]
  have hnn : 0 ≤ e1 k + e2 k + e3 k + 8 / k := by
    have : 0 ≤ e1 k := by
      simp only [e1]
      have := Real.logb_nonneg one_lt_two (by norm_num : (1 : ℝ) ≤ 9)
      have := Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ k + 1)
      positivity
    have := e3nn k
    have : 0 ≤ e2 k := abs_nonneg _
    positivity
  exact step (c := c) hke hk4 hA hBn h4 H haa hbb haa' hκ he1k
    (by have := le_abs_self (kappa ((A : ℝ) / k) ((Bn : ℝ) / k) - kappa a b); simp only [e2, a', b']; linarith)
    (abs_nonneg _)
    (fun s hs => by
      have := he3 k s hs
      simp only at this
      have := (abs_le.1 this).2
      simp only [a', b'] at this
      linarith)
    hnn

end S38

open SubsetSumPartialMatch.SubsetSum in
theorem solution {a b : ℝ} (ha : 0 < a) (hab : 4 * a ≤ 1 - b) (hb : 1 - b ≤ 1 / 2)
    (hκ : 4 * a < kappa a b) :
    ∃ (err : ℕ → ℝ) (N : ℕ), Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ k ≥ N, Even k →
        ∃ C : ColoredCircuit (BinStr k) (PMCol k (1 / 2)) (ℝ × ℝ),
          C.toLinCircuit.Computes (pm k (1 / 2)) ∧ C.colors.card ≤ (k + 1) ^ 2 ∧
          ∀ ζ ∈ C.colors, ζ ∈ colorDomain a ∧
            ((C.part ζ).degL : ℝ) ≤ (2 : ℝ) ^ ((VL a b ζ.1 ζ.2 + err k) * k) ∧
            ((C.part ζ).degR : ℝ) ≤ (2 : ℝ) ^ ((VR a b ζ.1 ζ.2 + err k) * k) :=
  S38.final ha hab hb hκ
