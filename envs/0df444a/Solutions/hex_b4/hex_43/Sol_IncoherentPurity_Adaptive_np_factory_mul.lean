-- Prove2me | solution 1 for IncoherentPurity.Adaptive.np_factory_mul
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:29:43.896841+00:00
-- url     : https://prove2.me/submissions/bbfc3cc3-b3d6-45c0-b190-b9275056f904

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace AuxSeq

instance coinLaw_finite (p : ℝ) : IsFiniteMeasure (coinLaw p) := ⟨by simp [coinLaw]⟩

instance msc_sum : MeasurableSingletonClass (Unit ⊕ Bool) :=
  ⟨fun x => by
    rw [measurableSet_sum_iff]
    exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩

lemma measurableSet_stopsAt (F : CoinFactory) (n : ℕ) (b : Bool) :
    MeasurableSet {h : F.Seed × (Fin n → Bool) | stopsAt F n b h} := by
  unfold stopsAt
  refine MeasurableSet.inter ?_ ?_
  · exact F.measurable_decision n (measurableSet_singleton _)
  · have : MeasurableSet (⋂ j, ⋂ (hj : j < n), {h : F.Seed × (Fin n → Bool) |
          F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}) := by
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
      have hm : Measurable fun h : F.Seed × (Fin n → Bool) =>
          (h.1, fun i : Fin j => h.2 ⟨i, lt_trans i.isLt hj⟩) :=
        measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
          (measurable_pi_apply _).comp measurable_snd)
      exact (F.measurable_decision j).comp hm (measurableSet_singleton _)
    have e : (⋂ j, ⋂ (hj : j < n), {h : F.Seed × (Fin n → Bool) |
          F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}) =
        {h | ∀ j (hj : j < n), F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩)
          = Sum.inl ()} := by
      ext h; simp [Set.mem_iInter]
    rw [e] at this
    exact this

/-! ### Prefixes and suffixes of flip strings -/

/-- First `j` flips of `w` (padded with `false` if `j > n`). -/
def pre {n : ℕ} (j : ℕ) (w : Fin n → Bool) : Fin j → Bool :=
  fun i => if h : (i : ℕ) < n then w ⟨i, h⟩ else false

/-- Flips of `w` after position `j`. -/
def suf {n : ℕ} (j : ℕ) (w : Fin n → Bool) : Fin (n - j) → Bool :=
  fun i => w ⟨j + i, by have := i.isLt; omega⟩

lemma pre_self {n : ℕ} (w : Fin n → Bool) : pre n w = w := by
  funext i; simp [pre]

lemma pre_pre {n : ℕ} (w : Fin n → Bool) {j m : ℕ} (hjm : j ≤ m) : pre j (pre m w) = pre j w := by
  funext i; simp only [pre]
  have : (i : ℕ) < m := lt_of_lt_of_le i.isLt hjm
  simp [this]

lemma suf_pre {n : ℕ} (w : Fin n → Bool) (j m : ℕ) : suf j (pre m w) = pre (m - j) (suf j w) := by
  funext i; simp only [suf, pre]
  by_cases h : j + (i : ℕ) < n
  · have h' : (i : ℕ) < n - j := by omega
    simp [h, h']
  · have h' : ¬ (i : ℕ) < n - j := by omega
    simp [h, h']

lemma restrict_eq_pre {n m : ℕ} (w : Fin n → Bool) (hm : m < n) :
    (fun i : Fin m => w ⟨i, lt_trans i.isLt hm⟩) = pre m w := by
  funext i; simp only [pre]; rw [dif_pos (lt_trans i.isLt hm)]

lemma measurable_pre (n j : ℕ) : Measurable (fun w : Fin n → Bool => pre j w) :=
  measurable_of_countable _

lemma measurable_suf (n j : ℕ) : Measurable (fun w : Fin n → Bool => suf j w) :=
  measurable_of_countable _

/-- `stopsAt` along prefixes of a longer string. -/
lemma stopsAt_pre (D : CoinFactory) {n : ℕ} (k : ℕ) (b : Bool) (r : D.Seed) (w : Fin n → Bool) :
    stopsAt D k b (r, pre k w) ↔
      D.decision k (r, pre k w) = Sum.inr b ∧ ∀ j < k, D.decision j (r, pre j w) = Sum.inl () := by
  unfold stopsAt
  have e : ∀ j (hj : j < k), (fun i : Fin j => pre k w ⟨i, lt_trans i.isLt hj⟩) = pre j w := by
    intro j hj; funext i; simp [pre]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by have := h2 j hj; rwa [e j hj] at this⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [e j hj]; exact h2 j hj⟩

/-- The stopping time and output along a fixed string are unique. -/
lemma stopsAt_unique (D : CoinFactory) {n : ℕ} {k k' : ℕ} {b b' : Bool} {r : D.Seed}
    {w : Fin n → Bool} (h : stopsAt D k b (r, pre k w)) (h' : stopsAt D k' b' (r, pre k' w)) :
    k = k' ∧ b = b' := by
  rw [stopsAt_pre] at h h'
  rcases lt_trichotomy k k' with hk | hk | hk
  · have := h'.2 k hk; rw [h.1] at this; cases this
  · subst hk; rw [h.1] at h'; exact ⟨rfl, by simpa using h'.1⟩
  · have := h.2 k' hk; rw [h'.1] at this; cases this

/-! ### The sequential factory -/

/-- The stopping event of the sequential composition. -/
def SE (F G : CoinFactory) (φ : Bool → Bool → Bool) (n : ℕ) (b : Bool)
    (r : F.Seed × G.Seed) (w : Fin n → Bool) : Prop :=
  ∃ j ≤ n, ∃ b1 b2 : Bool, φ b1 b2 = b ∧ stopsAt F j b1 (r.1, pre j w) ∧
    stopsAt G (n - j) b2 (r.2, suf j w)

lemma measurableSet_SE (F G : CoinFactory) (φ : Bool → Bool → Bool) (n : ℕ) (b : Bool) :
    MeasurableSet {h : (F.Seed × G.Seed) × (Fin n → Bool) | SE F G φ n b h.1 h.2} := by
  have e : {h : (F.Seed × G.Seed) × (Fin n → Bool) | SE F G φ n b h.1 h.2} =
      ⋃ j ∈ Finset.range (n + 1), ⋃ b1 : Bool, ⋃ b2 : Bool,
        ({_h : (F.Seed × G.Seed) × (Fin n → Bool) | φ b1 b2 = b} ∩
          ({h | stopsAt F j b1 (h.1.1, pre j h.2)} ∩
            {h | stopsAt G (n - j) b2 (h.1.2, suf j h.2)})) := by
    ext h
    simp only [SE, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
      exists_prop]
    constructor
    · rintro ⟨j, hj, b1, b2, h1, h2, h3⟩; exact ⟨j, by omega, b1, b2, h1, h2, h3⟩
    · rintro ⟨j, hj, b1, b2, h1, h2, h3⟩; exact ⟨j, by omega, b1, b2, h1, h2, h3⟩
  rw [e]
  refine Finset.measurableSet_biUnion _ (fun j _ => MeasurableSet.iUnion fun b1 =>
    MeasurableSet.iUnion fun b2 => (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_))
  · exact (measurable_fst.comp measurable_fst).prodMk ((measurable_pre n j).comp measurable_snd)
      (measurableSet_stopsAt F j b1)
  · exact (measurable_snd.comp measurable_fst).prodMk ((measurable_suf n j).comp measurable_snd)
      (measurableSet_stopsAt G (n - j) b2)

open Classical in
/-- Run `F`, then `G` on the subsequent flips; output `φ b₁ b₂`. -/
def seqFactory (F G : CoinFactory) (φ : Bool → Bool → Bool) : CoinFactory where
  Seed := F.Seed × G.Seed
  seedMS := inferInstance
  seedLaw := F.seedLaw.prod G.seedLaw
  seed_probability := by
    have := F.seed_probability; have := G.seed_probability; infer_instance
  decision n h := if SE F G φ n true h.1 h.2 then Sum.inr true
    else if SE F G φ n false h.1 h.2 then Sum.inr false else Sum.inl ()
  measurable_decision n := by
    refine Measurable.ite (measurableSet_SE F G φ n true) measurable_const
      (Measurable.ite (measurableSet_SE F G φ n false) measurable_const measurable_const)

lemma SE_unique (F G : CoinFactory) (φ : Bool → Bool → Bool) {n : ℕ} {b b' : Bool}
    {r : F.Seed × G.Seed} {w : Fin n → Bool} (h : SE F G φ n b r w) (h' : SE F G φ n b' r w) :
    b = b' := by
  obtain ⟨j, hj, b1, b2, hφ, hF, hG⟩ := h
  obtain ⟨j', hj', b1', b2', hφ', hF', hG'⟩ := h'
  obtain ⟨rfl, rfl⟩ := stopsAt_unique F hF hF'
  rw [← pre_self (suf j w)] at hG hG'
  obtain ⟨-, rfl⟩ := stopsAt_unique G hG hG'
  rw [← hφ, ← hφ']

lemma seq_decision_inr (F G : CoinFactory) (φ : Bool → Bool → Bool) (n : ℕ) (b : Bool)
    (r : F.Seed × G.Seed) (w : Fin n → Bool) :
    (seqFactory F G φ).decision n (r, w) = Sum.inr b ↔ SE F G φ n b r w := by
  simp only [seqFactory]
  by_cases ht : SE F G φ n true r w
  · rw [if_pos ht]
    constructor
    · intro h; cases b
      · simp at h
      · exact ht
    · intro h; rw [SE_unique F G φ ht h]
  · rw [if_neg ht]
    by_cases hf : SE F G φ n false r w
    · rw [if_pos hf]
      constructor
      · intro h; cases b
        · exact hf
        · simp at h
      · intro h; rw [SE_unique F G φ hf h]
    · rw [if_neg hf]
      constructor
      · intro h; cases h
      · intro h; cases b
        · exact absurd h hf
        · exact absurd h ht

lemma seq_decision_inl (F G : CoinFactory) (φ : Bool → Bool → Bool) (n : ℕ)
    (r : F.Seed × G.Seed) (w : Fin n → Bool) :
    (seqFactory F G φ).decision n (r, w) = Sum.inl () ↔
      ¬ SE F G φ n true r w ∧ ¬ SE F G φ n false r w := by
  simp only [seqFactory]
  by_cases ht : SE F G φ n true r w
  · simp [ht]
  · by_cases hf : SE F G φ n false r w <;> simp [ht, hf]

/-- The stopping event of the sequential composition. -/
theorem seq_stops (F G : CoinFactory) (φ : Bool → Bool → Bool) (n : ℕ) (b : Bool)
    (r : F.Seed × G.Seed) (w : Fin n → Bool) :
    stopsAt (seqFactory F G φ) n b (r, w) ↔ SE F G φ n b r w := by
  unfold stopsAt
  simp only
  rw [seq_decision_inr]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun m hm => ?_⟩
    rw [seq_decision_inl, restrict_eq_pre w hm]
    have key : ∀ b', ¬ SE F G φ m b' r (pre m w) := by
      intro b' h'
      obtain ⟨j, hj, b1, b2, -, hF, hG⟩ := h
      obtain ⟨j', hj', b1', b2', -, hF', hG'⟩ := h'
      rw [pre_pre w hj'] at hF'
      obtain ⟨rfl, rfl⟩ := stopsAt_unique F hF hF'
      rw [suf_pre] at hG'
      rw [← pre_self (suf j w)] at hG
      have := (stopsAt_unique G hG hG').1
      omega
    exact ⟨key true, key false⟩

/-! ### Stop masses as finite sums; independence of disjoint flip blocks -/

/-- Probability of a flip string. -/
def P (p : ℝ) {m : ℕ} (x : Fin m → Bool) : ℝ≥0∞ := ∏ i, coinLaw p {x i}

lemma stopMass_eq_sum (D : CoinFactory) (p : ℝ) (m : ℕ) (b : Bool) :
    stopMass D p m b = ∑ x : Fin m → Bool, D.seedLaw {r | stopsAt D m b (r, x)} * P p x := by
  have := D.seed_probability
  unfold stopMass
  rw [Measure.prod_apply_symm (measurableSet_stopsAt D m b), lintegral_fintype]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Measure.pi_singleton]; rfl

lemma P_split (p : ℝ) {n : ℕ} (j : ℕ) (hj : j ≤ n) (w : Fin n → Bool) :
    P p w = P p (pre j w) * P p (suf j w) := by
  set g : ℕ → ℝ≥0∞ := fun i => if h : i < n then coinLaw p {w ⟨i, h⟩} else 1 with hg
  have h1 : P p w = ∏ i ∈ Finset.range n, g i := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [hg]
  have h2 : P p (pre j w) = ∏ i ∈ Finset.range j, g i := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have : (i : ℕ) < n := lt_of_lt_of_le i.isLt hj
    simp [hg, pre, this]
  have h3 : P p (suf j w) = ∏ i ∈ Finset.range (n - j), g (j + i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => g (j + i))]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have : j + (i : ℕ) < n := by have := i.isLt; omega
    simp [hg, suf, this]
  have h4 := Finset.prod_range_add g j (n - j)
  rw [Nat.add_sub_cancel' hj] at h4
  rw [h1, h2, h3, h4]

/-- Splitting a flip string into two independent blocks. -/
def splitEquiv {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    (Fin n → Bool) ≃ (Fin j → Bool) × (Fin (n - j) → Bool) where
  toFun w := (pre j w, suf j w)
  invFun xy := fun i => if h : (i : ℕ) < j then xy.1 ⟨i, h⟩
    else xy.2 ⟨i - j, by have := i.isLt; omega⟩
  left_inv w := by
    funext i
    by_cases h : (i : ℕ) < j
    · simp [h, pre]
    · simp only [h, dif_neg, not_false_eq_true, suf]
      congr 1; ext; simp; omega
  right_inv xy := by
    obtain ⟨x, y⟩ := xy
    refine Prod.ext ?_ ?_
    · funext i
      have h1 : (i : ℕ) < n := lt_of_lt_of_le i.isLt hj
      simp [pre, h1]
    · funext i
      simp only [suf]
      have : ¬ (j + (i : ℕ) < j) := by omega
      simp only [this, dif_neg, not_false_eq_true]
      congr 1; ext; simp

lemma sum_split (p : ℝ) {n : ℕ} (j : ℕ) (hj : j ≤ n) (u : (Fin j → Bool) → ℝ≥0∞)
    (v : (Fin (n - j) → Bool) → ℝ≥0∞) :
    ∑ w : Fin n → Bool, u (pre j w) * v (suf j w) * P p w =
      (∑ x : Fin j → Bool, u x * P p x) * (∑ y : Fin (n - j) → Bool, v y * P p y) := by
  have e1 : ∀ w : Fin n → Bool, u (pre j w) * v (suf j w) * P p w =
      (fun xy : (Fin j → Bool) × (Fin (n - j) → Bool) =>
        (u xy.1 * P p xy.1) * (v xy.2 * P p xy.2)) (splitEquiv j hj w) := by
    intro w
    simp only [splitEquiv, Equiv.coe_fn_mk]
    rw [P_split p j hj w]; ring
  simp_rw [e1]
  rw [Fintype.sum_equiv (splitEquiv j hj) _
    (fun xy : (Fin j → Bool) × (Fin (n - j) → Bool) => (u xy.1 * P p xy.1) * (v xy.2 * P p xy.2))
    (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- **Convolution formula** for the stop masses of the sequential composition. -/
theorem seq_stopMass (F G : CoinFactory) (φ : Bool → Bool → Bool) (p : ℝ) (n : ℕ) (b : Bool) :
    stopMass (seqFactory F G φ) p n b =
      ∑ k ∈ Finset.range (n + 1), ∑ b1 : Bool, ∑ b2 : Bool,
        if φ b1 b2 = b then stopMass F p k b1 * stopMass G p (n - k) b2 else 0 := by
  have := F.seed_probability; have := G.seed_probability
  set T := ((Finset.range (n + 1)) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))).filter
    (fun t => φ t.2.1 t.2.2 = b) with hT
  set A : (Fin n → Bool) → ℕ × Bool × Bool → Set (F.Seed × G.Seed) := fun w t =>
    {r1 | stopsAt F t.1 t.2.1 (r1, pre t.1 w)} ×ˢ {r2 | stopsAt G (n - t.1) t.2.2 (r2, suf t.1 w)}
    with hA
  have hset : ∀ w : Fin n → Bool,
      {r : F.Seed × G.Seed | stopsAt (seqFactory F G φ) n b (r, w)} =
      ⋃ t ∈ T, A w t := by
    intro w; ext r
    show stopsAt (seqFactory F G φ) n b (r, w) ↔ _
    rw [seq_stops]
    simp only [SE, Set.mem_iUnion, hT, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true, hA, Set.mem_prod,
      exists_prop, Prod.exists]
    constructor
    · rintro ⟨j, hj, b1, b2, h1, h2, h3⟩; exact ⟨j, b1, b2, ⟨by omega, h1⟩, h2, h3⟩
    · rintro ⟨j, b1, b2, ⟨hj, h1⟩, h2, h3⟩; exact ⟨j, by omega, b1, b2, h1, h2, h3⟩
  have hdisj : ∀ w : Fin n → Bool, (T : Set (ℕ × Bool × Bool)).PairwiseDisjoint (A w) := by
    intro w t ht t' ht' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨r1, r2⟩ ⟨hF, hG⟩ ⟨hF', hG'⟩
    simp only [Set.mem_ofPred_eq] at hF hG hF' hG'
    obtain ⟨hj, hb1⟩ := stopsAt_unique F hF hF'
    rw [← hj] at hG'
    rw [← pre_self (suf t.1 w)] at hG hG'
    obtain ⟨-, hb2⟩ := stopsAt_unique G hG hG'
    exact hne (Prod.ext hj (Prod.ext hb1 hb2))
  have hmeas : ∀ w t, MeasurableSet (A w t) := by
    intro w t
    exact (measurable_prodMk_right (measurableSet_stopsAt F _ _)).prod
      (measurable_prodMk_right (measurableSet_stopsAt G _ _))
  rw [stopMass_eq_sum]
  have step1 : ∀ w : Fin n → Bool,
      (seqFactory F G φ).seedLaw {r | stopsAt (seqFactory F G φ) n b (r, w)} * P p w =
      ∑ t ∈ T, F.seedLaw {r1 | stopsAt F t.1 t.2.1 (r1, pre t.1 w)} *
        G.seedLaw {r2 | stopsAt G (n - t.1) t.2.2 (r2, suf t.1 w)} * P p w := by
    intro w
    change (F.seedLaw.prod G.seedLaw) {r : F.Seed × G.Seed | stopsAt (seqFactory F G φ) n b (r, w)}
      * P p w = _
    rw [hset w, measure_biUnion_finset (hdisj w) (fun t _ => hmeas w t), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [hA]
    rw [Measure.prod_prod]
  simp_rw [step1]
  rw [Finset.sum_comm]
  have step2 : ∀ t ∈ T, ∑ w : Fin n → Bool, F.seedLaw {r1 | stopsAt F t.1 t.2.1 (r1, pre t.1 w)} *
        G.seedLaw {r2 | stopsAt G (n - t.1) t.2.2 (r2, suf t.1 w)} * P p w =
      stopMass F p t.1 t.2.1 * stopMass G p (n - t.1) t.2.2 := by
    intro t ht
    have hj : t.1 ≤ n := by
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht; omega
    rw [sum_split p t.1 hj (fun x => F.seedLaw {r1 | stopsAt F t.1 t.2.1 (r1, x)})
      (fun y => G.seedLaw {r2 | stopsAt G (n - t.1) t.2.2 (r2, y)}),
      stopMass_eq_sum, stopMass_eq_sum]
  rw [Finset.sum_congr rfl step2, hT, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_product]

/-! ### Cauchy products in `ℝ≥0∞` -/

lemma tsum_conv (a c : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), a k * c (n - k) = (∑' n, a n) * ∑' n, c n := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod (f := fun i j => a i * c j)]
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
  congr 1; funext n
  rw [tsum_fintype, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => a k * c l)]
  rw [← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n)]
  rfl

lemma tsum_conv_cost (a c : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (n : ℝ≥0∞) * ∑ k ∈ Finset.range (n + 1), a k * c (n - k) =
      (∑' n : ℕ, (n : ℝ≥0∞) * a n) * (∑' n, c n) + (∑' n, a n) * ∑' n : ℕ, (n : ℝ≥0∞) * c n := by
  rw [← tsum_conv, ← tsum_conv, ← ENNReal.tsum_add]
  congr 1; funext n
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := by simp at hk; omega
  have : (n : ℝ≥0∞) = (k : ℝ≥0∞) + ((n - k : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hk']
  rw [this]; ring

end AuxSeq

namespace AuxSeq

lemma mul_stopMass_true (F G : CoinFactory) (p : ℝ) (n : ℕ) :
    stopMass (seqFactory F G (· && ·)) p n true =
      ∑ k ∈ Finset.range (n + 1), stopMass F p k true * stopMass G p (n - k) true := by
  rw [seq_stopMass]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Fintype.sum_bool, Bool.and_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, add_zero]

lemma mul_stopMass_total (F G : CoinFactory) (p : ℝ) (n : ℕ) :
    stopMass (seqFactory F G (· && ·)) p n false + stopMass (seqFactory F G (· && ·)) p n true =
      ∑ k ∈ Finset.range (n + 1), (stopMass F p k false + stopMass F p k true) *
        (stopMass G p (n - k) false + stopMass G p (n - k) true) := by
  rw [seq_stopMass, seq_stopMass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Fintype.sum_bool, Bool.and_true, Bool.and_false, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, add_zero]
  ring

end AuxSeq

set_option linter.unusedVariables false in
open AuxSeq in
theorem solution (S : Set ℝ) (f g : ℝ → ℝ) (hS : S ⊆ Set.Icc 0 1)
    (hf : ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
        factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
        factoryCost F p ≤ ENNReal.ofReal C)
    (hg : ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
        factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (g p) ∧
        factoryCost F p ≤ ENNReal.ofReal C)
    (hfg : ∀ p ∈ S, 0 ≤ f p ∧ 0 ≤ g p) :
    ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p * g p) ∧
      factoryCost F p ≤ ENNReal.ofReal C := by
  obtain ⟨F, CF, hF⟩ := hf
  obtain ⟨G, CG, hG⟩ := hg
  refine ⟨seqFactory F G (· && ·), max CF 0 + max CG 0, fun p hp => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hF p hp
  obtain ⟨g1, g2, g3⟩ := hG p hp
  unfold factoryTerminates factoryTrue factoryCost at *
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [mul_stopMass_total]
    rw [tsum_conv (fun k => stopMass F p k false + stopMass F p k true)
      (fun k => stopMass G p k false + stopMass G p k true), f1, g1, one_mul]
  · simp_rw [mul_stopMass_true]
    rw [tsum_conv (fun k => stopMass F p k true) (fun k => stopMass G p k true), f2, g2, ← ENNReal.ofReal_mul (hfg p hp).1]
  · simp_rw [mul_stopMass_total]
    rw [tsum_conv_cost (fun k => stopMass F p k false + stopMass F p k true)
      (fun k => stopMass G p k false + stopMass G p k true), f1, g1, mul_one, one_mul,
      ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    gcongr
    · exact f3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact g3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
