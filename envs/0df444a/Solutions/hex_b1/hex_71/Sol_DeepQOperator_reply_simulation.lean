-- Prove2me | solution 1 for DeepQOperator.reply_simulation
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T13:40:42.996673+00:00
-- url     : https://prove2.me/submissions/c9f55a5f-bab1-4d3b-b7a0-0a69d3afc9d4

import Mathlib
import Definitions.hex_60.hex_1d.Def_DeepQOperator_ExactDesign
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family
import Definitions.hex_c3.hex_7d.Def_DeepQOperator_Quantizer
import Definitions.hex_88.hex_99.Def_DeepQOperator_ReplyProtocol

open MeasureTheory

namespace Sol_DQ_reply_simulation

open DeepQOperator DeepQOperator.ReplyProtocol

/-! ### Generic runs -/

/-- Run with an arbitrary reply function. -/
def runW (a : List ℕ → Bool) (r : List ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | 0, h => h
  | k + 1, h => if a h then runW a r k (h ++ [r h]) else h

lemma runW_succ' (a : List ℕ → Bool) (r : List ℕ → ℕ) (k : ℕ) (h : List ℕ) :
    runW a r (k + 1) h =
      if a (runW a r k h) then runW a r k h ++ [r (runW a r k h)] else runW a r k h := by
  induction k generalizing h with
  | zero => cases ha : a h <;> simp [runW, ha]
  | succ k ih =>
    by_cases ha : a h = true
    · rw [show runW a r (k + 1 + 1) h = runW a r (k + 1) (h ++ [r h]) by simp [runW, ha], ih,
        show runW a r (k + 1) h = runW a r k (h ++ [r h]) by simp [runW, ha]]
    · have e1 : runW a r (k + 1 + 1) h = h := by simp [runW, ha]
      have e2 : runW a r (k + 1) h = h := by simp [runW, ha]
      rw [e1, e2]; simp [ha]

lemma runW_length (a : List ℕ → Bool) (r : List ℕ → ℕ) (k : ℕ) (h : List ℕ) :
    (runW a r k h).length ≤ h.length + k := by
  induction k generalizing h with
  | zero => simp [runW]
  | succ k ih =>
    rw [runW]
    split
    · have := ih (h ++ [r h]); simp at this; omega
    · omega

lemma runW_congr (a : List ℕ → Bool) (r1 r2 : List ℕ → ℕ) (k : ℕ) (h : List ℕ)
    (hr : ∀ j < k, a (runW a r1 j h) = true → r1 (runW a r1 j h) = r2 (runW a r1 j h)) :
    runW a r1 k h = runW a r2 k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [runW]
    by_cases ha : a h = true
    · simp only [ha, if_true]
      have h0 := hr 0 (Nat.succ_pos _) (by simpa [runW] using ha)
      simp only [runW] at h0
      rw [← h0]
      apply ih
      intro j hj hj'
      have := hr (j + 1) (by omega)
      simp only [runW, ha, if_true] at this
      exact this hj'
    · simp [ha]

variable {ι : Type} [Fintype ι] {Ω : Type}

lemma runFrom_eq (P : ReplyProtocol ι Ω) (θ : ι → ℝ) (ω : Ω) (k : ℕ) (h : List ℕ) :
    P.runFrom θ ω k h = runW (P.ask ω) (fun h => P.reply ω h θ) k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => simp [runFrom, runW, ih]

/-! ### Part 2: counting budget nodes -/

/-- Relative node predicate: `t` extends `h` inside the tree truncated at remaining budget `R`. -/
def Nd (P : ReplyProtocol ι Ω) (ω : Ω) : List ℕ → ℕ → List ℕ → Prop
  | h, R, [] => P.ask ω h = true ∧ P.len ω h ≤ R
  | h, R, s :: t => P.ask ω h = true ∧ s < 2 ^ P.len ω h ∧ P.len ω h ≤ R ∧
      Nd P ω (h ++ [s]) (R - P.len ω h) t

lemma nd_of (P : ReplyProtocol ι Ω) (ω : Ω) (t : List ℕ) : ∀ (h : List ℕ) (R : ℕ),
    (∀ j (hj : j < t.length), P.ask ω (h ++ t.take j) = true ∧
      t[j] < 2 ^ P.len ω (h ++ t.take j)) →
    P.ask ω (h ++ t) = true →
    (∑ j ∈ Finset.range t.length, P.len ω (h ++ t.take j)) + P.len ω (h ++ t) ≤ R →
    Nd P ω h R t := by
  induction t with
  | nil => intro h R _ ha hc; simp at ha hc; exact ⟨ha, hc⟩
  | cons s t ih =>
    intro h R hv ha hc
    have h0 := hv 0 (by simp)
    simp at h0
    rw [List.length_cons, Finset.sum_range_succ'] at hc
    simp only [List.take_succ_cons, List.take_zero, List.append_nil] at hc
    have e : ∀ l : List ℕ, h ++ s :: l = (h ++ [s]) ++ l := by intro l; simp
    have hsum : ∑ j ∈ Finset.range t.length, P.len ω (h ++ s :: List.take j t) =
        ∑ j ∈ Finset.range t.length, P.len ω ((h ++ [s]) ++ List.take j t) :=
      Finset.sum_congr rfl (fun j _ => by rw [e])
    rw [hsum, e t] at hc
    refine ⟨h0.1, h0.2, by omega, ?_⟩
    apply ih
    · intro j hj
      have := hv (j + 1) (by simp; omega)
      simp only [List.take_succ_cons, List.getElem_cons_succ] at this
      rw [e] at this; exact this
    · rw [e] at ha; exact ha
    · omega

lemma card_nd (P : ReplyProtocol ι Ω) (ω : Ω) (R : ℕ) : ∀ (h : List ℕ) (T : Finset (List ℕ)),
    (∀ t ∈ T, Nd P ω h R t) → T.card ≤ 2 ^ R - 1 := by
  induction R using Nat.strong_induction_on with
  | _ R IH =>
  intro h T hT
  rcases T.eq_empty_or_nonempty with hE | ⟨t0, ht0⟩
  · simp [hE]
  have hask : P.ask ω h = true ∧ P.len ω h ≤ R := by
    have := hT t0 ht0
    cases t0 with
    | nil => exact this
    | cons s t => exact ⟨this.1, this.2.2.1⟩
  set d := P.len ω h with hd
  have hd1 : 1 ≤ d := P.len_pos ω h hask.1
  have hdR := hask.2
  let Ts : ℕ → Finset (List ℕ) := fun s =>
    T.preimage (List.cons s) (List.cons_injective.injOn)
  have hsub : T ⊆ insert [] ((Finset.range (2 ^ d)).biUnion
      (fun s => (Ts s).map ⟨List.cons s, List.cons_injective⟩)) := by
    intro t ht
    cases t with
    | nil => simp
    | cons s t' =>
      have := hT _ ht
      apply Finset.mem_insert_of_mem
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
      refine ⟨s, this.2.1, t', ?_, rfl⟩
      simp [Ts, ht]
  have hTs : ∀ s, (Ts s).card ≤ 2 ^ (R - d) - 1 := by
    intro s
    apply IH (R - d) (by omega) (h ++ [s])
    intro t' ht'
    have := hT _ (by simpa [Ts] using ht')
    exact this.2.2.2
  have hc : T.card ≤ 1 + 2 ^ d * (2 ^ (R - d) - 1) := by
    calc T.card ≤ _ := Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.range (2 ^ d)).biUnion
          (fun s => (Ts s).map ⟨List.cons s, List.cons_injective⟩)).card := by
          have := Finset.card_insert_le ([] : List ℕ) ((Finset.range (2 ^ d)).biUnion
            (fun s => (Ts s).map ⟨List.cons s, List.cons_injective⟩))
          omega
      _ ≤ 1 + ∑ s ∈ Finset.range (2 ^ d), ((Ts s).map ⟨List.cons s, List.cons_injective⟩).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ 1 + ∑ s ∈ Finset.range (2 ^ d), (2 ^ (R - d) - 1) := by
          gcongr with s hs; simpa using hTs s
      _ = 1 + 2 ^ d * (2 ^ (R - d) - 1) := by simp
  have hpow : 2 ^ d * 2 ^ (R - d) = 2 ^ R := by rw [← pow_add]; congr 1; omega
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
  have hb : 1 ≤ 2 ^ (R - d) := Nat.one_le_two_pow
  have hm : 2 ^ d * (2 ^ (R - d) - 1) = 2 ^ d * 2 ^ (R - d) - 2 ^ d := Nat.mul_sub_one _ _
  have hge : 2 ^ d ≤ 2 ^ d * 2 ^ (R - d) := Nat.le_mul_of_pos_right _ hb
  omega

lemma budget_nd (P : ReplyProtocol ι Ω) (ω : Ω) (B : ℕ) (h : List ℕ)
    (hh : P.IsBudgetNode ω B h) : Nd P ω [] B h := by
  apply nd_of
  · intro j hj; simpa using hh.1 j hj
  · simpa using hh.2.1
  · simpa [pathCost] using hh.2.2

theorem part2 (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (T : Finset (List ℕ))
    (hT : ∀ h ∈ T, P.IsBudgetNode ω B h) : T.card ≤ 2 ^ B - 1 :=
  card_nd P ω B [] T (fun t ht => budget_nd P ω B t (hT t ht))

/-! ### Generic decoder and its measurability -/

/-- Read coordinate `n` of an exact reply vector (0 when out of range). -/
def getx {N : ℕ} (x : Fin N → ℝ) (n : ℕ) : ℝ := if hn : n < N then x ⟨n, hn⟩ else 0

lemma measurable_getx {N : ℕ} : Measurable (fun y : (Fin N → ℝ) × ℕ => getx y.1 y.2) := by
  apply measurable_from_prod_countable_left
  intro n
  by_cases hn : n < N
  · simp only [getx, hn, dif_pos]; exact measurable_pi_apply (⟨n, hn⟩ : Fin N)
  · simp only [getx, hn, dif_neg, not_false_eq_true]; exact measurable_const

/-- The simulated run on exact replies `x`, reading row `idx ω h` at history `h`. -/
noncomputable def simRun (P : ReplyProtocol ι Ω) (idx : Ω → List ℕ → ℕ) {N : ℕ} (ω : Ω)
    (x : Fin N → ℝ) (k : ℕ) (h : List ℕ) : List ℕ :=
  runW (P.ask ω) (fun h => P.quant ω h (getx x (idx ω h))) k h

variable [MeasurableSpace Ω]

lemma measurable_simRun (P : ReplyProtocol ι Ω) (hP : P.IsMeasurable) (idx : Ω → List ℕ → ℕ)
    (hidx : ∀ h, Measurable (fun ω => idx ω h)) {N : ℕ} (k : ℕ) : ∀ (h : List ℕ)
    (F : Ω × (Fin N → ℝ) → List ℕ → Bool), (∀ h, Measurable (fun p => F p h)) →
    Measurable (fun p : Ω × (Fin N → ℝ) => F p (simRun P idx p.1 p.2 k h)) := by
  induction k with
  | zero => intro h F hF; exact hF h
  | succ k ih =>
    intro h F hF
    have hq : Measurable (fun p : Ω × (Fin N → ℝ) => P.quant p.1 h (getx p.2 (idx p.1 h))) := by
      have hg : Measurable (fun p : Ω × (Fin N → ℝ) => getx p.2 (idx p.1 h)) :=
        (measurable_getx (N := N)).comp (measurable_snd.prodMk ((hidx h).comp measurable_fst))
      exact (hP h).2.2.2.2.1.comp (measurable_fst.prodMk hg)
    have hΦ : Measurable (fun y : (Ω × (Fin N → ℝ)) × ℕ =>
        F y.1 (simRun P idx y.1.1 y.1.2 k (h ++ [y.2]))) := by
      apply measurable_from_prod_countable_left
      intro n
      exact ih (h ++ [n]) F hF
    have e : (fun p : Ω × (Fin N → ℝ) => F p (simRun P idx p.1 p.2 (k + 1) h)) =
        fun p => if P.ask p.1 h = true then
          F p (simRun P idx p.1 p.2 k (h ++ [P.quant p.1 h (getx p.2 (idx p.1 h))])) else F p h := by
      funext p
      by_cases ha : P.ask p.1 h = true
      · simp [simRun, runW, ha]
      · simp [simRun, runW, ha]
    rw [e]
    refine Measurable.ite ?_ (hΦ.comp (measurable_id.prodMk hq)) (hF h)
    exact ((hP h).1.comp measurable_fst) (measurableSet_singleton true)

/-- The decoder induced by an index map. -/
noncomputable def simDesign (P : ReplyProtocol ι Ω) (B N : ℕ) (C : Ω → Fin N → ι → ℝ)
    (b : Ω → Fin N → ℝ) (idx : Ω → List ℕ → ℕ) : ExactDesign ι Ω N where
  C := C
  b := b
  dec := fun ω x => P.decide ω (simRun P idx ω x B [])

lemma simDesign_measurable (P : ReplyProtocol ι Ω) (hP : P.IsMeasurable) (B N : ℕ)
    (C : Ω → Fin N → ι → ℝ) (b : Ω → Fin N → ℝ) (idx : Ω → List ℕ → ℕ)
    (hC : ∀ k i, Measurable fun ω => C ω k i) (hb : ∀ k, Measurable fun ω => b ω k)
    (hidx : ∀ h, Measurable (fun ω => idx ω h)) :
    (simDesign P B N C b idx).IsMeasurable := by
  refine ⟨hC, hb, ?_⟩
  exact measurable_simRun P hP idx hidx B [] (fun p h => P.decide p.1 h)
    (fun h => ((hP h).2.2.2.2.2).comp measurable_fst)

/-- Correctness criterion: if along the true run every asked history reads the right value. -/
lemma simDesign_decision (P : ReplyProtocol ι Ω) (B N : ℕ) (C : Ω → Fin N → ι → ℝ)
    (b : Ω → Fin N → ℝ) (idx : Ω → List ℕ → ℕ) (θ : ι → ℝ) (ω : Ω)
    (hgood : ∀ j < B, P.ask ω (P.runFrom θ ω j []) = true →
      getx ((simDesign P B N C b idx).obs θ ω) (idx ω (P.runFrom θ ω j [])) =
        ∑ i, P.coef ω (P.runFrom θ ω j []) i * θ i + P.const ω (P.runFrom θ ω j [])) :
    (simDesign P B N C b idx).decision θ ω = P.decision B θ ω := by
  simp only [ExactDesign.decision, ReplyProtocol.decision, transcript]
  show P.decide ω (simRun P idx ω _ B []) = _
  congr 1
  rw [runFrom_eq, simRun]
  symm
  apply runW_congr
  intro j hj ha
  rw [← runFrom_eq] at ha ⊢
  have := hgood j hj ha
  simp only [reply, this]


/-! ### Part 1: fixed protocols -/

theorem part1 (P : ReplyProtocol ι Ω) (hP : P.IsMeasurable) (hF : P.IsFixed) (B : ℕ) :
    ∃ D : ExactDesign ι Ω B, D.IsMeasurable ∧ ∀ θ ω, D.decision θ ω = P.decision B θ ω := by
  refine ⟨simDesign P B B (fun ω k => P.coef ω (List.replicate k 0))
    (fun ω k => P.const ω (List.replicate k 0)) (fun _ h => h.length), ?_, ?_⟩
  · apply simDesign_measurable P hP
    · intro k i; exact (measurable_pi_apply i).comp (hP _).2.1
    · intro k; exact (hP _).2.2.1
    · intro h; exact measurable_const
  · intro θ ω
    apply simDesign_decision
    intro j hj _
    have hl : (P.runFrom θ ω j []).length < B := by
      have := runW_length (P.ask ω) (fun h => P.reply ω h θ) j []
      rw [← runFrom_eq] at this; simp at this; omega
    set H := P.runFrom θ ω j []
    have hfx := hF ω H (List.replicate H.length 0) (by simp)
    simp only [getx, hl, dif_pos, ExactDesign.obs, simDesign]
    rw [hfx.2.1, hfx.2.2.1]

/-! ### Part 3: adaptive protocols -/

/-- Lists of length `≤ n` with entries `< M`. -/
def lists (M : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => insert [] ((Finset.range M ×ˢ lists M n).image (fun p => p.1 :: p.2))

lemma mem_lists (M : ℕ) : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → (∀ a ∈ l, a < M) →
    l ∈ lists M n := by
  intro n
  induction n with
  | zero => intro l hl _; simp at hl; simp [lists, hl]
  | succ n ih =>
    intro l hl ha
    cases l with
    | nil => simp [lists]
    | cons a t =>
      simp only [lists, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      right
      refine ⟨(a, t), ⟨ha a (by simp), ih t (by simp at hl; omega)
        (fun x hx => ha x (by simp [hx]))⟩, rfl⟩

lemma budget_mem (P : ReplyProtocol ι Ω) (ω : Ω) (B : ℕ) (h : List ℕ)
    (hh : P.IsBudgetNode ω B h) : h ∈ lists (2 ^ B) B := by
  have hc := hh.2.2
  have hlen : h.length ≤ P.pathCost ω h := by
    unfold pathCost
    calc h.length = ∑ j ∈ Finset.range h.length, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j hj =>
          P.len_pos ω _ (hh.1 j (Finset.mem_range.mp hj)).1)
  have hpos := P.len_pos ω h hh.2.1
  apply mem_lists
  · omega
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have h1 := (hh.1 j hj).2
    have h2 : P.len ω (h.take j) ≤ P.pathCost ω h := by
      unfold pathCost
      exact Finset.single_le_sum (f := fun j => P.len ω (h.take j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)
    calc h[j] < 2 ^ P.len ω (h.take j) := h1
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)

open Classical in
/-- Rank of `h` among the budget nodes at seed `ω`, ordered by `Encodable.encode`. -/
noncomputable def rank (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (h : List ℕ) : ℕ :=
  ((lists (2 ^ B) B).filter
    (fun h' => P.IsBudgetNode ω B h' ∧ Encodable.encode h' < Encodable.encode h)).card

open Classical in
lemma rank_lt_of_lt (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (h1 h2 : List ℕ)
    (hb1 : P.IsBudgetNode ω B h1) (he : Encodable.encode h1 < Encodable.encode h2) :
    rank P B ω h1 < rank P B ω h2 := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨h1, ?_, ?_⟩
    · simp [budget_mem P ω B h1 hb1, hb1, he]
    · simp
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, lt_trans hx.2.2 he⟩

lemma rank_inj (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (h1 h2 : List ℕ)
    (hb1 : P.IsBudgetNode ω B h1) (hb2 : P.IsBudgetNode ω B h2)
    (hr : rank P B ω h1 = rank P B ω h2) : h1 = h2 := by
  by_contra hne
  have hne' : Encodable.encode h1 ≠ Encodable.encode h2 :=
    fun e => hne (Encodable.encode_injective e)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · have := rank_lt_of_lt P B ω h1 h2 hb1 hlt; omega
  · have := rank_lt_of_lt P B ω h2 h1 hb2 hlt; omega

open Classical in
lemma rank_lt (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (h : List ℕ)
    (hb : P.IsBudgetNode ω B h) : rank P B ω h < 2 ^ B - 1 := by
  have := part2 P B ω (insert h ((lists (2 ^ B) B).filter
    (fun h' => P.IsBudgetNode ω B h' ∧ Encodable.encode h' < Encodable.encode h))) (by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hb
      · exact (Finset.mem_filter.mp hx).2.1)
  rw [Finset.card_insert_of_notMem (by simp)] at this
  unfold rank; omega

open Classical in
lemma measurableSet_budget (P : ReplyProtocol ι Ω) (hP : P.IsMeasurable) (B : ℕ) (h : List ℕ) :
    MeasurableSet {ω | P.IsBudgetNode ω B h} := by
  have hask : ∀ h', MeasurableSet {ω | P.ask ω h' = true} :=
    fun h' => (hP h').1 (measurableSet_singleton true)
  have hcost : Measurable (fun ω => P.pathCost ω h + P.len ω h) := by
    unfold pathCost
    exact (Finset.measurable_sum _ (fun j _ => (hP _).2.2.2.1)).add (hP h).2.2.2.1
  simp only [IsBudgetNode, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (hask h) ?_)
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
    rw [Set.ofPred_and]
    exact (hask _).inter ((hP _).2.2.2.1 (MeasurableSet.of_discrete
      (s := {n : ℕ | h[j] < 2 ^ n})))
  · exact hcost (MeasurableSet.of_discrete (s := {n : ℕ | n ≤ B}))

open Classical in
lemma measurable_rank (P : ReplyProtocol ι Ω) (hP : P.IsMeasurable) (B : ℕ) (h : List ℕ) :
    Measurable (fun ω => rank P B ω h) := by
  unfold rank
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ (fun h' _ => Measurable.ite ?_ measurable_const measurable_const)
  rw [Set.ofPred_and]
  exact (measurableSet_budget P hP B h').inter (MeasurableSet.const _)

open Classical in
noncomputable def C3 (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (k : Fin (2 ^ B - 1)) (i : ι) : ℝ :=
  ∑ h ∈ lists (2 ^ B) B,
    if P.IsBudgetNode ω B h ∧ rank P B ω h = k then P.coef ω h i else 0

open Classical in
noncomputable def b3 (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (k : Fin (2 ^ B - 1)) : ℝ :=
  ∑ h ∈ lists (2 ^ B) B,
    if P.IsBudgetNode ω B h ∧ rank P B ω h = k then P.const ω h else 0

open Classical in
lemma C3_eq (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (h : List ℕ) (hb : P.IsBudgetNode ω B h)
    (i : ι) : C3 P B ω ⟨rank P B ω h, rank_lt P B ω h hb⟩ i = P.coef ω h i := by
  unfold C3
  rw [Finset.sum_eq_single_of_mem h (budget_mem P ω B h hb)]
  · simp [hb]
  · intro h' _ hne
    rw [if_neg]
    rintro ⟨hb', hr⟩
    exact hne (rank_inj P B ω h' h hb' hb hr)

open Classical in
lemma b3_eq (P : ReplyProtocol ι Ω) (B : ℕ) (ω : Ω) (h : List ℕ) (hb : P.IsBudgetNode ω B h) :
    b3 P B ω ⟨rank P B ω h, rank_lt P B ω h hb⟩ = P.const ω h := by
  unfold b3
  rw [Finset.sum_eq_single_of_mem h (budget_mem P ω B h hb)]
  · simp [hb]
  · intro h' _ hne
    rw [if_neg]
    rintro ⟨hb', hr⟩
    exact hne (rank_inj P B ω h' h hb' hb hr)

/-- Valid history: every symbol produced by an asked field and in range. -/
def Valid (P : ReplyProtocol ι Ω) (ω : Ω) (h : List ℕ) : Prop :=
  ∀ j (hj : j < h.length), P.ask ω (h.take j) = true ∧ h[j] < 2 ^ P.len ω (h.take j)

lemma valid_append (P : ReplyProtocol ι Ω) (ω : Ω) (h : List ℕ) (r : ℕ) (hv : Valid P ω h)
    (ha : P.ask ω h = true) (hr : r < 2 ^ P.len ω h) : Valid P ω (h ++ [r]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j h.length with hlt | hge
  · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact hv j hlt
  · have hje : j = h.length := by omega
    subst hje
    simp [ha, hr]

lemma pathCost_append (P : ReplyProtocol ι Ω) (ω : Ω) (h : List ℕ) (r : ℕ) :
    P.pathCost ω (h ++ [r]) = P.pathCost ω h + P.len ω h := by
  unfold pathCost
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [List.take_append_of_le_length (Finset.mem_range.mp hj).le]
  · simp

lemma visited (P : ReplyProtocol ι Ω) (S : Set (ι → ℝ)) (B : ℕ) (hS : P.HardBudgetOn S B)
    (θ : ι → ℝ) (hθ : θ ∈ S) (ω : Ω) :
    ∀ j, Valid P ω (P.runFrom θ ω j []) ∧
      (P.ask ω (P.runFrom θ ω j []) = true → P.IsBudgetNode ω B (P.runFrom θ ω j [])) := by
  have hstep : ∀ j, P.runFrom θ ω (j + 1) [] = if P.ask ω (P.runFrom θ ω j []) then
      P.runFrom θ ω j [] ++ [P.reply ω (P.runFrom θ ω j []) θ] else P.runFrom θ ω j [] := by
    intro j; simp only [runFrom_eq]; exact runW_succ' _ _ _ _
  have hvalid : ∀ j, Valid P ω (P.runFrom θ ω j []) := by
    intro j
    induction j with
    | zero => intro j hj; simp [runFrom] at hj
    | succ j ih =>
      rw [hstep]
      split
      · next ha => exact valid_append P ω _ _ ih ha (P.quant_lt _ _ _ ha)
      · exact ih
  intro j
  refine ⟨hvalid j, fun ha => ⟨hvalid j, ha, ?_⟩⟩
  have := hS θ hθ ω (j + 1)
  rw [hstep, if_pos ha, pathCost_append] at this
  exact this

theorem part3 (P : ReplyProtocol ι Ω) (hP : P.IsMeasurable) (S : Set (ι → ℝ)) (B : ℕ)
    (hS : P.HardBudgetOn S B) :
    ∃ D : ExactDesign ι Ω (2 ^ B - 1), D.IsMeasurable ∧
      ∀ θ ∈ S, ∀ ω, D.decision θ ω = P.decision B θ ω := by
  classical
  refine ⟨simDesign P B (2 ^ B - 1) (C3 P B) (b3 P B) (rank P B), ?_, ?_⟩
  · apply simDesign_measurable P hP
    · intro k i
      unfold C3
      refine Finset.measurable_sum _ (fun h _ => Measurable.ite ?_
        ((measurable_pi_apply i).comp (hP h).2.1) measurable_const)
      rw [Set.ofPred_and]
      exact (measurableSet_budget P hP B h).inter
        (measurable_rank P hP B h (measurableSet_singleton _))
    · intro k
      unfold b3
      refine Finset.measurable_sum _ (fun h _ => Measurable.ite ?_ (hP h).2.2.1 measurable_const)
      rw [Set.ofPred_and]
      exact (measurableSet_budget P hP B h).inter
        (measurable_rank P hP B h (measurableSet_singleton _))
    · exact measurable_rank P hP B
  · intro θ hθ ω
    apply simDesign_decision
    intro j _ ha
    set H := P.runFrom θ ω j []
    have hb := (visited P S B hS θ hθ ω j).2 ha
    have hlt := rank_lt P B ω H hb
    simp only [getx, hlt, dif_pos, ExactDesign.obs, simDesign]
    rw [b3_eq P B ω H hb]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [C3_eq P B ω H hb i]

end Sol_DQ_reply_simulation

theorem solution {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (B : ℕ) (Ω : Type)
    [MeasurableSpace Ω] (P : DeepQOperator.ReplyProtocol ι Ω) :
    (P.IsMeasurable → P.IsFixed → P.HardBudgetOn S B →
      ∃ D : DeepQOperator.ExactDesign ι Ω B, D.IsMeasurable ∧
        ∀ θ ∈ S, ∀ ω, D.decision θ ω = P.decision B θ ω) ∧
    (∀ (ω : Ω) (T : Finset (List ℕ)), (∀ h ∈ T, P.IsBudgetNode ω B h) → T.card ≤ 2 ^ B - 1) ∧
    (P.IsMeasurable → P.HardBudgetOn S B →
      ∃ D : DeepQOperator.ExactDesign ι Ω (2 ^ B - 1), D.IsMeasurable ∧
        ∀ θ ∈ S, ∀ ω, D.decision θ ω = P.decision B θ ω) := by
  refine ⟨fun hP hF _ => ?_, fun ω T hT => Sol_DQ_reply_simulation.part2 P B ω T hT,
    fun hP hS => Sol_DQ_reply_simulation.part3 P hP S B hS⟩
  obtain ⟨D, hD, h⟩ := Sol_DQ_reply_simulation.part1 P hP hF B
  exact ⟨D, hD, fun θ _ ω => h θ ω⟩
