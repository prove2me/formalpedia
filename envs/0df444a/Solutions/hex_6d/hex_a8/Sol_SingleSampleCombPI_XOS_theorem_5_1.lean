-- Prove2me | solution 1 for SingleSampleCombPI.XOS.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:40:32.95992+00:00
-- url     : https://prove2.me/submissions/8d79b324-cb13-4dc8-9734-89910c5e2d33

import Mathlib
import Definitions.hex_e7.hex_fe.Def_SingleSampleCombPI_XOS_Algorithms

open SingleSampleCombPI.XOS

open scoped ENNReal

open MeasureTheory

private lemma dom01 {A : Regime} {x : ℝ} (hx : x ∈ A.dom) : x ∈ Set.Icc (0:ℝ) 1 := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | divisible => exact hx



private lemma discrete {n : ℕ} (a : Fin n → Item) (ha : ∀ i, ItemValid .indivisible (a i)) :
    itemOpt .indivisible a = maxOrZero (Finset.univ.filter (fun i => (a i).2 = 1))
      (fun i => (a i).1) := by
  let s := Finset.univ.filter (fun i => (a i).2 = 1)
  let p := fun i => (a i).1
  let v := maxOrZero s p
  have hn : 0 ≤ v := by
    unfold v maxOrZero
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (ha i).1.trans (Finset.le_sup' p hi)
    · exact le_rfl
  apply IsGreatest.csSup_eq
  constructor
  · change ∃ y, ItemFeasible .indivisible a y ∧ v = ∑ i, (a i).1 * y i
    unfold v maxOrZero
    split_ifs with h
    · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' h p
      refine ⟨fun k => if k = i then 1 else 0, ⟨?_, by simp⟩, ?_⟩
      · intro k
        dsimp only
        split_ifs with hk
        · subst k
          exact ⟨by simp [Regime.dom], (Finset.mem_filter.mp hi).2.ge⟩
        · exact ⟨by simp [Regime.dom], (dom01 (ha k).2).1⟩
      · simpa [mul_ite] using he
    · exact ⟨fun _ => 0, ⟨fun i => ⟨by simp [Regime.dom], (dom01 (ha i).2).1⟩, by simp⟩, by simp⟩
  · rintro _ ⟨y, hy, rfl⟩
    calc
      _ ≤ ∑ i, v * y i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hd : y i = 0 ∨ y i = 1 := (hy.1 i).1
        rcases hd with h|h
        · simp [h]
        · have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            le_antisymm (dom01 (ha i).2).2 (h ▸ (hy.1 i).2)⟩
          rw [h, mul_one, mul_one]
          unfold v maxOrZero
          rw [dif_pos (show s.Nonempty from ⟨i, hi⟩)]
          exact Finset.le_sup' p hi
      _ ≤ v := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hn hy.2



private lemma avgConst {X : Type} [Fintype X] [Nonempty X] (c : ℝ≥0∞) :
    avg (fun _ : X => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

private lemma avgLe {X : Type} [Fintype X] {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_right (Finset.sum_le_sum fun x _ => h x) _

private lemma avgMul {X : Type} [Fintype X] (a : ℝ≥0∞) (f : X → ℝ≥0∞) :
    a * avg f = avg (fun x => a * f x) := by
  unfold avg
  rw [mul_left_comm, Finset.mul_sum]



private lemma pushAdd {Ω : Type} (p : RandomSource Ω) (f g : Ω → ℝ≥0∞) :
    pexp p f + pexp p g ≤ pexp p (fun w => f w + g w) := by
  letI := p.space
  exact le_lintegral_add _ _

private lemma pushConst {Ω : Type} (p : RandomSource Ω) (a : ℝ≥0∞) : pexp p (fun _ => a) = a := by
  letI := p.space
  letI := p.isProbability
  rw [pexp, lintegral_const, measure_univ, mul_one]

private lemma pushMul {Ω : Type} (p : RandomSource Ω) (a : ℝ≥0∞) (f : Ω → ℝ≥0∞) :
    a * pexp p f ≤ pexp p (fun w => a * f w) := by
  letI := p.space
  exact lintegral_const_mul_le _ _

private lemma pushLe {Ω : Type} (p : RandomSource Ω) {f g : Ω → ℝ≥0∞}
    (h : ∀ w, f w ≤ g w) : pexp p f ≤ pexp p g := by
  letI := p.space
  exact lintegral_mono h





private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Key := WithBot (Lex (ℝ × ℕ))
private abbrev Assign (n : ℕ) := Fin n → Perm 2
private abbrev Expmt (n : ℕ) := Ranks n × Assign n

private lemma supply {n : ℕ} {r : Fin n → Item} (hr : ∀ i, ItemValid .indivisible (r i)) (i) :
    (r i).2 = 0 ∨ (r i).2 = 1 := (hr i).2

private lemma prev {n : ℕ} (ρ : Perm n) (r : Fin n → Item) (i j : Fin n) :
    (j, r j) ∈ prefixOf ρ r i ↔ ρ.symm j < ρ.symm i := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := List.mem_map.mp h
    have eq : ρ k = j := congrArg Prod.fst he
    rw [← eq, Equiv.symm_apply_apply]
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  · intro h
    exact List.mem_map.mpr ⟨ρ.symm j, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h⟩,
      by simp⟩

private lemma valid7 (n : ℕ) : (alg7 n).Valid := by
  classical
  intro ω s ρ r _ hr
  change Ranks n at ω
  let beat := alg7Beats ω (alg7Threshold ω s)
  let win := fun i => (∀ e ∈ prefixOf ρ r i, ¬ beat e.1 e.2) ∧ beat i (r i)
  change ItemFeasible .indivisible r (fun i => if win i then 1 else 0)
  constructor
  · intro i
    dsimp only
    split_ifs with h
    · exact ⟨by simp [Regime.dom], h.2.1.ge⟩
    · exact ⟨by simp [Regime.dom], (dom01 (hr i).2).1⟩
  · by_cases h : ∃ i, win i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), if_pos hi]
      intro j _ hji
      apply if_neg
      intro hj
      rcases lt_or_gt_of_ne (ρ.symm.injective.ne hji) with hlt|hgt
      · exact hi.1 _ ((prev _ _ _ _).mpr hlt) hj.2
      · exact hj.1 _ ((prev _ _ _ _).mpr hgt) hi.2
    · push Not at h
      simp [h]

private lemma takes {n : ℕ} (ω : Ranks n) (s : Fin 1 → Fin n → Item) (ρ : Perm n) (r : Fin n → Item)
    (h : ∃ i, alg7Beats ω (alg7Threshold ω s) i (r i)) :
    ∃ i, alg7Beats ω (alg7Threshold ω s) i (r i) ∧ spiRun (alg7 n) ω s ρ r i = 1 := by
  classical
  let beat := alg7Beats ω (alg7Threshold ω s)
  let A := Finset.univ.filter fun i => beat i (r i)
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image A ρ.symm
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hwin := (Finset.mem_filter.mp hk).2
  refine ⟨k, hwin, ?_⟩
  simp only [spiRun, alg7]
  apply if_pos
  refine ⟨?_, hwin⟩
  intro e he hb
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  have lt := of_decide_eq_true (List.mem_filter.mp hj).2
  have le := hmin (ρ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  rw [Equiv.symm_apply_apply] at le
  exact lt.not_ge le

private noncomputable def val7 {n : ℕ} (V : Fin n → Fin 2 → Item) (ρ : Perm n) (p : Expmt n) : ℝ :=
  ∑ i, (gogReal V p.2 i).1 * spiRun (alg7 n) p.1 (gogSamples V p.2) ρ (gogReal V p.2) i

private noncomputable def opt7 {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) : ℝ :=
  itemOpt .indivisible (gogReal V p.2)

private noncomputable def sk {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) : Key :=
  key (gogSamples V p.2 0 i) (p.1 (Sum.inl i))

private noncomputable def rk {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) : Key :=
  key (gogReal V p.2 i) (p.1 (Sum.inr i))

private def sp {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) := (gogSamples V p.2 0 i).2 = 1
private def rp {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) := (gogReal V p.2 i).2 = 1
private def high (t : ℝ) (a : Item) := a.2 = 1 ∧ t ≤ a.1
private def realHigh {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :=
  ∃ i, high t (gogReal V p.2 i)
private def sampleHigh {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :=
  ∃ i, high t (gogSamples V p.2 0 i)
private def beats {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i : Fin n) :=
  rp V p i ∧ ∀ j, sp V p j → sk V p j < rk V p i
private def bad {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :=
  ∃ i, beats V p i ∧ (gogReal V p.2 i).1 < t

private lemma keyLe {n : ℕ} {V : Fin n → Fin 2 → Item} {p : Expmt n} {i j : Fin n}
    (h : sk V p j < rk V p i) : (gogSamples V p.2 0 j).1 ≤ (gogReal V p.2 i).1 :=
  (Prod.Lex.le_iff'.mp (WithBot.coe_le_coe.mp h.le)).1

private lemma keyNe {n : ℕ} (V : Fin n → Fin 2 → Item) (p : Expmt n) (i j) : sk V p j ≠ rk V p i := by
  intro h
  have he := WithBot.coe_eq_coe.mp h
  have eq : (p.1 (Sum.inl j)).val = (p.1 (Sum.inr i)).val := congrArg (fun x => (ofLex x).2) he
  have f := p.1.injective (Fin.ext eq)
  contradiction

private lemma success {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) {p : Expmt n} {t : ℝ} (hb : ∃ i, beats V p i) (hn : ¬ bad V t p) :
    t ≤ val7 V ρ p := by
  have iff (i) : beats V p i ↔ alg7Beats p.1 (alg7Threshold p.1 (gogSamples V p.2)) i (gogReal V p.2 i) := by
    unfold beats alg7Beats alg7Threshold
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    simp [sp, rp, sk, rk]
  obtain ⟨i, hi, h⟩ := takes p.1 _ ρ _ (hb.imp fun j hj => (iff j).mp hj)
  have he : t ≤ (gogReal V p.2 i).1 := le_of_not_gt fun ht => hn ⟨i, (iff i).mpr hi, ht⟩
  have hy := valid7 n p.1 (gogSamples V p.2) ρ (gogReal V p.2) (fun _ j => hv j _) (fun j => hv j _)
  unfold val7
  refine le_trans ?_ (Finset.single_le_sum (fun j _ =>
    mul_nonneg (hv j _).1 (dom01 (hy.1 j).1).1) (Finset.mem_univ i))
  rw [h, mul_one]; exact he

private def side {n : ℕ} (H : Fin n → Bool) : Equiv.Perm (Fin n ⊕ Fin n) := by
  let f : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.elim
    (fun i => if H i then Sum.inr i else Sum.inl i)
    (fun i => if H i then Sum.inl i else Sum.inr i)
  have h : Function.Involutive f := by
    rintro (i|i) <;> cases e : H i <;> simp [f,e]
  exact ⟨f, f, h, h⟩

private def move {n : ℕ} (H : Fin n → Bool) (p : Expmt n) : Expmt n :=
  ((side H).trans p.1, fun i => if H i then (Equiv.swap 0 1).trans (p.2 i) else p.2 i)

private lemma moveTwice {n : ℕ} (H : Fin n → Bool) (p : Expmt n) : move H (move H p) = p := by
  apply Prod.ext
  · ext z; rcases z with i|i <;> cases e : H i <;> simp [move, side, e]
  · funext i; ext j; cases e : H i <;> simp [move, e]

private def movePerm {n : ℕ} (H : Fin n → Bool) : Equiv.Perm (Expmt n) :=
  ⟨move H, move H, moveTwice H, moveTwice H⟩

private lemma moved {n : ℕ} (V : Fin n → Fin 2 → Item) (H : Fin n → Bool) (p : Expmt n)
    (i : Fin n) (e : H i = true) :
    gogSamples V (move H p).2 0 i = gogReal V p.2 i ∧
    gogReal V (move H p).2 i = gogSamples V p.2 0 i ∧
    sk V (move H p) i = rk V p i ∧ rk V (move H p) i = sk V p i := by
  have h0 : (0:Fin 1).castSucc = (0:Fin 2) := rfl
  have h1 : Fin.last 1 = 1 := rfl
  simp [move, sk, rk, side, e, gogReal, gogSamples, h0, h1]

private lemma unmoved {n : ℕ} (V : Fin n → Fin 2 → Item) (H : Fin n → Bool) (p : Expmt n)
    (i : Fin n) (e : H i = false) :
    gogSamples V (move H p).2 0 i = gogSamples V p.2 0 i ∧
    gogReal V (move H p).2 i = gogReal V p.2 i := by
  simp [move, e, gogReal, gogSamples]

private abbrev allB {n : ℕ} : Fin n → Bool := fun _ => true

private lemma highFlip {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :
    realHigh V t (move allB p) ↔ sampleHigh V t p := by
  unfold realHigh sampleHigh
  simp_rw [fun i => (moved V allB p i rfl).2.1]

private noncomputable def free {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) : Fin n → Bool := by
  classical
  exact fun i => decide (∀ j, ¬ high t (V i j))

private lemma freeAct {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) (i : Fin n)
    (hr : ¬ high t (gogReal V p.2 i)) (hs : ¬ high t (gogSamples V p.2 0 i)) : free V t i = true := by
  classical
  unfold free
  apply decide_eq_true
  intro j
  obtain ⟨k,rfl⟩ := (p.2 i).surjective j
  fin_cases k
  · exact hs
  · exact hr

private lemma freeKeep {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n) :
    (realHigh V t (move (free V t) p) ↔ realHigh V t p) ∧
    (sampleHigh V t (move (free V t) p) ↔ sampleHigh V t p) := by
  classical
  have h (i) : (high t (gogReal V (move (free V t) p).2 i) ↔ high t (gogReal V p.2 i)) ∧
      (high t (gogSamples V (move (free V t) p).2 0 i) ↔ high t (gogSamples V p.2 0 i)) := by
    cases e : free V t i with
    | false => rw [(unmoved V _ p i e).1, (unmoved V _ p i e).2]; simp
    | true =>
      unfold free at e
      have hh := of_decide_eq_true e
      exact ⟨iff_of_false (hh _) (hh _), iff_of_false (hh _) (hh _)⟩
  exact ⟨exists_congr fun i => (h i).1, exists_congr fun i => (h i).2⟩

private lemma notBadBoth {n : ℕ} (V : Fin n → Fin 2 → Item) (t : ℝ) (p : Expmt n)
    (hs : ¬ sampleHigh V t p) (h : bad V t p) : ¬ bad V t (move (free V t) p) := by
  intro h'
  let H := free V t
  obtain ⟨i, hi, hlow⟩ := h
  obtain ⟨j, hj, hlow'⟩ := h'
  have h1 := moved V H p i (freeAct V t p i (fun h => hlow.not_ge h.2) (fun h => hs ⟨i,h⟩))
  have h2 := moved V H (move H p) j (freeAct V t (move H p) j (fun h => hlow'.not_ge h.2)
    (fun h => hs ((freeKeep V t p).2.mp ⟨j,h⟩)))
  rw [moveTwice] at h2
  have a := hi.2 j (by unfold sp; rw [h2.1]; exact hj.1)
  have b := hj.2 i (by unfold sp; rw [h1.1]; exact hi.1)
  rw [h2.2.2.1] at a
  rw [h1.2.2.1] at b
  exact a.not_ge b.le

private lemma pairWins {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) (p : Expmt n) (t : ℝ) (hr : realHigh V t p) (hs : sampleHigh V t p) :
    t ≤ val7 V ρ p ∨ t ≤ val7 V ρ (move allB p) := by
  classical
  by_cases h : ∃ i, beats V p i
  · left
    refine success hv ρ h ?_
    rintro ⟨i, hi, hlo⟩
    obtain ⟨j,hj⟩ := hs
    exact hlo.not_ge (hj.2.trans (keyLe (hi.2 j hj.1)))
  · right
    obtain ⟨i, hi⟩ := hr
    let A := Finset.univ.filter (rp V p)
    obtain ⟨k, hk, hm⟩ := Finset.exists_max_image A (rk V p)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩
    have he : ¬ ∀ j, sp V p j → sk V p j < rk V p k :=
      fun hg => h ⟨k, (Finset.mem_filter.mp hk).2, hg⟩
    push Not at he
    obtain ⟨j, hj, hjk⟩ := he
    have e (i) := moved V allB p i rfl
    apply success hv ρ (p := move allB p)
    · refine ⟨j, ?_, ?_⟩
      · unfold rp; rw [(e j).2.1]; exact hj
      · intro l hl
        unfold sp at hl
        rw [(e l).1] at hl
        rw [(e l).2.2.1, (e j).2.2.2]
        exact (hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)).trans_lt
          (lt_of_le_of_ne hjk (keyNe V p k j).symm)
    · rintro ⟨l, hl, hlo⟩
      have hh := keyLe (hl.2 i (by unfold sp; rw [(e i).1]; exact hi.1))
      rw [(e i).1] at hh
      exact hlo.not_ge (hi.2.trans hh)

private lemma aloneWins {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) (p : Expmt n) (t : ℝ) (hr : realHigh V t p) (hs : ¬ sampleHigh V t p) :
    t ≤ val7 V ρ p ∨ t ≤ val7 V ρ (move (free V t) p) := by
  have beat (z : Expmt n) (h1 : realHigh V t z) (h2 : ¬ sampleHigh V t z) : ∃ i, beats V z i := by
    obtain ⟨i,hi⟩ := h1
    refine ⟨i, hi.1, ?_⟩
    intro j hj
    have ht : (gogSamples V z.2 0 j).1 < t := lt_of_not_ge (fun h => h2 ⟨j,hj,h⟩)
    exact WithBot.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inl (ht.trans_le hi.2)))
  by_cases h : bad V t p
  · have he := freeKeep V t p
    exact Or.inr (success hv ρ (beat _ (he.1.mpr hr) (mt he.2.mp hs)) (notBadBoth V t p hs h))
  · exact Or.inl (success hv ρ (beat p hr hs) h)

private lemma benchHigh {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (p : Expmt n) (t : ℝ) (ht : 0 < t) (ho : t ≤ opt7 V p) : realHigh V t p := by
  unfold opt7 at ho
  rw [discrete (gogReal V p.2) (fun i => hv i _), maxOrZero] at ho
  split at ho
  · rename_i h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' h (fun i => (gogReal V p.2 i).1)
    exact ⟨i, (Finset.mem_filter.mp hi).2, ho.trans_eq he⟩
  · exact (not_lt_of_ge ho ht).elim

private noncomputable def mark (t a : ℝ) : ℝ := if t ≤ a then 1 else 0

private lemma duo {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) (t : ℝ) (ht : 0 < t) (p : Expmt n) :
    let f := fun z => mark t (val7 V ρ z)
    let g := fun z => mark t (opt7 V z)
    let A := move (allB (n := n))
    let B := move (free V t)
    g p + g (A p) ≤ f p + f (A p) + f (B p) + f (B (A p)) := by
  intro f g A B
  have mm : B (A p) = A (B p) := by
    apply Prod.ext
    · ext z; rcases z with i|i <;> cases e : free V t i <;> simp [A, B, move, side, e, allB]
    · funext i; ext j; cases e : free V t i <;> simp [A, B, move, e, allB]
  have alt : realHigh V t (A p) ↔ sampleHigh V t p := highFlip _ _ _
  have alt' : sampleHigh V t (A p) ↔ realHigh V t p := by
    have h := highFlip V t (A p)
    unfold A at h
    rw [moveTwice] at h
    exact h.symm
  have hpair : realHigh V t p → sampleHigh V t p →
      (t ≤ val7 V ρ p ∨ t ≤ val7 V ρ (A p)) ∧
      (t ≤ val7 V ρ (B p) ∨ t ≤ val7 V ρ (B (A p))) := by
    intro hr hs
    rw [mm]
    exact ⟨pairWins hv ρ p t hr hs, pairWins hv ρ (B p) t ((freeKeep V t p).1.mpr hr)
      ((freeKeep V t p).2.mpr hs)⟩
  have ha := aloneWins hv ρ p t
  have hb := aloneWins hv ρ (A p) t
  have h1 := benchHigh hv p t ht
  have h2 := benchHigh hv (A p) t ht
  change realHigh V t p → ¬ sampleHigh V t p → t ≤ val7 V ρ p ∨ t ≤ val7 V ρ (B p) at ha
  change realHigh V t (A p) → ¬ sampleHigh V t (A p) →
    t ≤ val7 V ρ (A p) ∨ t ≤ val7 V ρ (B (A p)) at hb
  unfold f g mark
  grind

private lemma markBound {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) (t : ℝ) (ht : 0 < t) :
    (∑ p, mark t (opt7 V p)) ≤ 2 * ∑ p, mark t (val7 V ρ p) := by
  let A := movePerm (allB (n := n))
  let B := movePerm (free V t)
  let g := fun z => mark t (opt7 V z)
  let f := fun z => mark t (val7 V ρ z)
  have h : ∑ p, (g p + g (A p)) ≤ ∑ p, (f p + f (A p) + f (B p) + f ((A.trans B) p)) :=
    Finset.sum_le_sum fun p _ => duo hv ρ t ht p
  simp only [Finset.sum_add_distrib, Equiv.sum_comp] at h
  change (∑ p, g p) ≤ 2 * ∑ p, f p
  linarith only [h]

private lemma markInt (a : ℝ) : IntegrableOn (fun t => mark t a) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), mark t a) = max a 0 := by
  have e : (fun t => mark t a) = (Set.Iic a).indicator (fun _ => (1:ℝ)) := by
    funext t; simp [mark, Set.indicator]
  rw [e]
  constructor
  · apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  · rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_one]

private lemma expectation {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) : ENNReal.ofReal (1/2) * ∑ p, ENNReal.ofReal (opt7 V p) ≤
      ∑ p, ENNReal.ofReal (val7 V ρ p) := by
  have hi (a : Expmt n → ℝ) (p) (_ : p ∈ Finset.univ) := (markInt (a p)).1
  have h := setIntegral_mono_on (integrable_finsetSum _ (hi (opt7 V)))
    ((integrable_finsetSum _ (hi (val7 V ρ))).const_mul 2) measurableSet_Ioi
    (fun t ht => markBound hv ρ t ht)
  rw [integral_finsetSum _ (hi (opt7 V)), integral_const_mul, integral_finsetSum _ (hi (val7 V ρ))] at h
  simp_rw [fun a => (markInt a).2] at h
  have e (a : Expmt n → ℝ) : (∑ p, ENNReal.ofReal (a p)) = ENNReal.ofReal (∑ p, max (a p) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => le_max_right _ _)]
    simp
  rw [e (opt7 V), e (val7 V ρ), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h])

private lemma uniformAvg {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ≥0∞) :
    pexp (RandomSource.ofPMF (PMF.uniformOfFintype Ω)) f = avg f := by
  letI : MeasurableSpace Ω := ⊤
  haveI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  change (∫⁻ i, f i ∂(PMF.uniformOfFintype Ω).toMeasure) = _
  rw [lintegral_fintype]
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.uniformOfFintype_apply, mul_comm]

private lemma half7 (n : ℕ) (ρ : Perm n) : (alg7 n).Competitive (1/2) ρ := by
  refine ⟨by norm_num, ?_⟩
  intro V hv
  let f := fun σ : Assign n => ENNReal.ofReal (itemOpt .indivisible (gogReal V σ))
  let g := fun ω : Ranks n => fun σ : Assign n => ENNReal.ofReal (val7 V ρ (ω,σ))
  change ENNReal.ofReal (1/2) * avg f ≤ pexp (RandomSource.ofPMF (PMF.uniformOfFintype (Ranks n)))
    (fun ω => avg (g ω))
  rw [uniformAvg, ← avgConst (X := Ranks n) (avg f)]
  have e (z : Ranks n → Assign n → ℝ≥0∞) : avg (fun ω => avg (z ω)) =
      (Fintype.card (Ranks n) : ℝ≥0∞)⁻¹ * (Fintype.card (Assign n) : ℝ≥0∞)⁻¹ *
        (∑ p : Expmt n, z p.1 p.2) := by
    unfold avg; rw [Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]
  rw [e (fun _ => f), e g, mul_left_comm]
  exact mul_le_mul_right (expectation hv ρ) _

private lemma cost7 (n : ℕ) (ω : (alg7 n).Ω) (s : Fin 1 → Fin n → Item) (ρ : Perm n)
    (r : Fin n → Item) : spiCost (alg7 n) ω s ρ r ≤ 4 * (n+1)^4 := by
  have h (i) : (prefixOf ρ r i).length ≤ n := by
    unfold prefixOf
    rw [List.length_map]
    simpa using (List.length_filter_le (p := fun t => decide (t < ρ.symm i)) (List.finRange n))
  change 2*n + (∑ i, (n + (prefixOf ρ r i).length + 2)) ≤ _
  have u : (∑ i, (n + (prefixOf ρ r i).length + 2)) ≤ ∑ _ : Fin n, (n+n+2) :=
    Finset.sum_le_sum fun i _ => by have := h i; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at u
  nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^4)]

private lemma avgAdd {Ω : Type} [Fintype Ω] (f g : Ω → ℝ≥0∞) :
    avg (fun w => f w + g w) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, mul_add]

private abbrev Order2 := Equiv.refl (Fin 2)

private def trial (M : ℝ) (i j : Fin 2) : Item :=
  (if i = 0 then 1 else if j = 1 then M else 0, 1)

private lemma trialValid {M : ℝ} (hm : 0 ≤ M) (i j : Fin 2) :
    ItemValid .indivisible (trial M i j) := by
  exact ⟨by unfold trial; dsimp only; split_ifs <;> linarith, by simp [trial, Regime.dom]⟩

private noncomputable def first (S : KSPI .indivisible 2 1) (w : S.Ω) : ℝ :=
  S.act w (fun _ i => trial 0 i 0) [] 0 (1,1)

private noncomputable def pay (S : KSPI .indivisible 2 1) (w : S.Ω) (M : ℝ) (σ : Assign 2) : ℝ :=
  ∑ i, (gogReal (trial M) σ i).1 * spiRun S w (gogSamples (trial M) σ) Order2 (gogReal (trial M) σ) i

private lemma firstEq (S : KSPI .indivisible 2 1) (w : S.Ω) (M : ℝ) (σ : Assign 2)
    (h : M = 0 ∨ σ 1 1 = 1) :
    spiRun S w (gogSamples (trial M) σ) Order2 (gogReal (trial M) σ) 0 = first S w := by
  have e : gogSamples (trial M) σ = fun (_ : Fin 1) i => trial 0 i 0 := by
    funext u i
    have h0 : u.castSucc = (0:Fin 2) := by fin_cases u; rfl
    unfold gogSamples
    rw [h0]
    rcases h with h|h
    · simp [trial, h]
    · have hn := (σ 1).injective.ne (show (0:Fin 2) ≠ 1 by decide)
      rw [h] at hn
      fin_cases i
      · rfl
      · change trial M 1 (σ 1 0) = trial 0 1 0
        simp [trial, hn]
  rw [e]
  rfl

private lemma baseline (S : KSPI .indivisible 2 1) (w : S.Ω) (σ : Assign 2) :
    pay S w 0 σ = first S w := by
  unfold pay
  rw [Fin.sum_univ_two, firstEq S w 0 σ (Or.inl rfl)]
  simp [gogReal, trial]

private lemma optTrial {M : ℝ} (hm : 0 ≤ M) (σ : Assign 2) (i : Fin 2) :
    (gogReal (trial M) σ i).1 ≤ itemOpt .indivisible (gogReal (trial M) σ) := by
  rw [discrete (gogReal (trial M) σ) (fun j => trialValid hm j _), maxOrZero]
  have hi : i ∈ Finset.univ.filter (fun j => (gogReal (trial M) σ j).2 = 1) := by
    simp [trial, gogReal]
  rw [dif_pos (show (Finset.univ.filter (fun j => (gogReal (trial M) σ j).2 = 1)).Nonempty from ⟨i,hi⟩)]
  exact Finset.le_sup' (fun j => (gogReal (trial M) σ j).1) hi

private lemma baseGuarantee (S : KSPI .indivisible 2 1) {β : ℝ} (hc : S.Competitive β Order2) :
    ENNReal.ofReal β ≤ pexp S.seed (fun w => ENNReal.ofReal (first S w)) := by
  have h := hc.2 (trial 0) (trialValid le_rfl)
  change _ ≤ pexp S.seed (fun w => avg (fun σ => ENNReal.ofReal (pay S w 0 σ))) at h
  simp_rw [baseline, avgConst] at h
  apply le_trans _ h
  conv_lhs => rw [← mul_one (ENNReal.ofReal β), ← avgConst (X := Assign 2) 1]
  apply mul_le_mul_right
  exact avgLe fun σ => by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (optTrial (M := 0) le_rfl σ 0)

private noncomputable def jackpot (M : ℝ) (σ : Assign 2) : ℝ := (gogReal (trial M) σ 1).1

private lemma chargeFirst (S : KSPI .indivisible 2 1) (hv : S.Valid) (w : S.Ω) {M : ℝ}
    (hm : 0 ≤ M) (σ : Assign 2) :
    ENNReal.ofReal (jackpot M σ) * ENNReal.ofReal (first S w) + ENNReal.ofReal (pay S w M σ) ≤
      ENNReal.ofReal (jackpot M σ) + 1 := by
  let y := spiRun S w (gogSamples (trial M) σ) Order2 (gogReal (trial M) σ)
  have hy : ItemFeasible .indivisible (gogReal (trial M) σ) y :=
    hv _ _ _ _ (fun _ i => trialValid hm i _) (fun i => trialValid hm i _)
  have hb := (dom01 (hy.1 0).1).2
  have h0 := (dom01 (hy.1 0).1).1
  have h1 := (dom01 (hy.1 1).1).1
  have hj : 0 ≤ jackpot M σ := (trialValid hm 1 _).1
  have hp : pay S w M σ = y 0 + jackpot M σ * y 1 := by
    unfold pay
    rw [Fin.sum_univ_two]
    change 1 * y 0 + _ = _
    rw [one_mul]; rfl
  have hn : 0 ≤ first S w := by
    rw [← firstEq S w 0 σ (Or.inl rfl)]
    exact (dom01 ((hv w (gogSamples (trial 0) σ) Order2 (gogReal (trial 0) σ)
      (fun _ i => trialValid le_rfl i _) (fun i => trialValid le_rfl i _)).1 0).1).1
  rw [hp, ← ENNReal.ofReal_mul hj, ← ENNReal.ofReal_add (mul_nonneg hj hn)
    (add_nonneg h0 (mul_nonneg hj h1)), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hj zero_le_one]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : σ 1 1 = 1
  · have e : y 0 = first S w := firstEq S w M σ (Or.inr h)
    have ht := hy.2
    rw [Fin.sum_univ_two] at ht
    rw [← e]
    nlinarith [mul_le_mul_of_nonneg_left ht hj]
  · have eq : jackpot M σ = 0 := by
      change (trial M 1 (σ 1 1)).1 = 0
      simp [trial, h]
    simpa [eq] using hb

private lemma barrier (β : ℝ) (hb : 1/2 < β) (S : KSPI .indivisible 2 1)
    (hv : S.Valid) (hc : S.Competitive β Order2) : False := by
  let N := (Fintype.card (Assign 2) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  let M := N * (2/(2*β-1))
  have hd : 0 < 2*β-1 := by linarith
  have hm : 0 ≤ M := by unfold M; positivity
  let j := fun σ => ENNReal.ofReal (jackpot M σ)
  let J := avg j
  let f := fun w => ENNReal.ofReal (first S w)
  let g := fun w => avg (fun σ => ENNReal.ofReal (pay S w M σ))
  have h1 : J * ENNReal.ofReal β ≤ J * pexp S.seed f := mul_le_mul_right (baseGuarantee S hc) _
  have h2 : ENNReal.ofReal β * J ≤ pexp S.seed g := by
    apply le_trans _ (hc.2 (trial M) (trialValid hm))
    exact mul_le_mul_right (avgLe fun σ => ENNReal.ofReal_le_ofReal (optTrial hm σ 1)) _
  have h3 : J * ENNReal.ofReal β + ENNReal.ofReal β * J ≤ J + 1 := by
    refine (add_le_add (h1.trans (pushMul _ _ _)) h2).trans ?_
    refine (pushAdd S.seed (fun w => J * f w) g).trans ?_
    apply le_trans _ (pushConst S.seed (J+1)).le
    apply pushLe
    intro w
    change avg j * f w + avg (fun σ => ENNReal.ofReal (pay S w M σ)) ≤ avg j + 1
    rw [mul_comm, avgMul, ← avgAdd]
    conv_rhs => rw [← avgConst (X := Assign 2) 1, ← avgAdd]
    exact avgLe fun σ => by rw [mul_comm]; exact chargeFirst S hv w hm σ
  have hj : J ≠ ⊤ := by
    unfold J avg
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))
      (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top))
  have hl : ENNReal.ofReal (2/(2*β-1)) ≤ J := by
    have hl' : ENNReal.ofReal M ≤ ∑ σ, j σ :=
      Finset.single_le_sum (f := j) (fun _ _ => bot_le) (Finset.mem_univ (fun _ => Equiv.refl _))
    refine le_trans ?_ (mul_le_mul_right hl' _)
    change _ ≤ (Fintype.card (Assign 2):ℝ≥0∞)⁻¹ * ENNReal.ofReal (N * (2/(2*β-1)))
    rw [ENNReal.ofReal_mul hn.le, ← mul_assoc, show ENNReal.ofReal N = _ by exact ENNReal.ofReal_natCast _,
      ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hj, ENNReal.one_ne_top⟩) h3
  have h5 := ENNReal.toReal_mono hj hl
  rw [ENNReal.toReal_ofReal (by positivity), div_le_iff₀ hd] at h5
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add hj ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.1.1, ENNReal.toReal_one] at h4
  linarith

theorem solution :
    (∀ n : ℕ, (alg7 n).Valid) ∧
    (∀ (n : ℕ) (ρ : Equiv.Perm (Fin n)), (alg7 n).Competitive (1 / 2) ρ) ∧
    (∃ K : ℕ, ∀ (n : ℕ) (ω : (alg7 n).Ω) (s : Fin 1 → Fin n → Item) (ρ : Equiv.Perm (Fin n))
      (r : Fin n → Item), spiCost (alg7 n) ω s ρ r ≤ K * (n + 1) ^ K) ∧
    ∀ β : ℝ, 1 / 2 < β → ∀ S : (n : ℕ) → KSPI .indivisible n 1,
      (∀ n, (S n).Valid) → ¬ ∀ n, (S n).Competitive β (Equiv.refl (Fin n)) := by
  refine ⟨valid7, half7, ⟨4, cost7⟩, ?_⟩
  intro β hb S hv hc
  exact barrier β hb (S 2) (hv 2) (hc 2)
