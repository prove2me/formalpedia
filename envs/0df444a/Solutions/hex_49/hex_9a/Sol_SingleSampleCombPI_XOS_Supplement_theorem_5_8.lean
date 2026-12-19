-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.theorem_5_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:06.956222+00:00
-- url     : https://prove2.me/submissions/d8c499d3-ab9e-4ba6-b4f9-677c8637079a

import Mathlib
import Definitions.hex_28.hex_7d.Def_SingleSampleCombPI_XOS_Supplement_Scalar

open scoped ENNReal

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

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



open Filter

private lemma gridPoint {M k : ℕ} (hm : 0 < M) (hk : k ≤ M) :
    (k : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (0 : ℝ) < M := by exact_mod_cast hm
  exact ⟨by positivity, (div_le_one h).mpr (by exact_mod_cast hk)⟩

private lemma removeUnit {v : Scalar} (hv : ScalarValid v) {k M : ℕ}
    (hk : 0 < k) (h : k ≤ M) :
    v ((k : ℝ) / M) - v (((k - 1 : ℕ) : ℝ) / M) ≤ v ((k : ℝ) / M) / k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := hv.2.2.2.2 (gridPoint (hk.trans_le h) h) (Set.left_mem_Icc.mpr zero_le_one)
    (show 0 ≤ 1 - 1 / (k : ℝ) by rw [sub_nonneg]; exact (div_le_one hp).mpr h1)
    (show 0 ≤ 1 / (k : ℝ) by positivity) (by ring)
  simp only [smul_eq_mul, hv.1, mul_zero, add_zero] at hc
  rw [Nat.cast_sub hk, Nat.cast_one]
  rw [show (1 - 1 / (k : ℝ)) * (k / (M : ℝ)) = (k - 1 : ℝ) / M by field_simp] at hc
  linarith only [hc, show 1 / (k : ℝ) * v (k / (M : ℝ)) = v (k / (M : ℝ)) / k by ring]

private lemma trimGrid {n M : ℕ} (hm : 0 < M) (r : Fin n → Scalar)
    (hr : ∀ i, ScalarValid (r i)) (G : ℝ) (hg : 0 ≤ G)
    (bound : ∀ k : Fin n → Fin (M+1), (∑ i, (k i).val) ≤ M →
      (∑ i, r i ((k i).val / (M : ℝ))) ≤ G)
    (d : ℕ) (k : Fin n → ℕ) (hk : ∀ i, k i ≤ M) (hs : ∑ i, k i ≤ M + d) :
    (M : ℝ) * (∑ i, r i (k i / (M : ℝ))) ≤ ((M : ℝ) + d) * G := by
  induction d generalizing k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (bound (fun i => ⟨k i, Nat.lt_succ_of_le (hk i)⟩) hs)
      (Nat.cast_nonneg M)
  | succ d ih =>
    rw [Nat.cast_succ]
    by_cases small : ∑ i, k i ≤ M+d
    · linarith [ih k hk small]
    have total : ∑ i, k i = M + d + 1 := by omega
    have total' : ∑ i, (k i : ℝ) = (M : ℝ) + d + 1 := by exact_mod_cast total
    let T := ∑ j, r j (k j / (M : ℝ))
    let S := (M : ℝ) + d + 1
    obtain ⟨i, hi, loss⟩ : ∃ i, 0 < k i ∧ S *
        (r i (k i / (M : ℝ)) - r i (((k i - 1 : ℕ) : ℝ) / M)) ≤ T := by
      by_contra! hc
      have lt (i : Fin n) (hi : 0 < k i) : (k i : ℝ) * T < S * r i (k i / (M : ℝ)) := by
        have hh := (hc i hi).trans_le (mul_le_mul_of_nonneg_left (removeUnit (hr i) hi (hk i))
          (show 0 ≤ S by unfold S; positivity))
        rw [← mul_div_assoc, lt_div_iff₀ (by positivity : (0:ℝ) < k i), mul_comm T] at hh
        exact hh
      have somePos : ∃ i, 0 < k i := by
        by_contra! he
        simp [fun i => Nat.eq_zero_of_le_zero (he i)] at total
      obtain ⟨i, hi⟩ := somePos
      have hsum := Finset.sum_lt_sum (s := Finset.univ) (f := fun j => (k j : ℝ) * T)
        (g := fun j => S * r j (k j / (M : ℝ))) (fun j _ => by
          rcases Nat.eq_zero_or_pos (k j) with h|h
          · simp [h, (hr j).1]
          · exact (lt j h).le) ⟨i, Finset.mem_univ _, lt i hi⟩
      rw [← Finset.sum_mul, ← Finset.mul_sum, total'] at hsum
      exact (lt_irrefl (S * T)) hsum
    let l := Function.update k i (k i - 1)
    have hl (j : Fin n) : l j ≤ M := by
      by_cases h : j = i
      · subst j; simpa [l] using (Nat.sub_le (k i) 1).trans (hk i)
      · simpa [l, h] using hk j
    have eq (j : Fin n) (hj : j ∈ Finset.univ.erase i) : l j = k j :=
      Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    have sl : ∑ j, l j ≤ M+d := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_congr rfl eq]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at total
      simp only [l, Function.update_self]
      change (∑ x ∈ Finset.univ.erase i, k x) + (k i - 1) ≤ M + d
      omega
    have h := ih l hl sl
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        Finset.sum_congr rfl (show ∀ j ∈ Finset.univ.erase i,
          r j (l j / (M : ℝ)) = r j (k j / (M : ℝ)) from fun j hj => by rw [eq j hj]),
        show l i = k i - 1 by simp [l]] at h
    have h' : (M : ℝ) * (T - (r i (k i / (M : ℝ)) - r i (((k i - 1 : ℕ) : ℝ) / M))) ≤
        ((M : ℝ) + d) * G := by
      unfold T
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      linarith only [h]
    change (M : ℝ) * T ≤ _
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < M + d by positivity)
    have hs' : 0 ≤ S := by unfold S; positivity
    have hprod := mul_le_mul_of_nonneg_left h' hs'
    have hloss := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg M)
    unfold S at hprod hloss
    linarith only [hprod, hloss]


private lemma gridTheorem {n : ℕ} (r : Fin n → Scalar) (hr : ∀ i, ScalarValid (r i)) :
    (∀ M : ℕ, 1 ≤ M → (M:ℝ)/(M+n) * scalarOpt r ≤ scalarGridOpt M r) ∧
    Filter.Tendsto (fun M : ℕ => scalarGridOpt M r) Filter.atTop (nhds (scalarOpt r)) := by
  have bounded : BddAbove {z | ∃ x, scalarFeasible x ∧ z = ∑ i, r i (x i)} := by
    refine ⟨∑ i, r i 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_le_sum fun i _ => (hr i).2.2.1 (hx.1 i)
      (Set.right_mem_Icc.mpr zero_le_one) (hx.1 i).2
  have feasible (M : ℕ) (hm : 1 ≤ M) (k : Fin n → Fin (M+1)) (hk : ∑ i, (k i).val ≤ M) :
      scalarFeasible (fun i => (k i).val / (M:ℝ)) := by
    refine ⟨fun i => gridPoint hm (Nat.le_of_lt_succ (k i).isLt), ?_⟩
    rw [← Finset.sum_div, div_le_one (by positivity : (0:ℝ) < M)]
    exact_mod_cast hk
  have sandwich (M : ℕ) (hm : 1 ≤ M) : (M:ℝ)/(M+n) * scalarOpt r ≤ scalarGridOpt M r ∧
      scalarGridOpt M r ≤ scalarOpt r := by
    let W := {z | ∃ k : Fin n → Fin (M+1), (∑ i, (k i).val) ≤ M ∧
      z = ∑ i, r i ((k i).val / (M:ℝ))}
    have incl : W ⊆ {z | ∃ x, scalarFeasible x ∧ z = ∑ i, r i (x i)} := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, feasible M hm k hk, rfl⟩
    have zero : 0 ∈ W := ⟨fun _ => 0, by simp, by simp [fun i => (hr i).1]⟩
    have gb := bounded.mono incl
    have gn : 0 ≤ scalarGridOpt M r := le_csSup gb zero
    refine ⟨?_, csSup_le_csSup bounded ⟨0, zero⟩ incl⟩
    have pm : (0:ℝ) < M := by positivity
    have pd : (0:ℝ) < M + n := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ pd, mul_comm (scalarGridOpt M r), ← le_div_iff₀' pm]
    apply csSup_le ⟨0, incl zero⟩
    rintro _ ⟨x, hx, rfl⟩
    let k := fun i => ⌈x i * (M:ℝ)⌉₊
    have hk (i) : k i ≤ M := Nat.ceil_le.mpr (mul_le_of_le_one_left pm.le (hx.1 i).2)
    have hs : ∑ i, k i ≤ M+n := by
      have hsum : ∑ i, (k i : ℝ) ≤ (M:ℝ)+n := calc
        _ ≤ ∑ i, (x i * (M:ℝ) + 1) := Finset.sum_le_sum fun i _ =>
          (Nat.ceil_lt_add_one (mul_nonneg (hx.1 i).1 pm.le)).le
        _ ≤ _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact add_le_add_left (mul_le_of_le_one_left pm.le hx.2) _
      exact_mod_cast hsum
    rw [le_div_iff₀' pm]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun i => r i (k i / (M:ℝ)))
      (fun i _ => (hr i).2.2.1 (hx.1 i) (gridPoint hm (hk i))
        ((le_div_iff₀ pm).mpr (Nat.le_ceil _)))) pm.le) ?_
    exact trimGrid hm r hr _ gn (fun l hl => le_csSup gb ⟨l, hl, rfl⟩) n k hk hs
  refine ⟨fun M hm => (sandwich M hm).1, ?_⟩
  have htop : Tendsto (fun M : ℕ => (M:ℝ)+n) atTop atTop :=
    tendsto_atTop_mono (fun M => le_add_of_nonneg_right (Nat.cast_nonneg n)) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun M : ℕ => (M:ℝ)/(M+n)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (n:ℝ))).div_atTop htop)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with M hM
    field_simp
    <;> ring
  have lim := hlim.mul_const (scalarOpt r)
  rw [one_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun M hM => (sandwich M hM).1)
    ((eventually_ge_atTop 1).mono fun M hM => (sandwich M hM).2)


private lemma emono {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avgR f ≤ avgR g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

private lemma ec {X : Type} [Fintype X] [Nonempty X] (c : ℝ) : avgR (fun _ : X => c) = c := by
  have h : (Fintype.card X:ℝ) ≠ 0 := by positivity
  simp [avgR, ← mul_assoc, h]

private lemma es {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avgR (fun x => ∑ y, f x y) = ∑ y, avgR (fun x => f x y) := by
  unfold avgR; rw [Finset.sum_comm, Finset.mul_sum]

private lemma ex {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avgR (fun x => avgR (f x)) = avgR (fun y => avgR (fun x => f x y)) := by
  unfold avgR; simp only [← Finset.mul_sum]; rw [Finset.sum_comm, mul_left_comm]

private lemma ep {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avgR f = avgR (fun x => avgR (fun y => f (x,y))) := by
  unfold avgR
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  ring

private lemma emul {X : Type} [Fintype X] (a : ℝ) (f : X → ℝ) :
    a * avgR f = avgR (fun x => a * f x) := by unfold avgR; rw [mul_left_comm, Finset.mul_sum]

private lemma ereindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avgR (fun x => f (e x)) = avgR f := by unfold avgR; rw [Equiv.sum_comp, Fintype.card_congr e]

private lemma ofAvg {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (avgR f) = avg (fun x => ENNReal.ofReal (f x)) := by
  unfold avgR avg
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun x _ => h x)]

private lemma eapply {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] (k : X) (f : X → ℝ) :
    avgR (fun π : Equiv.Perm X => f (π k)) = avgR f := by
  have eq (j : X) : avgR (fun π : Equiv.Perm X => f (π j)) =
      avgR (fun π : Equiv.Perm X => f (π k)) := by
    simpa using ereindex (Equiv.mulRight (Equiv.swap k j)) (fun π => f (π k))
  have h := ex (fun π : Equiv.Perm X => fun j => f (π j))
  have hx (π : Equiv.Perm X) : avgR (fun j => f (π j)) = avgR f := ereindex π f
  simp_rw [hx, ec, eq, ec] at h
  exact h.symm

private lemma eproject {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [DecidableEq Y]
    (i : Y) (f : X → ℝ) : avgR (fun p : Y → X => f (p i)) = avgR f := by
  let E : Equiv.Perm ((Y → X) × X) := {
    toFun := fun p => (Function.update p.1 i p.2, p.1 i)
    invFun := fun p => (Function.update p.1 i p.2, p.1 i)
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  have h := ereindex E (fun p => f p.2)
  rw [ep, ep (fun p : (Y → X) × X => f p.2)] at h
  simpa [E, ec] using h

private lemma indep {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : Y → X → ℝ) :
    avgR (fun p : Y → X => ∏ i, f i (p i)) = ∏ i, avgR (f i) := by
  unfold avgR
  rw [Finset.prod_mul_distrib, Fintype.prod_sum f, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow, inv_pow]

private lemma expLower {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) :
    (1-Real.exp (-1)) * ∑ i, p i ≤ 1 - ∏ i, (1-p i) := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ))
    (sub_nonneg.mpr hs) hn (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg_one, Real.exp_zero] at h
  have le : ∏ i, (1-p i) ≤ Real.exp (-(∑ i, p i)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => sub_nonneg.mpr
      ((Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans hs)) ?_
    intro i _; linarith [Real.add_one_le_exp (-p i)]
  linarith

private lemma halfReal {n : ℕ} {V : Fin n → Fin 2 → Item} (hv : ∀ i k, ItemValid .indivisible (V i k))
    (ρ : Perm n) : 1/2 * avgR (fun σ => itemOpt .indivisible (gogReal V σ)) ≤
      avgR (fun σ => avgR (fun ω => val7 V ρ (ω,σ))) := by
  have hi (a : Expmt n → ℝ) (p) (_ : p ∈ Finset.univ) := (markInt (a p)).1
  have h := setIntegral_mono_on (integrable_finsetSum _ (hi (opt7 V)))
    ((integrable_finsetSum _ (hi (val7 V ρ))).const_mul 2) measurableSet_Ioi
    (fun t ht => markBound hv ρ t ht)
  rw [integral_finsetSum _ (hi (opt7 V)), integral_const_mul, integral_finsetSum _ (hi (val7 V ρ))] at h
  simp_rw [fun a => (markInt a).2] at h
  have hopt (p : Expmt n) : 0 ≤ opt7 V p := by
    unfold opt7
    apply le_csSup
    · refine ⟨∑ i, (gogReal V p.2 i).1 * (gogReal V p.2 i).2, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy.1 i).2 (hv i _).1
    · exact ⟨fun _ => 0, ⟨fun i => ⟨by simp [Regime.dom], (dom01 (hv i _).2).1⟩, by simp⟩, by simp⟩
  have hval (p : Expmt n) : 0 ≤ val7 V ρ p := by
    have h := valid7 n p.1 (gogSamples V p.2) ρ (gogReal V p.2) (fun _ j => hv j _) (fun j => hv j _)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i _).1 (dom01 (h.1 i).1).1
  simp_rw [fun p => max_eq_left (hopt p), fun p => max_eq_left (hval p)] at h
  have b : 1/2 * avgR (opt7 V) ≤ avgR (val7 V ρ) := by
    unfold avgR
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
  rw [ep (opt7 V), ep (val7 V ρ), ex (fun ω σ => val7 V ρ (ω, σ))] at b
  change 1/2 * avgR (fun _ : Ranks n => avgR (fun σ => itemOpt .indivisible (gogReal V σ))) ≤ _ at b
  rwa [ec] at b

private noncomputable def delta (v : Scalar) (M k : ℕ) := v (((k:ℝ)+1) / M) - v (k/(M:ℝ))

private lemma deltaMono {v : Scalar} (hv : ScalarValid v) {M a b : ℕ} (hab : a ≤ b) (hb : b < M) :
    delta v M b ≤ delta v M a := by
  have hm : (0:ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    apply le_trans _ (ih (by omega))
    have hc := hv.2.2.2.slope_anti_adjacent
      (gridPoint (M := M) (k := b) (by omega) (by omega))
      (gridPoint (M := M) (k := b+2) (by omega) (by omega))
      (show (b:ℝ)/M < (↑(b+1:ℕ):ℝ)/M from div_lt_div_of_pos_right (by push_cast; linarith) hm)
      (div_lt_div_of_pos_right (by push_cast; linarith) hm)
    have h1 : ((↑(b+2:ℕ):ℝ)/M - (↑(b+1:ℕ):ℝ)/M) = 1/M := by push_cast; ring
    have h2 : ((↑(b+1:ℕ):ℝ)/M - (b:ℝ)/M) = 1/M := by push_cast; ring
    rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)] at hc
    unfold delta
    rw [show (↑(b+1:ℕ):ℝ) + 1 = ↑(b+2:ℕ) by push_cast; ring]
    simpa only [Nat.cast_succ] using hc

private lemma deltaNN {v : Scalar} (hv : ScalarValid v) {M : ℕ} (j : Fin M) : 0 ≤ scalarMarginal M v j := by
  have h : 0 < M := Nat.zero_lt_of_lt j.isLt
  unfold scalarMarginal
  rw [← Nat.cast_succ]
  exact sub_nonneg.mpr (hv.2.2.1 (gridPoint h j.isLt.le) (gridPoint h j.isLt)
    (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg M)))

private lemma sumPrefix {M k : ℕ} (hk : k ≤ M) (f : ℕ → ℝ) :
    (∑ j : Fin M, if j.val < k then f j else 0) = ∑ j ∈ Finset.range k, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then f j else 0), ← Finset.sum_filter]
  congr 1
  ext j; simp; omega

private lemma deltaPrefix {v : Scalar} (hv : ScalarValid v) {M k : ℕ} (hk : k ≤ M) :
    (∑ j : Fin M, if j.val < k then scalarMarginal M v j else 0) = v (k / (M:ℝ)) := by
  change (∑ j : Fin M, if j.val < k then delta v M j.val else 0) = _
  rw [sumPrefix hk (delta v M)]
  unfold delta
  simp_rw [← Nat.cast_succ]
  rw [Finset.sum_range_sub (fun j => v (j / (M:ℝ)))]
  simp [hv.1]

private lemma bestPrefix {v : Scalar} (hv : ScalarValid v) {M : ℕ}
    (π : Perm M) (a : Fin M → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (∑ i, scalarMarginal M v (π i) * a i) ≤ v ((∑ i, a i) / (M:ℝ)) := by
  let r := ∑ i, a i
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => (ha i).1
  have hr1 : r ≤ M := by simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ha i).2))
  let k := ⌊r⌋₊
  have hle : k ≤ M := Nat.floor_le_of_le hr1
  have lower : (k:ℝ) ≤ r := Nat.floor_le hr
  by_cases e : k=M
  · have eq : r = M := le_antisymm hr1 (e ▸ lower)
    refine le_trans (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (deltaNN hv _) (ha i).2) ?_
    rw [Equiv.sum_comp π (scalarMarginal M v)]
    have h := deltaPrefix hv (le_refl M)
    simp only [Fin.isLt, if_true] at h
    exact h.trans_le (le_of_eq (by rw [← eq]))
  · have hkm : k < M := lt_of_le_of_ne hle e
    let d := delta v M k
    have point (i) : scalarMarginal M v (π i) * a i ≤
        (if (π i).val < k then scalarMarginal M v (π i) else 0) +
          d * (a i - if (π i).val < k then 1 else 0) := by
      split_ifs with hi
      · have hd : d ≤ scalarMarginal M v (π i) := deltaMono hv hi.le hkm
        nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (ha i).2)]
      · have hd : scalarMarginal M v (π i) ≤ d := deltaMono hv (le_of_not_gt hi) (π i).isLt
        simpa using mul_le_mul_of_nonneg_right hd (ha i).1
    refine (Finset.sum_le_sum (fun i _ => point i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Equiv.sum_comp π (fun j => if j.val < k then scalarMarginal M v j else 0),
      Equiv.sum_comp π (fun j => if j.val < k then (1:ℝ) else 0), deltaPrefix hv hle,
      sumPrefix hle (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    change v _ + d * (r-k) ≤ v (r/(M:ℝ))
    have hu : r < k+1 := Nat.lt_floor_add_one r
    have ht := hv.2.2.2.2 (gridPoint (M := M) (by omega) hle) (gridPoint (by omega) hkm)
      (show 0 ≤ 1-(r-k) by linarith) (sub_nonneg.mpr lower) (by ring)
    simp only [smul_eq_mul, Nat.cast_succ] at ht
    rw [show (1-(r-k)) * ((k:ℝ)/M) + (r-k) * ((k+1:ℝ)/M) = r/M by ring] at ht
    unfold d delta
    linarith only [ht]

private abbrev Picks (n M : ℕ) := Fin n → Perm M

private noncomputable def unitSlot {n M : ℕ} (r : Fin n → Scalar) (p : Picks n M) (j : Fin M) :
    Fin n → Item := fun i => (scalarMarginal M (r i) (p i j), 1)

private lemma slotGood {n M : ℕ} {r : Fin n → Scalar} (hr : ∀ i, ScalarValid (r i))
    (p : Picks n M) (j : Fin M) (i) : ItemValid .indivisible (unitSlot r p j i) :=
  ⟨deltaNN (hr i) _, by simp [unitSlot, Regime.dom]⟩

private noncomputable def bestSlot {n M : ℕ} (r : Fin n → Scalar) (j : Fin M) (p : Picks n M) :=
  itemOpt .indivisible (unitSlot r p j)

private lemma slotGe {n M : ℕ} {r : Fin n → Scalar} (hr : ∀ i, ScalarValid (r i))
    (p : Picks n M) (j : Fin M) (i) : scalarMarginal M (r i) (p i j) ≤ bestSlot r j p := by
  unfold bestSlot
  rw [discrete _ (slotGood hr p j), maxOrZero]
  have h : i ∈ Finset.univ.filter (fun k => (unitSlot r p j k).2 = 1) := by simp [unitSlot]
  rw [dif_pos (show (Finset.univ.filter (fun k => (unitSlot r p j k).2 = 1)).Nonempty from ⟨i,h⟩)]
  exact Finset.le_sup' (fun k => (unitSlot r p j k).1) h

private lemma slotNN {n M : ℕ} {r : Fin n → Scalar} (hr : ∀ i, ScalarValid (r i))
    (j : Fin M) (p : Picks n M) : 0 ≤ bestSlot r j p := by
  rcases isEmpty_or_nonempty (Fin n) with h|h
  · unfold bestSlot; rw [discrete _ (slotGood hr p j)]; simp [maxOrZero]
  · obtain ⟨i⟩ := h
    exact (deltaNN (hr i) _).trans (slotGe hr p j i)

private lemma occupied {n M : ℕ} (hm : 1 ≤ M) {r : Fin n → Scalar} (hr : ∀ i, ScalarValid (r i))
    (j : Fin M) (k : Fin n → Fin (M+1)) (hk : ∑ i, (k i).val ≤ M) (t : ℝ) :
    (1-Real.exp (-1)) * (∑ i, avgR (fun l : Fin M =>
      if l.val < (k i).val then mark t (scalarMarginal M (r i) l) else 0)) ≤
      avgR (fun p : Picks n M => mark t (bestSlot r j p)) := by
  letI : NeZero M := ⟨by omega⟩
  let b := fun i (l : Fin M) => if l.val < (k i).val then mark t (scalarMarginal M (r i) l) else 0
  let a := fun i => avgR (b i)
  have nn (i l) : 0 ≤ b i l := by unfold b mark; split_ifs <;> norm_num
  have a0 (i) : 0 ≤ a i := by simpa [ec] using emono (f := fun _ => (0:ℝ)) (nn i)
  have a1 : ∑ i, a i ≤ 1 := by
    have h (i) : a i ≤ (k i).val / (M:ℝ) := by
      have hb : ∀ l : Fin M, b i l ≤ if l.val < (k i).val then 1 else 0 := by
        intro l; unfold b mark; split_ifs <;> norm_num
      apply (emono hb).trans
      unfold avgR
      rw [sumPrefix (Nat.le_of_lt_succ (k i).isLt) (fun _ => 1)]
      simp [div_eq_inv_mul]
    refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
    rw [← Finset.sum_div, div_le_one (by positivity : (0:ℝ) < M)]
    exact_mod_cast hk
  refine (expLower a a0 a1).trans ?_
  let f := fun i (π : Perm M) => 1 - b i (π j)
  have eq (i) : avgR (f i) = 1 - a i := by
    refine (eapply j (fun l => 1 - b i l)).trans ?_
    unfold a avgR
    rw [Finset.sum_sub_distrib, mul_sub]
    exact congrArg (fun x => x - _) (ec (X := Fin M) (1:ℝ))
  simp_rw [← eq]
  rw [← indep f]
  have p (z : Picks n M) : 1 ≤ mark t (bestSlot r j z) + ∏ i, f i (z i) := by
    by_cases h : t ≤ bestSlot r j z
    · rw [mark, if_pos h]
      exact le_add_of_nonneg_right (Finset.prod_nonneg fun i _ => by
        unfold f b mark; split_ifs <;> norm_num)
    · have h1 (i) : f i (z i) = 1 := by
        have hl := not_le.mpr ((slotGe hr z j i).trans_lt (lt_of_not_ge h))
        simp [f,b,mark,hl]
      simp [h1, mark, h]
  have u := emono p
  rw [ec] at u
  unfold avgR at u ⊢
  rw [Finset.sum_add_distrib, mul_add] at u
  linarith only [u]

private lemma markAvg {X : Type} [Fintype X] (a : X → ℝ) (h : ∀ x, 0 ≤ a x) :
    IntegrableOn (fun t => avgR (fun x => mark t (a x))) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0:ℝ), avgR (fun x => mark t (a x))) = avgR a := by
  have hi (x) (_ : x ∈ Finset.univ) := (markInt (a x)).1
  unfold avgR
  refine ⟨(integrable_finsetSum _ hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hi]
  simp_rw [fun x => (markInt (a x)).2, fun x => max_eq_left (h x)]

private lemma slotLower {n M : ℕ} (hm : 1 ≤ M) {r : Fin n → Scalar} (hr : ∀ i, ScalarValid (r i))
    (j : Fin M) (k : Fin n → Fin (M+1)) (hk : ∑ i, (k i).val ≤ M) :
    (1-Real.exp (-1)) * ((M:ℝ)⁻¹ * ∑ i, r i ((k i).val/(M:ℝ))) ≤ avgR (bestSlot r j) := by
  let d := fun i (l : Fin M) => if l.val < (k i).val then scalarMarginal M (r i) l else 0
  have hd (i l) : 0 ≤ d i l := by unfold d; split <;> [exact deltaNN (hr i) _; exact le_rfl]
  have hi (i) (_ : i ∈ Finset.univ) := (markAvg (d i) (hd i)).1
  have hu := markAvg _ (slotNN hr j)
  have h := setIntegral_mono_on ((integrable_finsetSum _ hi).const_mul (1-Real.exp (-1)))
    hu.1 measurableSet_Ioi (by
      intro t ht
      have eq (i) (l : Fin M) : mark t (d i l) =
          if l.val < (k i).val then mark t (scalarMarginal M (r i) l) else 0 := by
        unfold d mark; split_ifs <;> first | rfl | exact ((not_le.mpr ht) (by assumption)).elim
      simp only [eq]
      exact occupied hm hr j k hk t)
  rw [hu.2, integral_const_mul, integral_finsetSum _ hi] at h
  have eq (i) : avgR (d i) = (M:ℝ)⁻¹ * r i ((k i).val/(M:ℝ)) := by
    unfold avgR d
    rw [Fintype.card_fin, deltaPrefix (hr i) (Nat.le_of_lt_succ (k i).isLt)]
  simp_rw [fun i => (markAvg _ (hd i)).2, eq, ← Finset.mul_sum] at h
  exact h

private abbrev PairP (n M : ℕ) := Picks n M × Picks n M
private abbrev Rvec (n M : ℕ) := Fin M → Ranks n
private abbrev Coin (n : ℕ) := Fin n → Bool

private noncomputable def take7 {n M : ℕ} (p : PairP n M) (ω : Rvec n M) (ρ : Perm n)
    (s r : Fin n → Scalar) (j : Fin M) : Fin n → ℝ :=
  spiRun (alg7 n) (ω j) (fun _ => unitSlot s p.1 j) ρ (unitSlot r p.2 j)

private lemma runs {n M : ℕ} (p : PairP n M) (ω : Rvec n M) (ρ : Perm n)
    (s r : Fin n → Scalar) (i) :
    scalarRun (alg9 n M) (p.1,p.2,ω) s r ρ i = (∑ j, take7 p ω ρ s r j i) / (M:ℝ) := by
  simp only [scalarRun, alg9, take7, spiRun, unitSlot, prefixOf, List.map_map, Function.comp_def]
  rfl

private lemma takeFeas {n M : ℕ} (p : PairP n M) (ω : Rvec n M) (ρ : Perm n) {s r : Fin n → Scalar}
    (hs : ∀ i, ScalarValid (s i)) (hr : ∀ i, ScalarValid (r i)) (j) :
    ItemFeasible .indivisible (unitSlot r p.2 j) (take7 p ω ρ s r j) :=
  valid7 n _ _ _ _ (fun _ => slotGood hs p.1 j) (slotGood hr p.2 j)

private lemma valid9 {n M : ℕ} (hm : 1 ≤ M) : (alg9 n M).Valid := by
  rintro ⟨a,b,ω⟩ s r ρ hs hr
  let p : PairP n M := (a,b)
  have h := takeFeas p ω ρ hs hr
  have pos : (0:ℝ) < M := by positivity
  constructor
  · intro i
    rw [runs p]
    exact ⟨div_nonneg (Finset.sum_nonneg fun j _ => (dom01 ((h j).1 i).1).1) pos.le,
      (div_le_one pos).mpr (by simpa using (Finset.sum_le_sum (s := Finset.univ)
        fun j _ => (dom01 ((h j).1 i).1).2))⟩
  · change (∑ i, scalarRun (alg9 n M) (p.1,p.2,ω) s r ρ i) ≤ 1
    simp_rw [runs p]
    rw [← Finset.sum_div, div_le_one pos, Finset.sum_comm]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => (h j).2)

private noncomputable def smp {n : ℕ} (V : Fin n → Fin 2 → Scalar) (c : Coin n) :=
  fun i => (gogPair (V i) (c i)).1
private noncomputable def realV {n : ℕ} (V : Fin n → Fin 2 → Scalar) (c : Coin n) :=
  fun i => (gogPair (V i) (c i)).2

private lemma good {n : ℕ} {V : Fin n → Fin 2 → Scalar} (h : ∀ i t, ScalarValid (V i t))
    (c : Coin n) (i) : ScalarValid (smp V c i) ∧ ScalarValid (realV V c i) := by
  unfold smp realV gogPair; cases c i <;> simp [h]

private noncomputable def raw {n M : ℕ} (V : Fin n → Fin 2 → Scalar) (ρ : Perm n) (j : Fin M)
    (c : Coin n) (p : PairP n M) (ω : Ranks n) :=
  ∑ i, scalarMarginal M (realV V c i) (p.2 i j) *
    spiRun (alg7 n) ω (fun _ => unitSlot (smp V c) p.1 j) ρ (unitSlot (realV V c) p.2 j) i

private noncomputable def welfare {n M : ℕ} (V : Fin n → Fin 2 → Scalar) (ρ : Perm n)
    (w : ScalarSeed n M) (c : Coin n) := ∑ i, realV V c i
      (scalarRun (alg9 n M) w (smp V c) (realV V c) ρ i)

private lemma pointBound {n M : ℕ} {V : Fin n → Fin 2 → Scalar} (h : ∀ i t, ScalarValid (V i t))
    (ρ : Perm n) (p : PairP n M) (ω : Rvec n M) (c : Coin n) :
    (∑ j, raw V ρ j c p (ω j)) ≤ welfare V ρ (p.1,p.2,ω) c := by
  have hs (i) := (good h c i).1
  have hr (i) := (good h c i).2
  unfold raw welfare
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [runs p]
  exact bestPrefix (hr i) (p.2 i) (fun j => take7 p ω ρ (smp V c) (realV V c) j i)
    (fun j => dom01 ((takeFeas p ω ρ hs hr j).1 i).1)

private def coinPerm : Bool ≃ Perm 2 where
  toFun c := if c then Equiv.swap 0 1 else 1
  invFun π := decide (π 0 = 1)
  left_inv := by decide
  right_inv := by
    intro π
    have he : π 0 ≠ π 1 := π.injective.ne (by decide)
    ext i
    fin_cases i <;> simp only [decide_eq_true_eq, Equiv.Perm.one_apply]
    all_goals split_ifs with h <;> simp <;> omega

private def coinArray (n : ℕ) : Coin n ≃ Assign n := Equiv.piCongrRight (fun _ => coinPerm)

private def swapP {n M : ℕ} (c : Coin n) : Equiv.Perm (PairP n M) := by
  let f := fun p : PairP n M => ((fun i => if c i then p.2 i else p.1 i),
    (fun i => if c i then p.1 i else p.2 i))
  have h : Function.Involutive f := by
    intro p; apply Prod.ext <;> funext i <;> cases e : c i <;> simp [f,e]
  exact ⟨f,f,h,h⟩

private noncomputable def slots {n M : ℕ} (V : Fin n → Fin 2 → Scalar) (p : PairP n M)
    (j : Fin M) := fun i (a : Fin 2) =>
    (scalarMarginal M (V i a) (if a = 0 then p.1 i j else p.2 i j), (1:ℝ))

private lemma slotEq {n M : ℕ} (V : Fin n → Fin 2 → Scalar) (j : Fin M) (c : Coin n) (p : PairP n M) :
    gogSamples (slots V p j) (coinArray n c) = (fun _ : Fin 1 => unitSlot (smp V c) ((swapP c p).1) j) ∧
    gogReal (slots V p j) (coinArray n c) = unitSlot (realV V c) ((swapP c p).2) j := by
  constructor
  · funext t i
    have h0 : t.castSucc = (0:Fin 2) := by fin_cases t; rfl
    change slots V p j i (coinPerm (c i) t.castSucc) = _
    rw [h0]
    cases h : c i <;> simp [slots, coinPerm, unitSlot, smp, gogPair, swapP,h]
  · funext i
    change slots V p j i (coinPerm (c i) 1) = _
    cases h : c i <;> simp [slots, coinPerm, unitSlot, realV, gogPair, swapP,h]

private lemma perSlot {n M : ℕ} {V : Fin n → Fin 2 → Scalar} (h : ∀ i t, ScalarValid (V i t))
    (ρ : Perm n) (j : Fin M) :
    1/2 * avgR (fun c => avgR (fun p : PairP n M => bestSlot (realV V c) j p.2)) ≤
    avgR (fun c => avgR (fun p => avgR (raw V ρ j c p))) := by
  have point (p : PairP n M) : 1/2 * avgR (fun c => bestSlot (realV V c) j (swapP c p).2) ≤
      avgR (fun c => avgR (raw V ρ j c (swapP c p))) := by
    have hv (i a) : ItemValid .indivisible (slots V p j i a) :=
      ⟨deltaNN (h i a) _, by simp [slots, Regime.dom]⟩
    have u := halfReal hv ρ
    rw [← ereindex (coinArray n) (fun σ => itemOpt .indivisible (gogReal (slots V p j) σ)),
      ← ereindex (coinArray n) (fun σ => avgR (fun ω => val7 (slots V p j) ρ (ω, σ)))] at u
    unfold val7 at u
    simp_rw [fun c => (slotEq V j c p).1, fun c => (slotEq V j c p).2] at u
    exact u
  have u := emono point
  rw [← emul, ex, ex (fun p c => avgR (raw V ρ j c (swapP c p)))] at u
  have e1 (c : Coin n) := ereindex (swapP (M := M) c) (fun p => bestSlot (realV V c) j p.2)
  have e2 (c : Coin n) := ereindex (swapP (M := M) c) (fun p => avgR (raw V ρ j c p))
  simp_rw [e1,e2] at u
  exact u

private lemma bestAll {n M : ℕ} (hm : 1 ≤ M) {r : Fin n → Scalar} (hr : ∀ i, ScalarValid (r i)) :
    (1-Real.exp (-1)) * scalarGridOpt M r ≤
      ∑ j : Fin M, avgR (fun p : PairP n M => bestSlot r j p.2) := by
  let A := Finset.univ.filter (fun k : Fin n → Fin (M+1) => ∑ i, (k i).val ≤ M)
  let f := fun k : Fin n → Fin (M+1) => ∑ i, r i ((k i).val / (M:ℝ))
  have hn : A.Nonempty := ⟨fun _ => 0, by simp [A]⟩
  obtain ⟨k, hk, h⟩ := Finset.exists_max_image A f hn
  have he : scalarGridOpt M r = f k := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨k, (Finset.mem_filter.mp hk).2, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  rw [he]
  have b (j : Fin M) : (1-Real.exp (-1)) * ((M:ℝ)⁻¹ * f k) ≤
      avgR (fun p : PairP n M => bestSlot r j p.2) := by
    rw [ep]
    simp only [ec]
    exact slotLower hm hr j k (Finset.mem_filter.mp hk).2
  refine le_trans ?_ (Finset.sum_le_sum (fun j _ => b j))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  field_simp

private lemma avgWelfare {n M : ℕ} {V : Fin n → Fin 2 → Scalar} (h : ∀ i t, ScalarValid (V i t))
    (ρ : Perm n) :
    (∑ j : Fin M, avgR (fun c => avgR (fun p => avgR (raw V ρ j c p)))) ≤
      avgR (fun w : ScalarSeed n M => avgR (welfare V ρ w)) := by
  let E := Equiv.prodAssoc (Picks n M) (Picks n M) (Rvec n M)
  rw [← ereindex E (fun w => avgR (welfare V ρ w)), ep]
  have h1 := emono (fun p : PairP n M => emono (fun ω : Rvec n M =>
    emono (fun c => pointBound h ρ p ω c)))
  refine le_trans (le_of_eq ?_) h1
  simp_rw [es]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ex]
  congr 1
  funext p
  rw [ex (fun ω : Rvec n M => fun c => raw V ρ j c p (ω j))]
  congr 1
  funext c
  exact (eproject j (raw V ρ j c p)).symm

private lemma ratioPositive : 0 < concaveRatio := by
  unfold concaveRatio
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (by norm_num)

private lemma mainBound {n M : ℕ} (hm : 1 ≤ M) {V : Fin n → Fin 2 → Scalar}
    (h : ∀ i t, ScalarValid (V i t)) (ρ : Perm n) :
    concaveRatio * (M:ℝ)/(M+n) * avgR (fun c => scalarOpt (realV V c)) ≤
      avgR (fun w : ScalarSeed n M => avgR (welfare V ρ w)) := by
  have e (c : Coin n) : concaveRatio * (M:ℝ)/(M+n) * scalarOpt (realV V c) ≤
      1/2 * (∑ j : Fin M, avgR (fun p : PairP n M => bestSlot (realV V c) j p.2)) := by
    have hr := fun i => (good h c i).2
    have g := (gridTheorem _ hr).1 M hm
    have r := bestAll hm hr
    unfold concaveRatio
    calc
      _ = 1/2 * ((1-Real.exp (-1)) * ((M:ℝ)/(M+n) * scalarOpt (realV V c))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left g (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)))).trans r) (by norm_num)
  rw [emul]
  refine (emono e).trans (le_trans ?_ (avgWelfare h ρ))
  rw [← emul, es, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => perSlot h ρ j

private lemma finiteBound {n M : ℕ} (hm : 1 ≤ M) {V : Fin n → Fin 2 → Scalar}
    (h : ∀ i t, ScalarValid (V i t)) (ρ : Perm n) :
    ENNReal.ofReal (concaveRatio * (M:ℝ)/(M+n)) * scalarOptExp V ≤ scalarExp (alg9 n M) V ρ := by
  have hr (c i) := (good h c i).2
  have hn (c : Coin n) : 0 ≤ scalarOpt (realV V c) := by
    apply le_csSup
    · refine ⟨∑ i, realV V c i 1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.sum_le_sum fun i _ => (hr c i).2.2.1 (hx.1 i)
        (Set.right_mem_Icc.mpr zero_le_one) (hx.1 i).2
    · exact ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩, by simp [fun i => (hr c i).1]⟩
  have hw (w : ScalarSeed n M) (c) : 0 ≤ welfare V ρ w c := by
    have hv := valid9 (n := n) hm w (smp V c) (realV V c) ρ (fun i => (good h c i).1) (hr c)
    exact Finset.sum_nonneg fun i _ => (hr c i).2.1 _ (hv.1 i)
  have e (w : ScalarSeed n M) := ofAvg _ (hw w)
  have hp (w : ScalarSeed n M) : 0 ≤ avgR (welfare V ρ w) := by
    simpa [ec] using emono (f := fun _ => 0) (hw w)
  have b := ENNReal.ofReal_le_ofReal (mainBound hm h ρ)
  have hpos := ratioPositive
  rw [ENNReal.ofReal_mul (by positivity), ofAvg _ hn, ofAvg _ hp] at b
  simp_rw [e] at b
  change _ ≤ pexp (RandomSource.ofPMF (PMF.uniformOfFintype (ScalarSeed n M)))
    (fun w => avg (fun c => ENNReal.ofReal (welfare V ρ w c)))
  rw [uniformAvg]
  exact b

theorem solution :
    (∀ n M : ℕ, 1 ≤ M → (alg9 n M).Valid ∧
      ∀ (V : Fin n → Fin 2 → Scalar), (∀ i t, ScalarValid (V i t)) →
        ∀ ρ : Equiv.Perm (Fin n),
        ENNReal.ofReal (concaveRatio * (M:ℝ)/(M+n)) * scalarOptExp V ≤
          scalarExp (alg9 n M) V ρ) ∧
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ M : ℕ, M₀ ≤ M → ∀ V : Fin n → Fin 2 → Scalar,
        (∀ i t, ScalarValid (V i t)) → ∀ ρ : Equiv.Perm (Fin n),
        ENNReal.ofReal (concaveRatio - ε) * scalarOptExp V ≤
          scalarExp (alg9 n M) V ρ := by
  refine ⟨fun n M hm => ⟨valid9 hm, fun V hV ρ => finiteBound hm hV ρ⟩, ?_⟩
  intro n ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((concaveRatio * n) / ε)
  refine ⟨K+1, by omega, ?_⟩
  intro M hM V hv ρ
  apply le_trans _ (finiteBound (by omega : 1 ≤ M) hv ρ)
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < M := by omega
  rw [le_div_iff₀ (by positivity : (0:ℝ) < M + n)]
  have hl : (K:ℝ) ≤ M := by exact_mod_cast (show K ≤ M by omega)
  have q := (div_lt_iff₀ hε).mp hK
  nlinarith [mul_le_mul_of_nonneg_right hl hε.le, mul_nonneg hε.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
