-- Prove2me | solution 1 for AIWorkflow.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:57:37.661405+00:00
-- url     : https://prove2.me/submissions/64fcb3fd-5c2f-42cc-a11a-53ca7b9faee3

import Mathlib
import Definitions.hex_9f.hex_bf.Def_AIWorkflow_fragmentationIndex

open AIWorkflow

open Finset
open scoped Classical

variable {m : ℕ}

private noncomputable def runs (f : Fin m → Bool) :=
  (univ : Finset (Fin m)).powerset.filter (IsMaximalSuccessInterval f)

private def joined (f : Fin m → Bool) (i j : Fin m) :=
  ∀ k, (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i) → f k = false

private noncomputable def block (f : Fin m → Bool) (i : Fin m) :=
  univ.filter (joined f i)

private theorem in_block {f : Fin m → Bool} {i j : Fin m} : j ∈ block f i ↔ joined f i j := by
  simp [block]

private theorem block_mem {f : Fin m → Bool} {i : Fin m} (hi : f i = false) :
    block f i ∈ runs f := by
  simp only [runs, mem_filter, mem_powerset, subset_univ, true_and]
  refine ⟨⟨i, in_block.mpr (fun k hk => by rwa [show k = i by omega])⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hc hab hbc
    apply in_block.mpr
    intro k hk
    by_cases h : (i ≤ k ∧ k ≤ a) ∨ (a ≤ k ∧ k ≤ i)
    · exact in_block.mp ha k h
    · exact in_block.mp hc k (by omega)
  · intro j hj
    exact in_block.mp hj j (by omega)
  · intro j hj k hk
    by_cases e : f k = true
    · exact Or.inr e
    left
    apply in_block.mpr
    intro l hl
    by_cases h : l = k
    · subst l; simpa using e
    exact in_block.mp hj l (by omega)
  · intro j hj k hk
    by_cases e : f k = true
    · exact Or.inr e
    left
    apply in_block.mpr
    intro l hl
    by_cases h : l = k
    · subst l; simpa using e
    exact in_block.mp hj l (by omega)

private theorem weight_nn (W : Workflow m) (f : Fin m → Bool) : 0 ≤ failurePatternWeight W f := by
  apply prod_nonneg
  intro i _
  split
  · exact sub_nonneg.mpr (W.success_le_one i)
  · exact (W.success_pos i).le

private theorem all_success (W : Workflow m) (s : Finset (Fin m)) :
    (∑ f : Fin m → Bool, if ∀ i ∈ s, f i = false then failurePatternWeight W f else 0) =
      ∏ i ∈ s, W.success i := by
  let g := fun (i : Fin m) (b : Bool) =>
    if i ∈ s ∧ b = true then (0 : ℝ) else if b then 1 - W.success i else W.success i
  calc
    _ = ∑ f : Fin m → Bool, ∏ i, g i (f i) := by
      apply sum_congr rfl
      intro f _
      split
      next h =>
        apply prod_congr rfl
        intro i _
        simp only [g, if_neg (show ¬ (i ∈ s ∧ f i = true) by
          rintro ⟨hi,hf⟩; simp [h i hi] at hf)]
      next h =>
        push Not at h
        obtain ⟨i, hi, hf⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [g, hi, hf])).symm
    _ = ∏ i, ∑ b : Bool, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, if i ∈ s then W.success i else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [g, h]
    _ = _ := by rw [← prod_filter]; simp

private theorem total_weight (W : Workflow m) :
    (∑ f, failurePatternWeight W f) = 1 := by simpa using all_success W ∅

private inductive Plan (W : Workflow m) : ℕ → ℝ → Prop where
  | done : Plan W m 0
  | cons (t : Task m) {c : ℝ} (p : Plan W (t.finish.val + 1) c) :
      Plan W t.start.val (taskTime W t + c)

private theorem plan_list {W : Workflow m} {k : ℕ} {c : ℝ} (p : Plan W k c) :
    (k = m ∧ c = 0) ∨ ∃ t : Task m, ∃ rest, t.start.val = k ∧ ConsecutiveTasks (t :: rest) ∧
      (t :: rest).getLast?.map Task.finish = some W.last ∧ shortRunCost W (t :: rest) = c := by
  induction p with
  | done => exact .inl ⟨rfl,rfl⟩
  | cons t _ ih =>
    right
    rcases ih with ⟨h,hc⟩ | ⟨u,rest,hu,hc,hl,he⟩
    · have ht : t.finish = W.last := Fin.ext (by simp [Workflow.last]; omega)
      exact ⟨t,[],rfl,.single t, by simp [ht], by simp [shortRunCost,hc]⟩
    · exact ⟨t,u :: rest,rfl,.cons t u rest hu.symm hc, by simpa using hl,
        by rw [← he]; simp [shortRunCost]⟩

private theorem time_nn (W : Workflow m) (t : Task m) : 0 ≤ taskTime W t := by
  unfold taskTime
  split
  · exact div_nonneg (W.verifyTime_pos _).le (prod_nonneg fun i _ => (W.success_pos i).le)
  · exact W.manualTime_nonneg _

private theorem plan_nn {W : Workflow m} {k : ℕ} {c : ℝ} (p : Plan W k c) : 0 ≤ c := by
  induction p with
  | done => exact le_rfl
  | cons t _ ih => exact add_nonneg (time_nn W t) ih

private theorem plan_ne (W : Workflow m) {k : ℕ} (hk : k ≤ m) : {c | Plan W k c}.Nonempty := by
  rcases hk.eq_or_lt with h|h
  · subst k; exact ⟨0,.done⟩
  let t : Task m := ⟨⟨k,h⟩, W.last, by simp [Workflow.last, Fin.le_def]; omega, true, by simp⟩
  have e : t.finish.val + 1 = m := by simp [t, Workflow.last]; omega
  exact ⟨_, .cons t (c := 0) (by rw [e]; exact .done)⟩

private noncomputable def price (W : Workflow m) (k : ℕ) := sInf {c | Plan W k c}

private theorem price_le {W : Workflow m} {k : ℕ} {c : ℝ} (p : Plan W k c) : price W k ≤ c :=
  csInf_le ⟨0, fun _ h => plan_nn h⟩ p

private theorem drop_one (W : Workflow m) (i : Fin m) : price W (i.val + 1) ≤ price W i.val := by
  apply le_csInf (plan_ne W i.isLt.le)
  intro c hc
  change Plan W i.val c at hc
  generalize he : i.val = k at hc
  cases hc with
  | done => omega
  | cons t tail =>
    rcases t.start_le_finish.eq_or_lt with h|h
    · rw [h]
      exact (price_le tail).trans (le_add_of_nonneg_left (time_nn W t))
    let j : Fin m := ⟨t.start.val + 1, by omega⟩
    have hj : j ≤ t.finish := Nat.succ_le_of_lt h
    let u : Task m := ⟨j, t.finish, hj, true, by simp⟩
    have ha : t.ai = true := by
      cases ht : t.ai
      · exact False.elim (h.ne (t.manual_singleton ht))
      · rfl
    have cmp : chainSuccess W t ≤ chainSuccess W u := by
      apply prod_le_prod_of_subset_of_le_one _ (fun i _ => (W.success_pos i).le)
        (fun i _ _ => W.success_le_one i)
      intro x hx
      obtain ⟨a,b⟩ := mem_Icc.mp hx
      exact mem_Icc.mpr ⟨le_trans (show t.start ≤ j from Nat.le_succ _) a, b⟩
    have ct : taskTime W u ≤ taskTime W t := by
      rw [taskTime, taskTime, if_pos ha, if_pos (show u.ai = true by rfl)]
      exact div_le_div_of_nonneg_left (W.verifyTime_pos _).le (prod_pos fun i _ => W.success_pos i) cmp
    exact (price_le (Plan.cons u tail)).trans (add_le_add ct le_rfl)

private noncomputable def coin (W : Workflow m) (i : Fin m) := price W i.val - price W (i.val + 1)

private theorem coins (W : Workflow m) (i j : Fin m) (h : i ≤ j) :
    (∑ k ∈ Icc i j, coin W k) = price W i.val - price W (j.val + 1) := by
  have e := Finset.sum_Icc_sub (show i.val ≤ j.val from h) (price W)
  rw [← Fin.map_valEmbedding_Icc i j, sum_map] at e
  simpa [coin, ← sum_neg_distrib] using congrArg Neg.neg e

private theorem coin_nn (W : Workflow m) (i : Fin m) : 0 ≤ coin W i := sub_nonneg.mpr (drop_one W i)

private theorem affordable (W : Workflow m) (t : Task m) :
    (∑ i ∈ Icc t.start t.finish, coin W i) ≤ taskTime W t := by
  rw [coins W _ _ t.start_le_finish, sub_le_comm]
  apply le_csInf (plan_ne W t.finish.isLt)
  intro c hc
  exact sub_le_iff_le_add'.mpr (price_le (Plan.cons t hc))

private theorem coin_ai (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    (i j : Fin m) (h : i ≤ j) :
    (∑ k ∈ Icc i j, coin W k) ≤ 1 / (∏ k ∈ Icc i j, W.success k) := by
  simpa [taskTime, chainSuccess, hnorm] using affordable W ⟨i,j,h,true,by simp⟩

private theorem coin_manual (W : Workflow m) (i : Fin m) : coin W i ≤ W.manualTime i := by
  simpa [taskTime] using affordable W ⟨i,i,le_rfl,false,fun _ => rfl⟩

private theorem covers (W : Workflow m) {OPT : ℝ} (h : IsShortRunMinimum W OPT) :
    OPT ≤ ∑ i, coin W i := by
  have hm := W.nonempty
  have eq : Icc W.first W.last = univ := by
    ext i
    simp [Workflow.first, Workflow.last, Fin.le_def]
    <;> omega
  rw [← eq, coins W _ _ (by simp [Workflow.first, Fin.le_def])]
  have hl : W.last.val + 1 = m := by simp [Workflow.last]; omega
  rw [hl]
  have hz : price W m ≤ 0 := price_le .done
  suffices OPT ≤ price W W.first.val by linarith
  apply le_csInf (plan_ne W W.first.isLt.le)
  intro c hc
  rcases plan_list hc with ⟨e,_⟩|⟨t,rest,ht,hc,he,hcost⟩
  · simp [Workflow.first] at e; omega
  rw [← hcost]
  exact h.2 _ ⟨hc, by simp [Fin.ext ht], he⟩

private def reject (W : Workflow m) (f : Fin m → Bool) (i : Fin m) :=
  ∃ j ≤ i, (∏ k ∈ Icc j i, W.success k) < 1/2 ∧ ∀ k ∈ Icc j i, f k = false

private noncomputable def paid (W : Workflow m) (f : Fin m → Bool) (i : Fin m) : ℝ :=
  if reject W f i then 0 else coin W i

private theorem paid_bounds (W : Workflow m) (f : Fin m → Bool) (i : Fin m) :
    0 ≤ paid W f i ∧ paid W f i ≤ coin W i := by
  unfold paid
  split <;> simp [coin_nn]

private theorem rejected_mass (W : Workflow m) (i : Fin m) :
    (∑ f, if reject W f i then failurePatternWeight W f else 0) ≤ 1 / 2 := by
  let s := univ.filter fun j => j ≤ i ∧ (∏ k ∈ Icc j i, W.success k) < 1 / 2
  by_cases h : s.Nonempty
  · let j := s.max' h
    obtain ⟨hj,hp⟩ := (mem_filter.mp (s.max'_mem h)).2
    refine le_trans ?_ hp.le
    rw [← all_success]
    apply sum_le_sum
    intro f _
    split
    next e =>
      obtain ⟨a,ha,hq,ok⟩ := e
      have haj : a ≤ j := le_max' _ _ (mem_filter.mpr ⟨mem_univ a, ha,hq⟩)
      exact le_of_eq (if_pos (show ∀ k ∈ Icc j i, f k = false from fun k hk =>
        ok k (mem_Icc.mpr ⟨haj.trans (mem_Icc.mp hk).1,(mem_Icc.mp hk).2⟩))).symm
    next => split <;> simp [weight_nn]
  · have none (f) : ¬ reject W f i := by
      rintro ⟨j,hj,hp,_⟩
      exact h ⟨j,mem_filter.mpr ⟨mem_univ j,hj,hp⟩⟩
    simp [none]

private theorem avg_paid (W : Workflow m) (i : Fin m) :
    coin W i / 2 ≤ ∑ f, failurePatternWeight W f * paid W f i := by
  calc
    _ ≤ ((∑ f, failurePatternWeight W f) -
        ∑ f, if reject W f i then failurePatternWeight W f else 0) * coin W i := by
      rw [total_weight]
      nlinarith [coin_nn W i, mul_le_mul_of_nonneg_right (rejected_mass W i) (coin_nn W i)]
    _ = _ := by
      rw [← sum_sub_distrib, sum_mul]
      apply sum_congr rfl
      intro f _
      by_cases h : reject W f i <;> simp [paid,h]

private theorem paid_block (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    (f : Fin m → Bool) (C : Finset (Fin m)) (hc : C ∈ runs f) :
    (∑ i ∈ C, paid W f i) ≤ 2 * min 1 (∑ i ∈ C, W.manualTime i) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · let s := C.filter fun i => ¬ reject W f i
    have eq : (∑ i ∈ C, paid W f i) = ∑ i ∈ s, coin W i := by
      unfold s
      rw [sum_filter]
      simp [paid]
    rw [eq, mul_one]
    obtain e|h := s.eq_empty_or_nonempty
    · simp [e]
    let i := s.min' h
    let j := s.max' h
    have ij : i ≤ j := min'_le _ _ (max'_mem _ h)
    have sub : s ⊆ Icc i j := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => coin_nn W k)).trans
      ((coin_ai W hnorm i j ij).trans ?_)
    have hp : (1:ℝ)/2 ≤ ∏ k ∈ Icc i j, W.success k := by
      by_contra! hn
      obtain ⟨hj, ok⟩ := mem_filter.mp (max'_mem _ h)
      apply ok
      refine ⟨i, ij, hn, ?_⟩
      intro k hk
      have hC := (mem_filter.mp hc).2
      exact hC.2.2.1 k (hC.2.1 i k j (mem_filter.mp (min'_mem _ h)).1 hj
        (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
    rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    linarith [(paid_bounds W f i).2, coin_manual W i, W.manualTime_nonneg i]

private theorem realized_lower (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    (f : Fin m → Bool) : (∑ i, paid W f i) ≤ 2 * realizedFragmentation W f := by
  change _ ≤ 2 * ((∑ i, if f i then min (W.manualTime i) (1 / W.success i) else 0) +
    ∑ C ∈ runs f, min 1 (∑ i ∈ C, W.manualTime i))
  rw [mul_add, mul_sum, mul_sum]
  have h : (∑ C ∈ runs f, ∑ i, if i ∈ C then paid W f i else 0) ≤
      ∑ C ∈ runs f, 2 * min 1 (∑ i ∈ C, W.manualTime i) := by
    apply sum_le_sum
    intro C hc
    rw [← sum_filter]
    simpa using paid_block W hnorm f C hc
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [sum_comm (s := runs f), ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have nn (C : Finset (Fin m)) (_ : C ∈ runs f) : (0:ℝ) ≤ if i ∈ C then paid W f i else 0 := by
    split <;> simp [(paid_bounds W f i).1]
  cases e : f i with
  | true =>
    rw [if_pos rfl]
    have hi : coin W i ≤ 1 / W.success i := by simpa using coin_ai W hnorm i i le_rfl
    have hi' := le_min (coin_manual W i) hi
    linarith [(paid_bounds W f i).2, coin_nn W i, sum_nonneg nn]
  | false =>
    have hi : i ∈ block f i := in_block.mpr (fun k hk => by rwa [show k = i by omega])
    simpa [hi] using single_le_sum nn (block_mem e)

private theorem lower (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    {OPT : ℝ} (hOPT : IsShortRunMinimum W OPT) :
    (1 / 4 : ℝ) * OPT ≤ fragmentationIndex W ∧ (1 / 8 : ℝ) * OPT ≤ fragmentationIndex W := by
  have h := sum_le_sum (s := univ) (fun i _ => avg_paid W i)
  rw [← sum_div, sum_comm] at h
  have h' : (∑ i, coin W i) / 2 ≤ 2 * fragmentationIndex W := by
    apply h.trans
    unfold fragmentationIndex
    rw [mul_sum]
    apply sum_le_sum
    intro f _
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (realized_lower W hnorm f) (weight_nn W f)
  have hn := sum_nonneg (s := univ) (fun i _ => coin_nn W i)
  constructor <;> linarith [covers W hOPT]

private theorem mem_of_join {f : Fin m → Bool} {C : Finset (Fin m)}
    (hC : IsMaximalSuccessInterval f C) {i j : Fin m} (hi : i ∈ C) (h : joined f i j) : j ∈ C := by
  rcases lt_trichotomy i j with l | e | r
  · let k : Fin m := ⟨j.val - 1, by omega⟩
    have hk : k.val + 1 = j.val := by unfold k; simp; omega
    have hj : joined f i k := fun x hx => h x (by omega)
    exact (hC.2.2.2.2 k (mem_of_join hC hi hj) j hk).resolve_right (by simp [h j (by omega)])
  · exact e ▸ hi
  · let k : Fin m := ⟨j.val + 1, by omega⟩
    have hk : j.val + 1 = k.val := rfl
    have hj : joined f i k := fun x hx => h x (by omega)
    exact (hC.2.2.2.1 k (mem_of_join hC hi hj) j hk).resolve_right (by simp [h j (by omega)])
termination_by (i.val - j.val) + (j.val - i.val)
decreasing_by all_goals omega

private theorem run_eq {f : Fin m → Bool} {C : Finset (Fin m)} (hc : C ∈ runs f)
    {i : Fin m} (hi : i ∈ C) : block f i = C := by
  have h := (mem_filter.mp hc).2
  ext j
  rw [in_block]
  refine ⟨mem_of_join h hi, ?_⟩
  intro hj k hk
  apply h.2.2.1
  rcases hk with hk|hk
  · exact h.2.1 _ _ _ hi hj hk.1 hk.2
  · exact h.2.1 _ _ _ hj hi hk.1 hk.2

private noncomputable def bill (W : Workflow m) (f : Fin m → Bool) (i : Fin m) :=
  if f i then min (W.manualTime i) (1 / W.success i) else
    W.manualTime i * (min 1 (∑ j ∈ block f i, W.manualTime j) / (∑ j ∈ block f i, W.manualTime j))

private theorem bill_bounds (W : Workflow m) (f : Fin m → Bool) (i : Fin m) :
    0 ≤ bill W f i ∧ bill W f i ≤ W.manualTime i := by
  unfold bill
  have hi := W.manualTime_nonneg i
  split
  · exact ⟨le_min hi (one_div_pos.mpr (W.success_pos i)).le, min_le_left _ _⟩
  have hs := sum_nonneg (s := block f i) (fun j _ => W.manualTime_nonneg j)
  refine ⟨mul_nonneg hi (div_nonneg (le_min zero_le_one hs) hs), mul_le_of_le_one_right hi ?_⟩
  rcases hs.eq_or_lt with h|h
  · simp [← h]
  exact (div_le_iff₀ h).mpr (by simpa using min_le_right (1:ℝ) (∑ j ∈ block f i, W.manualTime j))

private theorem run_bill (W : Workflow m) {f : Fin m → Bool} {C : Finset (Fin m)}
    (hc : C ∈ runs f) : (∑ i ∈ C, bill W f i) = min 1 (∑ i ∈ C, W.manualTime i) := by
  have hs := sum_nonneg (s := C) (fun j _ => W.manualTime_nonneg j)
  calc
    _ = ∑ i ∈ C, W.manualTime i * (min 1 (∑ j ∈ C, W.manualTime j) /
        (∑ j ∈ C, W.manualTime j)) := by
      apply sum_congr rfl
      intro i hi
      simp [bill, (mem_filter.mp hc).2.2.2.1 i hi, run_eq hc hi]
    _ = _ := by
      rw [← sum_mul]
      rcases hs.eq_or_lt with h|h
      · simp [← h]
      exact mul_div_cancel₀ _ h.ne'

private theorem realized_eq (W : Workflow m) (f : Fin m → Bool) :
    realizedFragmentation W f = ∑ i, bill W f i := by
  change (∑ i, if f i then min (W.manualTime i) (1 / W.success i) else 0) +
    (∑ C ∈ runs f, min 1 (∑ i ∈ C, W.manualTime i)) = _
  have eq : (∑ C ∈ runs f, min 1 (∑ i ∈ C, W.manualTime i)) =
      ∑ C ∈ runs f, ∑ i, if i ∈ C then bill W f i else 0 := by
    apply sum_congr rfl
    intro C hc
    rw [← run_bill W hc, ← sum_filter]
    simp
  rw [eq, sum_comm (s := runs f), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases e : f i with
  | true =>
    have he (C) (hc : C ∈ runs f) : i ∉ C := fun hi => by
      have := (mem_filter.mp hc).2.2.2.1 i hi
      simp [e] at this
    rw [sum_eq_zero (fun C hc => if_neg (he C hc))]
    simp [bill, e]
  | false =>
    rw [sum_eq_single_of_mem (block f i) (block_mem e)]
    · have hi : i ∈ block f i := in_block.mpr (fun k hk => by rwa [show k = i by omega])
      simp [e, hi]
    · exact fun C hc h => if_neg (fun hi => h (run_eq hc hi).symm)

private noncomputable def extra (W : Workflow m) (f : Fin m → Bool) (i : Fin m) : ℝ :=
  if f i then 1 + 1 / W.success i else 0

private theorem ai_bill (W : Workflow m) (f : Fin m → Bool) (s : Finset (Fin m))
    (hs : ∀ i ∈ s, ∀ j ∈ s, ∀ k, i ≤ k → k ≤ j → k ∈ s) :
    (∑ i ∈ s, bill W f i) ≤ 1 + ∑ i ∈ s, extra W f i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, f i = true
    · obtain ⟨i, hi, hf⟩ := h
      let l := s.filter (· < i)
      let r := s.filter (i < ·)
      have hl : l ⊂ s := ⟨filter_subset _ _, fun hh => lt_irrefl i (mem_filter.mp (hh hi)).2⟩
      have hr : r ⊂ s := ⟨filter_subset _ _, fun hh => lt_irrefl i (mem_filter.mp (hh hi)).2⟩
      have ll := ih l hl (fun a ha b hb k ak kb => mem_filter.mpr
        ⟨hs a (hl.1 ha) b (hl.1 hb) k ak kb, lt_of_le_of_lt kb (mem_filter.mp hb).2⟩)
      have rr := ih r hr (fun a ha b hb k ak kb => mem_filter.mpr
        ⟨hs a (hr.1 ha) b (hr.1 hb) k ak kb, lt_of_lt_of_le (mem_filter.mp ha).2 ak⟩)
      have splitSum (g : Fin m → ℝ) : (∑ j ∈ s, g j) = g i + ((∑ j ∈ l, g j) + ∑ j ∈ r, g j) := by
        have hdisj : Disjoint l r := disjoint_left.mpr fun j hj hk =>
          lt_asymm (mem_filter.mp hj).2 (mem_filter.mp hk).2
        have hset : l ∪ r = s.erase i := by
          ext j
          simp only [l, r, mem_union, mem_filter, mem_erase]
          grind
        rw [← sum_union hdisj, hset, add_sum_erase _ _ hi]
      rw [splitSum, splitSum (extra W f)]
      have b : bill W f i ≤ 1 / W.success i := by simp [bill, hf]
      have e : extra W f i = 1 + 1 / W.success i := if_pos hf
      linarith
    · push Not at h
      have hf (i) (hi : i ∈ s) : f i = false := by simpa using h i hi
      rw [sum_eq_zero (f := extra W f) (fun i hi => by simp [extra, hf i hi]), add_zero]
      obtain he|⟨i,hi⟩ := s.eq_empty_or_nonempty
      · simp [he]
      have sub : s ⊆ block f i := by
        intro j hj
        apply in_block.mpr
        intro k hk
        exact hf k (hk.elim (fun h => hs i hi j hj k h.1 h.2) (fun h => hs j hj i hi k h.1 h.2))
      exact (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (bill_bounds W f j).1)).trans
        ((run_bill W (block_mem (hf i hi))).le.trans (min_le_left _ _))

private noncomputable def meanBill (W : Workflow m) (i : Fin m) :=
  ∑ f, failurePatternWeight W f * bill W f i

private theorem mean_extra (W : Workflow m) (i : Fin m) :
    (∑ f, failurePatternWeight W f * extra W f i) = 1 / W.success i - W.success i := by
  have hs : (∑ f : Fin m → Bool, if f i = false then failurePatternWeight W f else 0) =
      W.success i := by simpa using all_success W {i}
  calc
    _ = ((∑ f, failurePatternWeight W f) -
        ∑ f : Fin m → Bool, if f i = false then failurePatternWeight W f else 0) *
        (1 + 1 / W.success i) := by
      rw [← sum_sub_distrib, sum_mul]
      apply sum_congr rfl
      intro f _
      cases h : f i <;> simp [extra,h]
    _ = _ := by rw [hs, total_weight]; field_simp [(W.success_pos i).ne']; ring

private theorem odds_bound (W : Workflow m) (s : Finset (Fin m)) :
    (∑ i ∈ s, (1 / W.success i - W.success i)) ≤
      1 / (∏ i ∈ s, W.success i) - ∏ i ∈ s, W.success i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine (add_le_add le_rfl ih).trans ?_
    have hp := W.success_pos i
    have hq : 0 < ∏ i ∈ s, W.success i := prod_pos (fun i _ => W.success_pos i)
    have p := W.success_le_one i
    have q : (∏ i ∈ s, W.success i) ≤ 1 :=
      prod_le_one (fun i _ => (W.success_pos i).le) (fun i _ => W.success_le_one i)
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q))
      (sub_nonneg.mpr (mul_le_one₀ p hq.le q))
    field_simp
    linarith

private theorem task_bound (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1) (t : Task m) :
    (∑ i ∈ Icc t.start t.finish, meanBill W i) ≤ (5 / 4 : ℝ) * taskTime W t := by
  unfold meanBill
  rw [sum_comm]
  simp only [← mul_sum]
  cases e : t.ai with
  | false =>
    simp only [taskTime, e, Bool.false_eq_true, ↓reduceIte, t.manual_singleton e, Icc_self, sum_singleton]
    calc
      _ ≤ ∑ f, failurePatternWeight W f * W.manualTime t.finish :=
        sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (bill_bounds W f _).2 (weight_nn W f)
      _ ≤ _ := by rw [← sum_mul, total_weight]; linarith [W.manualTime_nonneg t.finish]
  | true =>
    let s := Icc t.start t.finish
    have interval : ∀ i ∈ s, ∀ j ∈ s, ∀ k, i ≤ k → k ≤ j → k ∈ s :=
      fun i hi j hj k ik kj => mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans ik, kj.trans (mem_Icc.mp hj).2⟩
    simp only [taskTime, e, ↓reduceIte, hnorm, chainSuccess]
    calc
      _ ≤ ∑ f, failurePatternWeight W f * (1 + ∑ i ∈ s, extra W f i) :=
        sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (ai_bill W f s interval) (weight_nn W f)
      _ = 1 + ∑ i ∈ s, (1 / W.success i - W.success i) := by
        simp only [mul_add, mul_one, mul_sum, sum_add_distrib, total_weight]
        rw [sum_comm]
        simp only [mean_extra]
      _ ≤ 1 + (1 / (∏ i ∈ s, W.success i) - ∏ i ∈ s, W.success i) := add_le_add le_rfl (odds_bound W s)
      _ ≤ (5 / 4 : ℝ) * (1 / (∏ i ∈ s, W.success i)) := by
        have h : 0 < ∏ i ∈ s, W.success i := prod_pos (fun i _ => W.success_pos i)
        field_simp
        nlinarith [sq_nonneg ((∏ i ∈ s, W.success i) - 1/2)]

private theorem consecutive_bound (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    {tasks : List (Task m)} (h : ConsecutiveTasks tasks) (a b : Fin m)
    (ha : tasks.head?.map Task.start = some a) (hb : tasks.getLast?.map Task.finish = some b) :
    a ≤ b ∧ (∑ i ∈ Icc a b, meanBill W i) ≤ (5 / 4 : ℝ) * shortRunCost W tasks := by
  induction h generalizing a with
  | single t =>
    simp at ha hb
    subst a b
    exact ⟨t.start_le_finish, by simpa [shortRunCost] using task_bound W hnorm t⟩
  | cons t u rest adj _ ih =>
    simp at ha
    subst a
    have e : (u :: rest).getLast?.map Task.finish = some b := by simpa using hb
    obtain ⟨hu, hcost⟩ := ih u.start rfl e
    have ht := t.start_le_finish
    have eq : Icc t.start b = Icc t.start t.finish ∪ Icc u.start b := by
      ext i; simp only [mem_union, mem_Icc]; omega
    have hd : Disjoint (Icc t.start t.finish) (Icc u.start b) := by
      apply disjoint_left.mpr
      intro i hi hj
      simp only [mem_Icc] at hi hj
      omega
    refine ⟨by omega, ?_⟩
    rw [eq, sum_union hd]
    have cost : shortRunCost W (t :: u :: rest) = taskTime W t + shortRunCost W (u :: rest) := by
      simp [shortRunCost]
    rw [cost, mul_add]
    exact add_le_add (task_bound W hnorm t) hcost

private theorem upper (W : Workflow m) (hnorm : ∀ i, W.verifyTime i = 1)
    {OPT : ℝ} (hOPT : IsShortRunMinimum W OPT) : fragmentationIndex W ≤ (5 / 4 : ℝ) * OPT := by
  obtain ⟨tasks, ⟨h, ha, hb⟩, he⟩ := hOPT.1
  have hcost := (consecutive_bound W hnorm h W.first W.last ha hb).2
  have eq : Icc W.first W.last = univ := by
    ext i
    simp [Workflow.first, Workflow.last, Fin.le_def]
    <;> omega
  rw [eq, he] at hcost
  unfold meanBill at hcost
  rw [sum_comm] at hcost
  simp only [← mul_sum, ← realized_eq] at hcost
  exact hcost

theorem solution {m : ℕ} (W : Workflow m)
    (hnorm : ∀ i, W.verifyTime i = 1) (OPT : ℝ) (hOPT : IsShortRunMinimum W OPT) :
    ((1 / 8 : ℝ) * OPT ≤ fragmentationIndex W ∧
      fragmentationIndex W ≤ (5 / 4 : ℝ) * OPT) ∧
    ((∀ i, 1 ≤ W.manualTime i) →
      (1 / 4 : ℝ) * OPT ≤ fragmentationIndex W ∧
      fragmentationIndex W ≤ (5 / 4 : ℝ) * OPT) := by
  have l := lower W hnorm hOPT
  have u := upper W hnorm hOPT
  exact ⟨⟨l.2,u⟩, fun _ => ⟨l.1,u⟩⟩
