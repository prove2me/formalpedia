-- Prove2me | solution 1 for RoundRobinEq.CancelableEF1.closing_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:24:07.891489+00:00
-- url     : https://prove2.me/submissions/ece13357-a15a-4746-ae21-daf41b575596

import Mathlib
import Definitions.hex_a4.hex_30.Def_RoundRobinEq_CancelableEF1_Setting
import Definitions.hex_f2.hex_ce.Def_RoundRobinEq_CancelableEF1_DeviationOrders

import Theorems.hex_b8.hex_af.Thm_RoundRobinEq_CancelableEF1_set_domination
namespace RRCancelableEF1Infra

open RoundRobinEq.CancelableEF1
open RoundRobinEq.CancelableBluff (agentAt top IsRanking IsValuation IsCancelable marginal)

variable {M : Type*} [Fintype M] [DecidableEq M]

/-! ### One step of Round-Robin as a set operation (adapted from the accepted proof of
Lemma 4.6 in the sibling mission, submission 8275dda6-629e-4300-a59a-108dbebe3276). -/

def advance (l : List M) (A : Finset M) : Finset M :=
  match l.find? (fun x => decide (x ∉ A)) with
  | none => A
  | some x => insert x A

lemma subset_advance (l : List M) (A : Finset M) : A ⊆ advance l A := by
  unfold advance
  split <;> simp

lemma advance_cases (l : List M) (A : Finset M) :
    advance l A = A ∨ ∃ x, advance l A = insert x A := by
  unfold advance
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

lemma insert_exchange (A B : Finset M) (a b : M) (ha : a ∈ B \ A) :
    (insert b B \ insert a A).card ≤ (B \ A).card := by
  have hsub : insert b B \ insert a A ⊆ insert b ((B \ A).erase a) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hx ⊢
    aesop
  calc
    (insert b B \ insert a A).card ≤ (insert b ((B \ A).erase a)).card :=
      Finset.card_le_card hsub
    _ ≤ ((B \ A).erase a).card + 1 := Finset.card_insert_le _ _
    _ = (B \ A).card := Finset.card_erase_add_one ha

lemma same_ranking (l : List M) (A B : Finset M) :
    (advance l B \ advance l A).card ≤ (B \ A).card := by
  induction l with
  | nil => simp [advance]
  | cons x l ih =>
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · simpa [advance, List.find?_cons, hxA, hxB] using ih
    · have hA : advance (x :: l) A = advance l A := by
        simp [advance, List.find?_cons, hxA]
      have hB : advance (x :: l) B = insert x B := by
        simp [advance, List.find?_cons, hxB]
      rw [hA, hB]
      apply Finset.card_le_card
      intro y hy
      have hmono := subset_advance l A
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
      rcases hy.1 with rfl | hyB
      · exact False.elim (hy.2 (hmono hxA))
      · exact ⟨hyB, fun hyA => hy.2 (hmono hyA)⟩
    · have hA : advance (x :: l) A = insert x A := by
        simp [advance, List.find?_cons, hxA]
      have hB : advance (x :: l) B = advance l B := by
        simp [advance, List.find?_cons, hxB]
      rw [hA, hB]
      rcases advance_cases l B with h | ⟨b, h⟩
      · rw [h]
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
        aesop
      · rw [h]
        exact insert_exchange A B x b (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)
    · simp only [advance, List.find?_cons, hxA, hxB, not_false_eq_true,
        decide_true, Bool.true_eq, if_true]
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hy ⊢
      aesop

lemma arbitrary_rankings (l l' : List M) (A B : Finset M) :
    (advance l' B \ advance l A).card ≤ (B \ A).card + 1 := by
  have hmono := subset_advance l A
  rcases advance_cases l' B with h | ⟨b, h⟩
  · rw [h]
    apply (Finset.card_le_card (show B \ advance l A ⊆ B \ A by
      intro x hx
      obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxB, fun h => hxA (hmono h)⟩)).trans
    omega
  · rw [h]
    apply (Finset.card_le_card (show insert b B \ advance l A ⊆ insert b (B \ A) by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
      rcases hx.1 with rfl | hxB
      · exact Or.inl rfl
      · exact Or.inr ⟨hxB, fun hxA => hx.2 (hmono hxA)⟩)).trans
    exact Finset.card_insert_le _ _

variable {n : ℕ} [NeZero n]

lemma alloc_succ (σ : Fin n → List M) (t : ℕ) :
    allocBefore σ (t + 1) = advance (σ (agentAt n t)) (allocBefore σ t) := by
  simp only [allocBefore, top, advance, Finset.mem_sdiff, Finset.mem_univ, true_and]
  cases (σ (agentAt n t)).find? (fun x => decide (x ∉ allocBefore σ t)) <;> rfl

/-- Lemma 4.6 (counting form): the deviated run is ahead of the original run by at most the
number of steps of the deviating agent. -/
lemma discrepancy_count (σ : Fin n → List M)
    (i : Fin n) (τ : List M) (t : ℕ) :
    (allocBefore (Function.update σ i τ) t \ allocBefore σ t).card ≤
      Nat.count (fun s => agentAt n s = i) t := by
  induction t with
  | zero => simp [allocBefore]
  | succ t ih =>
    rw [alloc_succ, alloc_succ, Nat.count_succ]
    by_cases h : agentAt n t = i
    · simp only [h, Function.update_self, if_true]
      exact (arbitrary_rankings (σ i) τ (allocBefore σ t)
        (allocBefore (Function.update σ i τ) t)).trans (Nat.add_le_add_right ih 1)
    · simp only [Function.update_of_ne h, h, if_false, Nat.add_zero]
      exact (same_ranking (σ (agentAt n t)) (allocBefore σ t)
        (allocBefore (Function.update σ i τ) t)).trans ih

lemma count_before (i : Fin n) (r : ℕ) :
    Nat.count (fun s => agentAt n s = i) (r * n + i.val) ≤ r := by
  rw [Nat.count_eq_card_filter_range]
  have hmod (s : ℕ) (hs : agentAt n s = i) : s % n = i.val := by
    simpa [agentAt] using congrArg Fin.val hs
  have hdecomp (s : ℕ) (hs : agentAt n s = i) : s / n * n + i.val = s := by
    simpa [hmod s hs, Nat.mul_comm] using Nat.div_add_mod s n
  calc
    ((Finset.range (r * n + i.val)).filter (fun s => agentAt n s = i)).card ≤
        (Finset.range r).card := by
      apply Finset.card_le_card_of_injOn (fun s : ℕ => s / n)
      · intro s hs
        obtain ⟨hlt, hsi⟩ := Finset.mem_filter.mp hs
        have ht := Finset.mem_range.mp hlt
        have hd := hdecomp s hsi
        have hmul : s / n * n < r * n := by omega
        exact Finset.mem_range.mpr ((Nat.mul_lt_mul_right (NeZero.pos n)).mp hmul)
      · intro s hs t ht hst
        obtain ⟨_, hsi⟩ := Finset.mem_filter.mp hs
        obtain ⟨_, hti⟩ := Finset.mem_filter.mp ht
        have hs' := hdecomp s hsi
        have ht' := hdecomp t hti
        change s / n = t / n at hst
        rw [hst] at hs'
        omega
    _ = r := Finset.card_range r

lemma alloc_mono (σ : Fin n → List M) : Monotone (allocBefore σ) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [alloc_succ]
  exact subset_advance _ _

lemma pick_fresh (σ : Fin n → List M) (t : ℕ) (g : M)
    (h : pick σ t = some g) : g ∉ allocBefore σ t := by
  unfold pick top at h
  simpa using List.find?_some h

lemma pick_mem_next (σ : Fin n → List M) (t : ℕ) (g : M)
    (h : pick σ t = some g) : g ∈ allocBefore σ (t+1) := by
  change g ∈ (match pick σ t with
    | some x => insert x (allocBefore σ t)
    | none => allocBefore σ t)
  rw [h]
  simp

lemma mem_alloc_iff (σ : Fin n → List M) (g : M) (t : ℕ) :
    g ∈ allocBefore σ t ↔ ∃ s < t, pick σ s = some g := by
  constructor
  · intro hg
    induction t with
    | zero => simp [allocBefore] at hg
    | succ t ih =>
      change g ∈ (match pick σ t with
        | some a => insert a (allocBefore σ t)
        | none => allocBefore σ t) at hg
      cases hp : pick σ t with
      | none =>
        rw [hp] at hg
        obtain ⟨s,hs,hp⟩ := ih hg
        exact ⟨s,by omega,hp⟩
      | some a =>
        rw [hp] at hg
        rcases Finset.mem_insert.mp hg with he | hg
        · subst a; exact ⟨t,by omega,hp⟩
        · obtain ⟨s,hs,hp⟩ := ih hg
          exact ⟨s,by omega,hp⟩
  · rintro ⟨s,hs,hp⟩
    exact alloc_mono σ (by omega : s+1 ≤ t) (pick_mem_next σ s g hp)

lemma pick_time_unique (σ : Fin n → List M) (s t : ℕ) (g : M)
    (hs : pick σ s = some g) (ht : pick σ t = some g) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (pick_fresh σ t g ht ((mem_alloc_iff σ g t).mpr ⟨s,h,hs⟩))
  · exact h
  · exact False.elim (pick_fresh σ s g hs ((mem_alloc_iff σ g s).mpr ⟨t,h,ht⟩))

lemma alloc_card (σ : Fin n → List M) (t : ℕ) :
    (allocBefore σ t).card ≤ t := by
  induction t with
  | zero => simp [allocBefore]
  | succ t ih =>
    change (match pick σ t with
      | some g => insert g (allocBefore σ t)
      | none => allocBefore σ t).card ≤ t+1
    cases pick σ t with
    | none => exact ih.trans (by omega)
    | some g => exact (Finset.card_insert_le _ _).trans (by omega)

lemma pick_exists (σ : Fin n → List M)
    (hσ : ∀ i, IsRanking (σ i)) (t : ℕ) (ht : t < Fintype.card M) :
    ∃ g, pick σ t = some g := by
  cases hp : pick σ t with
  | some g => exact ⟨g,rfl⟩
  | none =>
    exfalso
    have he : allocBefore σ t = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro g
      unfold pick top at hp
      have hh := List.find?_eq_none.mp hp g ((hσ (agentAt n t)).2 g)
      simpa using hh
    have hc := alloc_card σ t
    rw [he,Finset.card_univ] at hc
    omega

lemma alloc_card_eq (σ : Fin n → List M) (hσ : ∀ i, IsRanking (σ i))
    (t : ℕ) (ht : t ≤ Fintype.card M) : (allocBefore σ t).card = t := by
  induction t with
  | zero => simp [allocBefore]
  | succ t ih =>
    have ht' : t < Fintype.card M := by omega
    obtain ⟨g,hg⟩ := pick_exists σ hσ t ht'
    change (match pick σ t with
      | some a => insert a (allocBefore σ t)
      | none => allocBefore σ t).card = t+1
    rw [hg,Finset.card_insert_of_notMem (pick_fresh σ t g hg),ih (by omega)]

lemma agentAt_round (i : Fin n) (r : ℕ) : agentAt n (r * n + i.val) = i := by
  apply Fin.ext
  simp [agentAt, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

lemma round_sequence [Nonempty M] (σ : Fin n → List M) (hσ : ∀ i, IsRanking (σ i)) (i : Fin n)
    (k : ℕ) (hm : Fintype.card M = k*n) :
    ∃ x : ℕ → M, ∀ r < k, pick σ (r*n+i.val) = some (x r) := by
  have he (r : ℕ) (hr : r < k) : ∃ g, pick σ (r*n+i.val) = some g := by
    apply pick_exists σ hσ
    rw [hm]
    have h := Nat.mul_le_mul_right n (show r+1 ≤ k by omega)
    nlinarith [i.isLt]
  classical
  refine ⟨fun r => if h : r < k then Classical.choose (he r h) else Classical.ofNonempty, ?_⟩
  intro r hr
  simpa only [dif_pos hr] using Classical.choose_spec (he r hr)

lemma final_bundle (σ : Fin n → List M) (i : Fin n)
    (x : ℕ → M) (k : ℕ) (hm : Fintype.card M = k*n)
    (hx : ∀ a < k, pick σ (a*n+i.val) = some (x a)) :
    roundRobin σ i = (Finset.range k).image x := by
  ext g
  constructor
  · intro hg
    obtain ⟨t,ht,hg⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨htm,hti⟩ := Finset.mem_filter.mp ht
    have htm' := Finset.mem_range.mp htm
    rw [hm] at htm'
    have hmod : t % n = i.val := by simpa [agentAt] using congrArg Fin.val hti
    have hd : t / n * n + i.val = t := by
      simpa [hmod, Nat.mul_comm] using Nat.div_add_mod t n
    have hq : t/n < k := by
      apply (Nat.mul_lt_mul_right (NeZero.pos n)).mp
      omega
    have hp := hx (t/n) hq
    rw [hd] at hp
    exact Finset.mem_image.mpr ⟨t/n,Finset.mem_range.mpr hq,by simpa [hp,eq_comm] using hg⟩
  · intro hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
    have hak := Finset.mem_range.mp ha
    apply Finset.mem_biUnion.mpr
    refine ⟨a*n+i.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,?_⟩
    · rw [hm]
      have h := Nat.mul_le_mul_right n (show a+1 ≤ k by omega)
      nlinarith [i.isLt]
    · exact agentAt_round i a
    · simp [hx a hak]

lemma bundle_card [Nonempty M] (σ : Fin n → List M) (hσ : ∀ i, IsRanking (σ i))
    (i : Fin n) (k : ℕ) (hm : Fintype.card M = k*n) : (roundRobin σ i).card = k := by
  obtain ⟨x,hx⟩ := round_sequence σ hσ i k hm
  rw [final_bundle σ i x k hm hx]
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro a ha b hb he
  have hab : a*n+i.val = b*n+i.val := pick_time_unique σ _ _ (x a)
    (hx a (Finset.mem_range.mp ha)) (by rw [he]; exact hx b (Finset.mem_range.mp hb))
  have hn := NeZero.pos n
  nlinarith

lemma time_enum_exists [Nonempty M] (σ : Fin n → List M) (hσ : ∀ i, IsRanking (σ i))
    (A : Finset M) (k : ℕ) (hcard : A.card = k) :
    ∃ y : ℕ → M, IsTimeEnum σ A k y := by
  classical
  have hall : allocBefore σ (Fintype.card M) = Finset.univ :=
    Finset.eq_univ_of_card _ (alloc_card_eq σ hσ _ le_rfl)
  have hex : ∀ g : M, ∃ t < Fintype.card M, pick σ t = some g := by
    intro g
    apply (mem_alloc_iff σ g _).mp
    rw [hall]; exact Finset.mem_univ g
  let time : M → ℕ := fun g => Classical.choose (hex g)
  have htime : ∀ g, time g < Fintype.card M ∧ pick σ (time g) = some g :=
    fun g => Classical.choose_spec (hex g)
  have hinj : Function.Injective time := by
    intro a b hab
    have ha := (htime a).2
    rw [hab,(htime b).2] at ha
    exact (Option.some.inj ha).symm
  have hbefore : ∀ g t, g ∈ allocBefore σ t ↔ time g < t := by
    intro g t
    constructor
    · intro hg
      obtain ⟨s,hs,hsg⟩ := (mem_alloc_iff σ g t).mp hg
      have he := pick_time_unique σ s (time g) g hsg (htime g).2
      omega
    · intro h; exact (mem_alloc_iff σ g t).mpr ⟨time g,h,(htime g).2⟩
  let R : M → M → Prop := fun a b => time a ≤ time b
  letI : DecidableRel R := fun a b => inferInstanceAs (Decidable (time a ≤ time b))
  letI : IsTrans M R := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  letI : Std.Antisymm R := ⟨fun _ _ h1 h2 => hinj (le_antisymm h1 h2)⟩
  letI : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let l := A.sort R
  have hlen : l.length = k := (Finset.length_sort R).trans hcard
  let y : ℕ → M := fun a => if h : a < k then l.get ⟨a,by omega⟩ else Classical.ofNonempty
  refine ⟨y, ?_, ?_, ?_⟩
  · intro a ha b hb he
    have hak := Finset.mem_range.mp ha
    have hbk := Finset.mem_range.mp hb
    simp only [y,dif_pos hak,dif_pos hbk] at he
    have hi := (Finset.sort_nodup A R).injective_get he
    exact congrArg Fin.val hi
  · ext g
    constructor
    · rintro hg
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      have hak := Finset.mem_range.mp ha
      simp only [y,dif_pos hak]
      exact (Finset.mem_sort R).mp (List.get_mem _ _)
    · intro hg
      have hgl : g ∈ l := (Finset.mem_sort R).mpr hg
      obtain ⟨a,ha⟩ := List.mem_iff_get.mp hgl
      have hak : a.val < k := by simpa [hlen] using a.isLt
      exact Finset.mem_image.mpr ⟨a.val,Finset.mem_range.mpr hak,by simpa only [y,dif_pos hak] using ha⟩
  · intro a b hab hbk t hbt
    have hak : a < k := by omega
    have hsorted := (Finset.pairwise_sort A R).rel_get_of_lt
      (show (⟨a,by omega⟩ : Fin l.length) < ⟨b,by omega⟩ from hab)
    have hkey : time (y a) ≤ time (y b) := by
      simpa only [y,dif_pos hak,dif_pos hbk] using hsorted
    exact (hbefore _ _).mpr (lt_of_le_of_lt hkey ((hbefore _ _).mp hbt))

end RRCancelableEF1Infra
namespace RRCancelableEF1Infra

open RoundRobinEq.CancelableEF1
open RoundRobinEq.CancelableBluff (agentAt top IsRanking IsValuation IsCancelable marginal)

variable {M : Type*} [DecidableEq M]

lemma parity_cover (y : ℕ → M) (k : ℕ) (A : Finset M)
    (hinj : Set.InjOn y (Finset.range k : Set ℕ)) (hA : (Finset.range k).image y = A) :
    A.erase (y 0) = Y1 y k ∪ Y2 y k := by
  ext g
  constructor
  · intro hg
    obtain ⟨hne, hgA⟩ := Finset.mem_erase.mp hg
    rw [← hA] at hgA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hgA
    have hak := Finset.mem_range.mp ha
    have ha0 : 0 < a := by
      by_contra h
      have he0 : a = 0 := by omega
      exact hne (congrArg y he0)
    by_cases he : a % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨ha, by omega, he⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨ha, by omega⟩, rfl⟩)
  · intro hg
    have hex : ∃ a < k, 0 < a ∧ y a = g := by
      rcases Finset.mem_union.mp hg with hg | hg
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hak, ha2, _⟩ := Finset.mem_filter.mp ha
        exact ⟨a, Finset.mem_range.mp hak, by omega, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hak, hao⟩ := Finset.mem_filter.mp ha
        exact ⟨a, Finset.mem_range.mp hak, by omega, rfl⟩
    obtain ⟨a, hak, ha0, rfl⟩ := hex
    apply Finset.mem_erase.mpr
    constructor
    · intro he
      have h := hinj (by simp; exact hak) (by simp; omega) he
      omega
    · rw [← hA]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr hak, rfl⟩

lemma Y1_card_le (y : ℕ → M) (k : ℕ) : (Y1 y k).card ≤ k :=
  (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))

lemma Y2_card_le (y : ℕ → M) (k : ℕ) : (Y2 y k).card ≤ k :=
  (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))

lemma xPrefix_mono (x : ℕ → M) {a b : ℕ} (h : a ≤ b) : xPrefix x a ⊆ xPrefix x b :=
  Finset.image_subset_image (Finset.range_mono h)

end RRCancelableEF1Infra
open RoundRobinEq.CancelableEF1
open RoundRobinEq.CancelableEF1 in
theorem solution {M : Type*} [DecidableEq M] [Fintype M] {n : ℕ} [NeZero n]
    (k : ℕ) (hm : Fintype.card M = k * n)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (v : Fin n → Finset M → ℝ)
    (hv : ∀ i, RoundRobinEq.CancelableBluff.IsValuation (v i) ∧ IsSubadditive (v i) ∧ RoundRobinEq.CancelableBluff.IsCancelable (v i))
    (σ : Fin n → List M) (hσ : IsApproxPNE α v σ)
    (i j : Fin n) (hji : j ≠ i)
    (τ : List M) (hτ : IsStrictTruthfulFor (v i) τ)
    (y : ℕ → M) (hy : IsTimeEnum (Function.update σ i τ) (roundRobin σ j) k y) :
    v i ((roundRobin σ j).erase (y 0)) ≤ 2 / α * v i (roundRobin σ i) := by
  classical
  letI : Nonempty M := ⟨y 0⟩
  have hσ' : ∀ ℓ, RoundRobinEq.CancelableBluff.IsRanking ((Function.update σ i τ) ℓ) := by
    intro ℓ
    by_cases he : ℓ = i
    · subst ℓ; simpa using hτ.1
    · simpa [Function.update_of_ne he] using hσ.1 ℓ
  obtain ⟨x, hx⟩ := RRCancelableEF1Infra.round_sequence (Function.update σ i τ) hσ' i k hm
  have hS := RRCancelableEF1Infra.final_bundle (Function.update σ i τ) i x k hm hx
  have hdom := set_domination k hm v i j hji ⟨(hv i).1, (hv i).2.2⟩ σ hσ.1 τ hτ x y hx hy
  have hmono := (hv i).1.2
  have h1 : v i (xPrefix x (Y1 y k).card) ≤ v i (roundRobin (Function.update σ i τ) i) := by
    rw [hS]; exact hmono _ _ (RRCancelableEF1Infra.xPrefix_mono x (RRCancelableEF1Infra.Y1_card_le y k))
  have h2 : v i (xPrefix x (Y2 y k).card) ≤ v i (roundRobin (Function.update σ i τ) i) := by
    rw [hS]; exact hmono _ _ (RRCancelableEF1Infra.xPrefix_mono x (RRCancelableEF1Infra.Y2_card_le y k))
  have hcover := RRCancelableEF1Infra.parity_cover y k (roundRobin σ j) hy.1 hy.2.1
  have hsub := (hv i).2.1 (Y1 y k) (Y2 y k)
  have htotal : v i ((roundRobin σ j).erase (y 0)) ≤
      2 * v i (roundRobin (Function.update σ i τ) i) := by
    rw [hcover]; linarith [hdom.1, hdom.2]
  have hpne := hσ.2 i τ hτ.1
  have hval : v i (roundRobin (Function.update σ i τ) i) ≤ v i (roundRobin σ i) / α :=
    (le_div_iff₀ hα).mpr (by linarith)
  calc
    _ ≤ 2 * v i (roundRobin (Function.update σ i τ) i) := htotal
    _ ≤ 2 * (v i (roundRobin σ i) / α) := by linarith
    _ = 2 / α * v i (roundRobin σ i) := by ring
