-- Prove2me | solution 1 for RoundRobinEq.CancelableEF1.ineq_2_truthful
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:27:02.475794+00:00
-- url     : https://prove2.me/submissions/051c1606-fec3-4b3b-aa03-9493ea5017b8

import Mathlib
import Definitions.hex_a4.hex_30.Def_RoundRobinEq_CancelableEF1_Setting
import Definitions.hex_f2.hex_ce.Def_RoundRobinEq_CancelableEF1_DeviationOrders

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

/-- The first good of a list satisfying `p` has the smallest index among such goods. -/
lemma find_idxOf_le (l : List M) (p : M → Bool) (g h : M) (hg : l.find? p = some g)
    (hh : h ∈ l) (hp : p h = true) : l.idxOf g ≤ l.idxOf h := by
  induction l with
  | nil => simp at hh
  | cons a l ih =>
    by_cases ha : p a = true
    · have : g = a := by simpa [List.find?_cons, ha] using hg.symm
      subst this
      simp [List.idxOf_cons]
    · have hg' : l.find? p = some g := by simpa [List.find?_cons, ha] using hg
      have hga : g ≠ a := by
        intro e; subst e
        exact ha (List.find?_some hg')
      have hha : h ≠ a := by
        intro e; subst e; exact ha hp
      have hh' : h ∈ l := by
        rcases List.mem_cons.mp hh with e | e
        · exact absurd e hha
        · exact e
      have := ih hg' hh'
      simp only [List.idxOf_cons]
      have h1 : (a == g) = false := by simpa [beq_iff_eq] using (Ne.symm hga)
      have h2 : (a == h) = false := by simpa [beq_iff_eq] using (Ne.symm hha)
      simp [h1, h2]
      omega

/-- Lemma 2.2 for one swapped good: for a cancelable `v`, if `v({a}) ≤ v({b})` then
`v(R ∪ {a}) ≤ v(R ∪ {b})` for every `R` avoiding `a` and `b`. -/
lemma cancel_insert (v : Finset M → ℝ) (hc : IsCancelable v) (a b : M)
    (hab : v {a} ≤ v {b}) (R : Finset M) (ha : a ∉ R) (hb : b ∉ R) :
    v (insert a R) ≤ v (insert b R) := by
  induction R using Finset.induction_on with
  | empty => simpa using hab
  | @insert c R hcR ih =>
    have hac : a ≠ c := fun e => ha (by simp [e])
    have hbc : b ≠ c := fun e => hb (by simp [e])
    have ih' := ih (fun h => ha (Finset.mem_insert_of_mem h))
      (fun h => hb (Finset.mem_insert_of_mem h))
    by_contra hlt
    push_neg at hlt
    rw [Finset.insert_comm a c R, Finset.insert_comm b c R] at hlt
    have hg : c ∉ insert a R ∪ insert b R := by
      simp only [Finset.mem_union, Finset.mem_insert, not_or]
      exact ⟨⟨Ne.symm hac, hcR⟩, Ne.symm hbc, hcR⟩
    have := hc (insert a R) (insert b R) c hg hlt
    linarith

/-- Pointwise domination along an enumeration (the forward induction of Lemma 3.3, p. 8): if
`w r ∉ {w_0, …, w_{r-1}} ∪ {x_0, …, x_{r-1}}`, `x r ∉ {x_0, …, x_{r-1}}` and
`v({w r}) ≤ v({x r})` for all `r < c`, then `v({w_0, …, w_{c-1}}) ≤ v({x_0, …, x_{c-1}})`. -/
lemma chain_domination (v : Finset M → ℝ) (hc : IsCancelable v) (w x : ℕ → M) (c : ℕ)
    (h1 : ∀ r < c, w r ∉ (Finset.range r).image w)
    (h2 : ∀ r < c, w r ∉ (Finset.range r).image x)
    (h3 : ∀ r < c, x r ∉ (Finset.range r).image x)
    (h4 : ∀ r < c, v {w r} ≤ v {x r}) :
    v ((Finset.range c).image w) ≤ v ((Finset.range c).image x) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have ih' := ih (fun r hr => h1 r (by omega)) (fun r hr => h2 r (by omega))
      (fun r hr => h3 r (by omega)) (fun r hr => h4 r (by omega))
    rw [Finset.range_add_one, Finset.image_insert, Finset.image_insert]
    have hstep1 : v (insert (w c) ((Finset.range c).image w)) ≤
        v (insert (w c) ((Finset.range c).image x)) := by
      by_contra hlt
      push_neg at hlt
      have hg : w c ∉ (Finset.range c).image w ∪ (Finset.range c).image x := by
        simp only [Finset.mem_union, not_or]
        exact ⟨h1 c (by omega), h2 c (by omega)⟩
      have := hc ((Finset.range c).image w) ((Finset.range c).image x) (w c) hg hlt
      linarith
    exact hstep1.trans (cancel_insert v hc (w c) (x c) (h4 c (by omega)) _
      (h2 c (by omega)) (h3 c (by omega)))

variable [Fintype M] {n : ℕ} [NeZero n]

/-- Goods of `A_j` allocated in the first `t` steps of the run of `σ` were picked at `j`'s steps. -/
lemma bundle_alloc_count (σ : Fin n → List M) (j : Fin n) (t : ℕ) :
    (roundRobin σ j ∩ allocBefore σ t).card ≤ Nat.count (fun s => agentAt n s = j) t := by
  rw [Nat.count_eq_card_filter_range]
  let T := (Finset.range t).filter (fun s => agentAt n s = j)
  have hsub : roundRobin σ j ∩ allocBefore σ t ⊆ T.biUnion (fun s => (pick σ s).toFinset) := by
    intro g hg
    obtain ⟨hgA, hgt⟩ := Finset.mem_inter.mp hg
    obtain ⟨s, hs, hg⟩ := Finset.mem_biUnion.mp hgA
    obtain ⟨_, hsj⟩ := Finset.mem_filter.mp hs
    have hpick : pick σ s = some g := by simpa using hg
    obtain ⟨s', hs', hp'⟩ := (mem_alloc_iff σ g t).mp hgt
    have := pick_time_unique σ s s' g hpick hp'
    apply Finset.mem_biUnion.mpr
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsj⟩, hg⟩
  calc
    _ ≤ (T.biUnion (fun s => (pick σ s).toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ T, (pick σ s).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ T, 1 := by
      apply Finset.sum_le_sum
      intro s _
      cases pick σ s <;> simp
    _ = T.card := by simp

/-- Lemmas 4.6–4.7 in the form used here: right before agent `i`'s step in (0-based) round `r` of
Round-Robin(τ, σ_{-i}), at most `2r + 1` goods of `A_j = RR(σ)_j` have been allocated. -/
lemma deviated_count (σ : Fin n → List M) (i j : Fin n) (τ : List M) (r : ℕ) :
    (roundRobin σ j ∩ allocBefore (Function.update σ i τ) (r * n + i.val)).card ≤ 2 * r + 1 := by
  have hsub : roundRobin σ j ∩ allocBefore (Function.update σ i τ) (r * n + i.val) ⊆
      (roundRobin σ j ∩ allocBefore σ (r * n + i.val)) ∪
        (allocBefore (Function.update σ i τ) (r * n + i.val) \ allocBefore σ (r * n + i.val)) := by
    intro g hg
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hg ⊢
    by_cases h : g ∈ allocBefore σ (r * n + i.val)
    · exact Or.inl ⟨hg.1, h⟩
    · exact Or.inr ⟨hg.2, h⟩
  have hA : (roundRobin σ j ∩ allocBefore σ (r * n + i.val)).card ≤ r + 1 := by
    refine (bundle_alloc_count σ j _).trans ?_
    refine (Nat.count_monotone _ ?_).trans (count_before j (r + 1))
    have := i.isLt
    nlinarith
  have hB := (discrepancy_count σ i τ (r * n + i.val)).trans (count_before i r)
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (r + 1) + r := Nat.add_le_add hA hB
    _ = 2 * r + 1 := by ring

/-- A good of `A_j` with (0-based) time index `a ≥ 2r + 1` is still unallocated when agent `i`
moves in (0-based) round `r` of Round-Robin(τ, σ_{-i}). -/
lemma late_available (σ : Fin n → List M) (i j : Fin n) (τ : List M) (k : ℕ) (y : ℕ → M)
    (hy : IsTimeEnum (Function.update σ i τ) (roundRobin σ j) k y)
    (r a : ℕ) (hra : 2 * r + 1 ≤ a) (hak : a < k) :
    y a ∉ allocBefore (Function.update σ i τ) (r * n + i.val) := by
  intro hmem
  have hsub : (Finset.range (a + 1)).image y ⊆
      roundRobin σ j ∩ allocBefore (Function.update σ i τ) (r * n + i.val) := by
    intro g hg
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hg
    have hb' := Finset.mem_range.mp hb
    apply Finset.mem_inter.mpr
    constructor
    · rw [← hy.2.1]
      exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), rfl⟩
    · rcases Nat.lt_or_ge b a with hlt | hge
      · exact hy.2.2 b a hlt hak _ hmem
      · have : b = a := by omega
        subst this; exact hmem
  have hcard : ((Finset.range (a + 1)).image y).card = a + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro b hb c hc he
    exact hy.1 (by simp at hb ⊢; omega) (by simp at hc ⊢; omega) he
  have := Finset.card_le_card hsub
  have := deviated_count σ i j τ r
  omega

/-- The core domination: for an injective index map `f` with `2r + 1 ≤ f r < k`, the goods
`y (f 0), …, y (f (c-1))` of `A_j` are dominated by `x_0, …, x_{c-1}`. -/
lemma core_domination (σ : Fin n → List M) (hσ : ∀ ℓ, IsRanking (σ ℓ))
    (v : Finset M → ℝ) (hc : IsCancelable v)
    (i j : Fin n) (τ : List M) (hτ : IsStrictTruthfulFor v τ) (k : ℕ)
    (x y : ℕ → M)
    (hx : IsRoundEnum (Function.update σ i τ) i k x)
    (hy : IsTimeEnum (Function.update σ i τ) (roundRobin σ j) k y)
    (c : ℕ) (f : ℕ → ℕ) (hf : ∀ r < c, 2 * r + 1 ≤ f r ∧ f r < k)
    (hfinj : ∀ r < c, ∀ s < c, f r = f s → r = s) :
    v ((Finset.range c).image (fun r => y (f r))) ≤ v (xPrefix x c) := by
  set σ' := Function.update σ i τ with hσ'
  have hxprefix : ∀ r s, s < r → r < k → x s ∈ allocBefore σ' (r * n + i.val) := by
    intro r s hsr hrk
    have hp := hx s (by omega)
    apply alloc_mono σ' _ (pick_mem_next σ' _ _ hp)
    have := Nat.mul_le_mul_right n (show s + 1 ≤ r by omega)
    have := NeZero.pos n
    nlinarith
  apply chain_domination v hc (fun r => y (f r)) x c
  · intro r hr hmem
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hmem
    have hs' := Finset.mem_range.mp hs
    have := hy.1 (by simp; exact (hf s (by omega)).2) (by simp; exact (hf r hr).2) he
    have := hfinj s (by omega) r hr this
    omega
  · intro r hr hmem
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hmem
    have hs' := Finset.mem_range.mp hs
    have hrk : r < k := by have := hf r hr; omega
    apply late_available σ i j τ k y hy r (f r) (hf r hr).1 (hf r hr).2
    rw [← he]
    exact hxprefix r s hs' hrk
  · intro r hr hmem
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hmem
    have hs' := Finset.mem_range.mp hs
    have hrk : r < k := by have := hf r hr; omega
    have hp := hx r hrk
    apply pick_fresh σ' _ _ hp
    rw [← he]
    exact hxprefix r s hs' hrk
  · intro r hr
    have hrk : r < k := by have := hf r hr; omega
    have hp := hx r hrk
    have hav := late_available σ i j τ k y hy r (f r) (hf r hr).1 (hf r hr).2
    unfold pick top at hp
    rw [agentAt_round i r, hσ', Function.update_self] at hp
    have hle := find_idxOf_le τ _ (x r) (y (f r)) hp (hτ.1.2 _) (by simpa using hav)
    by_contra hlt
    push_neg at hlt
    have := hτ.2 (y (f r)) (x r) hlt
    omega

lemma Y2_eq (y : ℕ → M) (k : ℕ) :
    Y2 y k = (Finset.range (k / 2)).image (fun r => y (2 * r + 1)) := by
  unfold Y2
  have : (Finset.range k).filter (fun a => a % 2 = 1) =
      (Finset.range (k / 2)).image (fun r => 2 * r + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨a / 2, by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩
      omega
  rw [this, Finset.image_image]
  rfl

lemma Y1_eq (y : ℕ → M) (k : ℕ) :
    Y1 y k = (Finset.range ((k - 1) / 2)).image (fun r => y (2 * r + 2)) := by
  unfold Y1
  have : (Finset.range k).filter (fun a => 2 ≤ a ∧ a % 2 = 0) =
      (Finset.range ((k - 1) / 2)).image (fun r => 2 * r + 2) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨a / 2 - 1, by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩
      omega
  rw [this, Finset.image_image]
  rfl

lemma card_enum (y : ℕ → M) (k c : ℕ) (hinj : Set.InjOn y (Finset.range k : Set ℕ))
    (f : ℕ → ℕ) (hf : ∀ r < c, f r < k) (hfinj : ∀ r < c, ∀ s < c, f r = f s → r = s) :
    ((Finset.range c).image (fun r => y (f r))).card = c := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro r hr s hs he
  simp only [Finset.coe_range, Set.mem_Iio] at hr hs
  exact hfinj r hr s hs (hinj (by simp; exact hf r hr) (by simp; exact hf s hs) he)

/-- Milestone 2 (set domination). -/
theorem set_domination_proof (k : ℕ)
    (v : Fin n → Finset M → ℝ) (i j : Fin n)
    (hvi : IsValuation (v i) ∧ IsCancelable (v i))
    (σ : Fin n → List M) (hσ : ∀ ℓ, IsRanking (σ ℓ))
    (τ : List M) (hτ : IsStrictTruthfulFor (v i) τ)
    (x y : ℕ → M)
    (hx : IsRoundEnum (Function.update σ i τ) i k x)
    (hy : IsTimeEnum (Function.update σ i τ) (roundRobin σ j) k y) :
    v i (Y1 y k) ≤ v i (xPrefix x (Y1 y k).card) ∧
      v i (Y2 y k) ≤ v i (xPrefix x (Y2 y k).card) := by
  constructor
  · have hf : ∀ r < (k - 1) / 2, 2 * r + 1 ≤ 2 * r + 2 ∧ 2 * r + 2 < k := fun r hr => by omega
    have hfinj : ∀ r < (k - 1) / 2, ∀ s < (k - 1) / 2, 2 * r + 2 = 2 * s + 2 → r = s :=
      fun r _ s _ h => by omega
    rw [Y1_eq, card_enum y k _ hy.1 (fun r => 2 * r + 2) (fun r hr => (hf r hr).2) hfinj]
    exact core_domination σ hσ (v i) hvi.2 i j τ hτ k x y hx hy _ (fun r => 2 * r + 2) hf hfinj
  · have hf : ∀ r < k / 2, 2 * r + 1 ≤ 2 * r + 1 ∧ 2 * r + 1 < k := fun r hr => by omega
    have hfinj : ∀ r < k / 2, ∀ s < k / 2, 2 * r + 1 = 2 * s + 1 → r = s :=
      fun r _ s _ h => by omega
    rw [Y2_eq, card_enum y k _ hy.1 (fun r => 2 * r + 1) (fun r hr => (hf r hr).2) hfinj]
    exact core_domination σ hσ (v i) hvi.2 i j τ hτ k x y hx hy _ (fun r => 2 * r + 1) hf hfinj

end RRCancelableEF1Infra
namespace RRCancelableEF1Infra

open RoundRobinEq.CancelableEF1
open RoundRobinEq.CancelableBluff (agentAt top IsRanking IsValuation IsCancelable marginal)

variable {M : Type*} [DecidableEq M] [Fintype M] {n : ℕ} [NeZero n]

/-- Inequality (2) for the truthful deviation, for `Y = {y (f 0), …, y (f (c-1))}` with
`2r + 1 ≤ f r < k`. -/
lemma ineq2_core (σ : Fin n → List M)
    (v : Finset M → ℝ) (hc : IsCancelable v)
    (i j : Fin n) (τ : List M) (hτ : IsStrictTruthfulFor v τ) (k : ℕ)
    (x y : ℕ → M)
    (hx : IsRoundEnum (Function.update σ i τ) i k x)
    (hy : IsTimeEnum (Function.update σ i τ) (roundRobin σ j) k y)
    (c : ℕ) (f : ℕ → ℕ) (hf : ∀ r < c, 2 * r + 1 ≤ f r ∧ f r < k)
    (hfinj : ∀ r < c, ∀ s < c, f r = f s → r = s)
    (z : ℕ → M) (hz : IsAlg3Order v x ((Finset.range c).image (fun r => y (f r))) z) :
    ∀ r < ((Finset.range c).image (fun r => y (f r))).card,
      marginal v {z r} (xPrefix x r) ≤ marginal v {x r} (xPrefix x r) := by
  set σ' := Function.update σ i τ with hσ'
  set Y := (Finset.range c).image (fun r => y (f r)) with hYdef
  have hYc : Y.card = c := card_enum y k c hy.1 f (fun r hr => (hf r hr).2) hfinj
  intro r hr
  rw [hYc] at hr
  have hrk : r < k := by have := hf r hr; omega
  set S := allocBefore σ' (r * n + i.val) with hSdef
  -- the goods of `Y` already allocated are among the first `r` of them
  have hB : Y ∩ S ⊆ (Finset.range r).image (fun r => y (f r)) := by
    intro g hg
    obtain ⟨hgY, hgS⟩ := Finset.mem_inter.mp hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hgY
    have hs' := Finset.mem_range.mp hs
    refine Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr ?_, rfl⟩
    by_contra hsr
    exact late_available σ i j τ k y hy r (f s) (by have := hf s hs'; omega) (hf s hs').2 hgS
  have hBcard : (Y ∩ S).card ≤ r :=
    (Finset.card_le_card hB).trans (Finset.card_image_le.trans (by simp))
  have hzinj : Set.InjOn z (Finset.range Y.card : Set ℕ) := by
    apply Finset.card_image_iff.mp
    rw [hz.2.1, Finset.card_range]
  have hZcard : ((Finset.range (r + 1)).image z).card = r + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb he
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hzinj (by simp; omega) (by simp; omega) he
  obtain ⟨e, he, heB⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Y ∩ S) (t := (Finset.range (r + 1)).image z) (by omega)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
  have ht' := Finset.mem_range.mp ht
  have hzY : z t ∈ Y := by
    rw [← hz.2.1]; exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  have hzS : z t ∉ S := fun h => heB (Finset.mem_inter.mpr ⟨hzY, h⟩)
  -- the prefix `{x_0, …, x_{r-1}}` has been allocated
  have hXS : xPrefix x r ⊆ S := by
    intro g hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
    have hs' := Finset.mem_range.mp hs
    have hp := hx s (by omega)
    apply alloc_mono σ' _ (pick_mem_next σ' _ _ hp)
    have := Nat.mul_le_mul_right n (show s + 1 ≤ r by omega)
    have := NeZero.pos n
    nlinarith
  have hp := hx r hrk
  have hxr : x r ∉ xPrefix x r := fun h => pick_fresh σ' _ _ hp (hXS h)
  -- truthful picking: `v({z_t}) ≤ v({x_r})`
  have hsing : v {z t} ≤ v {x r} := by
    unfold pick top at hp
    rw [agentAt_round i r, hσ', Function.update_self] at hp
    have hle := find_idxOf_le τ _ (x r) (z t) hp (hτ.1.2 _) (by simpa using hzS)
    by_contra hlt
    push_neg at hlt
    have := hτ.2 (z t) (x r) hlt
    omega
  have hcan := cancel_insert v hc (z t) (x r) hsing (xPrefix x r) (fun h => hzS (hXS h)) hxr
  have halg := hz.2.2 r (by omega) t (by omega)
  have hmt : marginal v {z t} (xPrefix x r) ≤ marginal v {x r} (xPrefix x r) := by
    simp only [marginal, Finset.singleton_union]
    linarith
  exact halg.trans hmt

end RRCancelableEF1Infra
open RoundRobinEq.CancelableEF1 in
theorem solution {M : Type*} [DecidableEq M] [Fintype M] {n : ℕ} [NeZero n]
    (k : ℕ) (hm : Fintype.card M = k * n)
    (v : Fin n → Finset M → ℝ) (i j : Fin n) (hji : j ≠ i)
    (hvi : RoundRobinEq.CancelableBluff.IsValuation (v i) ∧ RoundRobinEq.CancelableBluff.IsCancelable (v i))
    (σ : Fin n → List M) (hσ : ∀ ℓ, RoundRobinEq.CancelableBluff.IsRanking (σ ℓ))
    (τ : List M) (hτ : IsStrictTruthfulFor (v i) τ)
    (x y z₁ z₂ : ℕ → M)
    (hx : IsRoundEnum (Function.update σ i τ) i k x)
    (hy : IsTimeEnum (Function.update σ i τ) (roundRobin σ j) k y)
    (hz₁ : IsAlg3Order (v i) x (Y1 y k) z₁)
    (hz₂ : IsAlg3Order (v i) x (Y2 y k) z₂) :
    (∀ r < (Y1 y k).card,
        RoundRobinEq.CancelableBluff.marginal (v i) {z₁ r} (xPrefix x r) ≤ RoundRobinEq.CancelableBluff.marginal (v i) {x r} (xPrefix x r)) ∧
      ∀ r < (Y2 y k).card,
        RoundRobinEq.CancelableBluff.marginal (v i) {z₂ r} (xPrefix x r) ≤ RoundRobinEq.CancelableBluff.marginal (v i) {x r} (xPrefix x r) := by
  constructor
  · have hf : ∀ r < (k - 1) / 2, 2 * r + 1 ≤ 2 * r + 2 ∧ 2 * r + 2 < k := fun r hr => by omega
    have hfinj : ∀ r < (k - 1) / 2, ∀ s < (k - 1) / 2, 2 * r + 2 = 2 * s + 2 → r = s :=
      fun r _ s _ h => by omega
    rw [RRCancelableEF1Infra.Y1_eq] at hz₁ ⊢
    exact RRCancelableEF1Infra.ineq2_core σ (v i) hvi.2 i j τ hτ k x y hx hy _
      (fun r => 2 * r + 2) hf hfinj z₁ hz₁
  · have hf : ∀ r < k / 2, 2 * r + 1 ≤ 2 * r + 1 ∧ 2 * r + 1 < k := fun r hr => by omega
    have hfinj : ∀ r < k / 2, ∀ s < k / 2, 2 * r + 1 = 2 * s + 1 → r = s :=
      fun r _ s _ h => by omega
    rw [RRCancelableEF1Infra.Y2_eq] at hz₂ ⊢
    exact RRCancelableEF1Infra.ineq2_core σ (v i) hvi.2 i j τ hτ k x y hx hy _
      (fun r => 2 * r + 1) hf hfinj z₂ hz₂
