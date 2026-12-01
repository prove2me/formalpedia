-- Prove2me | solution 1 for LubyRackoff.main_red
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:15:33.323994+00:00
-- url     : https://prove2.me/submissions/14eec010-ec32-4bbe-b8e0-630886c19a54

import Definitions.hex_4a.hex_a7.Def_LubyRackoffReduction
import Theorems.hex_51.hex_49.Thm_LubyRackoff_three_round
import Theorems.hex_87.hex_f4.Thm_LubyRackoff_four_round


namespace LubyRackoff

open Finset

section Prob
variable {Ω : Type*} [Fintype Ω]

lemma prob_def (P : Ω → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by
  classical
  rw [prob_def]; positivity

lemma prob_le_one (P : Ω → Prop) : prob P ≤ 1 := by
  classical
  rw [prob_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by simp)

lemma prob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q := by
  classical
  rw [prob_def, prob_def]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun ω _ hp => h ω hp))

lemma prob_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : prob P = prob Q := by
  have : P = Q := funext fun ω => propext (h ω)
  rw [this]

lemma prob_not [Nonempty Ω] (P : Ω → Prop) : prob (fun ω => ¬ P ω) = 1 - prob P := by
  classical
  rw [prob_def, prob_def, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]
  have := card_filter_add_card_filter_not (s := (univ : Finset Ω)) P
  rw [card_univ] at this
  rw [add_comm]; exact_mod_cast this

/-- Splitting an event along the values of a map into a finite set. -/
lemma prob_eq_sum {β : Type*} [DecidableEq β] (P : Ω → Prop) (f : Ω → β)
    (s : Finset β) (hs : ∀ ω, P ω → f ω ∈ s) :
    prob P = ∑ b ∈ s, prob (fun ω => P ω ∧ f ω = b) := by
  classical
  rw [prob_def]
  simp_rw [prob_def, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := f) (t := s) (fun ω hω => hs ω (by simpa using hω))]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  congr 2; ext ω; simp

lemma sum_prob_le {β : Type*} [DecidableEq β] (P : Ω → Prop) (f : Ω → β) (s : Finset β) :
    ∑ b ∈ s, prob (fun ω => P ω ∧ f ω = b) ≤ prob P := by
  classical
  rw [prob_eq_sum (fun ω => P ω) (fun ω => if f ω ∈ s then some (f ω) else none)
    (s.image some ∪ {none}) (by intro ω _; split_ifs with h <;> simp [h])]
  rw [sum_union (by simp), sum_image (by simp)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun b hb => le_of_eq ?_) (sum_nonneg fun _ _ => prob_nonneg _)
  apply prob_congr; intro ω
  constructor
  · rintro ⟨h1, rfl⟩; simp [h1, hb]
  · rintro ⟨h1, h2⟩; split_ifs at h2 with h <;> simp_all

end Prob

namespace OComp
variable {X Y α : Type}

/-- Running `c` against any oracle consistent with a transcript of `c` reproduces it. -/
lemma transcript_eq_iff (c : OComp X Y α) (O O' : X → Y) :
    c.transcript O = c.transcript O' ↔ ∀ p ∈ c.transcript O', O p.1 = p.2 := by
  induction c with
  | ret a => simp [transcript]
  | query x k ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2
      exact (ih _).1 h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1]; exact (ih _).2 h2

lemma eval_eq_of_transcript_eq (c : OComp X Y α) (O O' : X → Y)
    (h : c.transcript O = c.transcript O') : c.eval O = c.eval O' := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    simp only [eval]
    rw [h1] at h2 ⊢
    exact ih _ h2

end OComp

/-- The H-coefficient lemma. -/
theorem hcoeff_proof {X Y Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (D : Dist X Y) (O₁ : Ω₁ → X → Y) (O₂ : Ω₂ → X → Y) (good : List (X × Y) → Prop)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hgood : ∀ ω₂ : Ω₂, good (D.transcript (O₂ ω₂)) →
      (1 - ε₁) * prob (fun ω : Ω₂ => ∀ p ∈ D.transcript (O₂ ω₂), O₂ ω p.1 = p.2)
        ≤ prob (fun ω : Ω₁ => ∀ p ∈ D.transcript (O₂ ω₂), O₁ ω p.1 = p.2))
    (hbad : prob (fun ω : Ω₂ => ¬ good (D.transcript (O₂ ω))) ≤ ε₂) :
    adv D O₁ O₂ ≤ ε₁ + ε₂ := by
  classical
  -- one-sided bound for each output value
  have key : ∀ b : Bool, prob (fun ω => D.eval (O₂ ω) = b) - prob (fun ω => D.eval (O₁ ω) = b)
      ≤ ε₁ + ε₂ := by
    intro b
    set S := (univ.filter (fun ω => D.eval (O₂ ω) = b)).image (fun ω => D.transcript (O₂ ω))
      with hS
    have hmem : ∀ τ ∈ S, ∃ ω₂, D.transcript (O₂ ω₂) = τ ∧ D.eval (O₂ ω₂) = b := by
      intro τ hτ; simp only [hS, mem_image, mem_filter, mem_univ, true_and] at hτ
      obtain ⟨ω, h1, h2⟩ := hτ; exact ⟨ω, h2, h1⟩
    have h2 : prob (fun ω => D.eval (O₂ ω) = b)
        = ∑ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ) :=
      prob_eq_sum _ (fun ω => D.transcript (O₂ ω)) S (fun ω h => by
        simp only [hS, mem_image, mem_filter, mem_univ, true_and]; exact ⟨ω, h, rfl⟩)
    have h1 : ∑ τ ∈ S, prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        ≤ prob (fun ω => D.eval (O₁ ω) = b) := sum_prob_le _ _ _
    -- per-transcript probabilities
    have p2eq : ∀ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
        = prob (fun ω : Ω₂ => ∀ p ∈ τ, O₂ ω p.1 = p.2) := by
      intro τ hτ
      obtain ⟨ω₂, rfl, hb⟩ := hmem τ hτ
      apply prob_congr; intro ω
      rw [← OComp.transcript_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(OComp.eval_eq_of_transcript_eq _ _ _ h).trans hb, h⟩
    have p1eq : ∀ τ ∈ S, prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        = prob (fun ω : Ω₁ => ∀ p ∈ τ, O₁ ω p.1 = p.2) := by
      intro τ hτ
      obtain ⟨ω₂, rfl, hb⟩ := hmem τ hτ
      apply prob_congr; intro ω
      rw [← OComp.transcript_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(OComp.eval_eq_of_transcript_eq _ _ _ h).trans hb, h⟩
    -- bad part
    have hbadS : ∑ τ ∈ S, (if good τ then 0 else
        prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)) ≤ ε₂ := by
      refine le_trans ?_ hbad
      calc _ = ∑ τ ∈ S, prob (fun ω => (D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω)))
                ∧ D.transcript (O₂ ω) = τ) := by
              refine sum_congr rfl fun τ _ => ?_
              split_ifs with hg
              · symm
                have : ∀ ω, ¬ ((D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω)))
                    ∧ D.transcript (O₂ ω) = τ) := by
                  rintro ω ⟨⟨_, hn⟩, rfl⟩; exact hn hg
                rw [prob_def]; simp [this]
              · apply prob_congr; intro ω
                constructor
                · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hg⟩, rfl⟩
                · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        _ ≤ prob (fun ω => D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω))) := sum_prob_le _ _ _
        _ ≤ _ := prob_mono fun ω h => h.2
    have hgoodS : ∀ τ ∈ S,
        prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          - prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        ≤ ε₁ * prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          + (if good τ then 0 else
              prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)) := by
      intro τ hτ
      rw [p1eq τ hτ, p2eq τ hτ]
      have hp1 := prob_nonneg (fun ω : Ω₁ => ∀ p ∈ τ, O₁ ω p.1 = p.2)
      have hp2 := prob_nonneg (fun ω : Ω₂ => ∀ p ∈ τ, O₂ ω p.1 = p.2)
      split_ifs with hg
      · obtain ⟨ω₂, rfl, _⟩ := hmem τ hτ
        have := hgood ω₂ hg
        linarith
      · nlinarith
    have hsum2 : ∑ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ) ≤ 1 :=
      h2 ▸ prob_le_one _
    calc prob (fun ω => D.eval (O₂ ω) = b) - prob (fun ω => D.eval (O₁ ω) = b)
        ≤ ∑ τ ∈ S, (prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          - prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)) := by
          rw [sum_sub_distrib, h2]; linarith
      _ ≤ ∑ τ ∈ S, (ε₁ * prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          + (if good τ then 0 else
              prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ))) :=
          sum_le_sum hgoodS
      _ ≤ ε₁ * 1 + ε₂ := by
          rw [sum_add_distrib, ← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left hsum2 hε₁) hbadS
      _ = ε₁ + ε₂ := by ring
  have ht := key true
  have hf := key false
  have e1 : prob (fun ω => D.eval (O₁ ω) = false) = 1 - prob (fun ω => D.eval (O₁ ω) = true) := by
    rw [← prob_not]; exact prob_congr fun ω => by simp
  have e2 : prob (fun ω => D.eval (O₂ ω) = false) = 1 - prob (fun ω => D.eval (O₂ ω) = true) := by
    rw [← prob_not]; exact prob_congr fun ω => by simp
  unfold adv
  rw [abs_le]
  constructor <;> linarith

end LubyRackoff


namespace LubyRackoff

open Finset

section
variable {Ω : Type*} [Fintype Ω]

lemma prob_eq_of_equiv (e : Ω ≃ Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q (e ω)) :
    prob P = prob Q := by
  classical
  rw [prob_def, prob_def]
  congr 2
  refine card_bij (fun ω _ => e ω) (by intro ω hω; simpa [h] using hω) (by intro a _ b _ hab; exact e.injective hab) ?_
  intro b hb
  refine ⟨e.symm b, by simpa [h] using hb, by simp⟩

/-- If an event splits evenly along the values of `g` in `S`, each piece has mass `prob P / |S|`. -/
lemma prob_split_even {β : Type*} [DecidableEq β] (P : Ω → Prop) (g : Ω → β) (S : Finset β)
    (hS : ∀ ω, P ω → g ω ∈ S)
    (hsym : ∀ y ∈ S, ∀ y' ∈ S, prob (fun ω => P ω ∧ g ω = y) = prob (fun ω => P ω ∧ g ω = y'))
    (y : β) (hy : y ∈ S) : prob (fun ω => P ω ∧ g ω = y) * S.card = prob P := by
  classical
  rw [prob_eq_sum P g S hS, sum_congr rfl (fun y' hy' => hsym y' hy' y hy), sum_const, nsmul_eq_mul,
    mul_comm]

lemma prob_exists_le {ι : Type*} (s : Finset ι) (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, prob (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob_def]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans ?_ (add_le_add (le_refl _) ih)
    rw [prob_def, prob_def, prob_def, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_insert, exists_eq_or_imp, mem_union] at hω ⊢
    exact hω

end

/-! ### Uniform functions -/

section Fun
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `f` agrees with the list of pairs `ρ`. -/
def Agrees {α β : Type} (f : α → β) (ρ : List (α × β)) : Prop := ∀ p ∈ ρ, f p.1 = p.2

lemma prob_fun_cons (ρ : List (A × B)) (x : A) (hx : x ∉ ρ.map Prod.fst) (y : B) :
    prob (fun f : A → B => Agrees f ((x, y) :: ρ)) * Fintype.card B
      = prob (fun f : A → B => Agrees f ρ) := by
  classical
  have h := prob_split_even (fun f : A → B => Agrees f ρ) (fun f => f x) univ (by simp)
    (by
      intro y₁ _ y₂ _
      apply prob_eq_of_equiv
        (Function.Involutive.toPerm (fun f : A → B => Function.update f x (Equiv.swap y₁ y₂ (f x)))
          (by intro f; ext z; by_cases hz : z = x <;> simp [hz, Function.update]))
      intro f
      change _ ↔ Agrees (Function.update f x (Equiv.swap y₁ y₂ (f x))) ρ ∧
        Function.update f x (Equiv.swap y₁ y₂ (f x)) x = y₂
      rw [Function.update_self]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, by simp [h2]⟩
        have hne : p.1 ≠ x := fun h => hx (List.mem_map.2 ⟨p, hp, h⟩)
        rw [Function.update_of_ne hne]; exact h1 p hp
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, ?_⟩
        · have hne : p.1 ≠ x := fun h => hx (List.mem_map.2 ⟨p, hp, h⟩)
          have := h1 p hp; rwa [Function.update_of_ne hne] at this
        · rw [Equiv.swap_apply_eq_iff] at h2; simpa using h2) y (mem_univ y)
  rw [card_univ] at h
  rw [← h]
  congr 1
  apply prob_congr; intro f
  simp [Agrees, and_comm]

lemma prob_fun_agrees [Nonempty B] (ρ : List (A × B)) (hρ : (ρ.map Prod.fst).Nodup) :
    prob (fun f : A → B => Agrees f ρ) = ((Fintype.card B : ℝ)⁻¹) ^ ρ.length := by
  classical
  induction ρ with
  | nil =>
    have : Fintype.card B ≠ 0 := Fintype.card_ne_zero
    simp [Agrees, prob_def, this]
  | cons p ρ ih =>
    simp only [List.map_cons, List.nodup_cons] at hρ
    have hB : (0 : ℝ) < Fintype.card B := by
      have : Nonempty B := ⟨p.2⟩
      exact_mod_cast Fintype.card_pos
    have := prob_fun_cons ρ p.1 hρ.1 p.2
    rw [ih hρ.2] at this
    rw [List.length_cons, pow_succ, ← this]
    field_simp

end Fun

/-! ### Uniform permutations -/

section Perm
variable {β : Type} [Fintype β] [DecidableEq β]

lemma prob_perm_cons (ρ : List (β × β)) (x : β) (hx : x ∉ ρ.map Prod.fst) (y : β)
    (hy : y ∉ ρ.map Prod.snd) :
    prob (fun π : Equiv.Perm β => Agrees π ((x, y) :: ρ))
        * (Fintype.card β - (ρ.map Prod.snd).toFinset.card : ℕ)
      = prob (fun π : Equiv.Perm β => Agrees π ρ) := by
  classical
  set S := univ \ (ρ.map Prod.snd).toFinset
  have hScard : S.card = Fintype.card β - (ρ.map Prod.snd).toFinset.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have h := prob_split_even (fun π : Equiv.Perm β => Agrees π ρ) (fun π => π x) S
    (by
      intro π hπ
      simp only [S, mem_sdiff, mem_univ, List.mem_toFinset, List.mem_map, true_and, not_exists,
        not_and]
      intro p hp hpx
      apply hx; refine List.mem_map.2 ⟨p, hp, ?_⟩
      apply π.injective; rw [hπ p hp, hpx])
    (by
      intro y₁ hy₁ y₂ hy₂
      simp only [S, mem_sdiff, mem_univ, List.mem_toFinset, true_and] at hy₁ hy₂
      apply prob_eq_of_equiv (Equiv.mulLeft (Equiv.swap y₁ y₂))
      intro π
      simp only [Agrees, Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply]
      have key : ∀ p ∈ ρ, p.2 ≠ y₁ ∧ p.2 ≠ y₂ := fun p hp =>
        ⟨fun h => hy₁ (List.mem_map.2 ⟨p, hp, h⟩), fun h => hy₂ (List.mem_map.2 ⟨p, hp, h⟩)⟩
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, by simp [h2]⟩
        rw [h1 p hp, Equiv.swap_apply_of_ne_of_ne (key p hp).1 (key p hp).2]
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, ?_⟩
        · have := h1 p hp
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (key p hp).1 (key p hp).2]
            at this
          exact this
        · rw [Equiv.swap_apply_eq_iff] at h2; simpa using h2) y
    (by simp [S, hy])
  rw [hScard] at h
  rw [← h]
  congr 1
  apply prob_congr; intro π
  simp [Agrees, and_comm]

/-- An injective list of pairs is matched by a uniform permutation with probability
`∏_{i<m} 1/(|β| - i)`. -/
lemma prob_perm_agrees (ρ : List (β × β)) (h1 : (ρ.map Prod.fst).Nodup)
    (h2 : (ρ.map Prod.snd).Nodup) :
    prob (fun π : Equiv.Perm β => Agrees π ρ)
      = ∏ i ∈ range ρ.length, ((Fintype.card β : ℝ) - i)⁻¹ := by
  classical
  induction ρ with
  | nil => simp [Agrees, prob_def]
  | cons p ρ ih =>
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    have := prob_perm_cons ρ p.1 h1.1 p.2 h2.1
    rw [ih h1.2 h2.2, List.toFinset_card_of_nodup h2.2, List.length_map] at this
    have hlt : ρ.length < Fintype.card β := by
      have := (p.2 :: ρ.map Prod.snd).toFinset.card_le_univ
      rw [List.toFinset_card_of_nodup (List.nodup_cons.2 h2)] at this
      simpa using this
    rw [List.length_cons, prod_range_succ]
    have hpos : (0 : ℝ) < ((Fintype.card β - ρ.length : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hlt
    rw [← this, Nat.cast_sub hlt.le] at *
    field_simp

end Perm

end LubyRackoff


namespace LubyRackoff

open Finset

namespace OComp
variable {X Y α : Type}

/-- Run with oracle `O` after history `h`, `c` makes a query whose answer is bad. -/
def BadIn (bad : List (X × Y) → X → Y → Prop) (O : X → Y) : List (X × Y) → OComp X Y α → Prop
  | _, ret _ => False
  | h, query x k => bad h x (O x) ∨ BadIn bad O (h ++ [(x, O x)]) (k (O x))

end OComp

section
variable {Ω : Type*} [Fintype Ω]

/-- Indicator of an event, as a real. -/
noncomputable def ind (P : Ω → Prop) (ω : Ω) : ℝ := by
  classical exact if P ω then 1 else 0

lemma ind_nonneg (P : Ω → Prop) (ω : Ω) : 0 ≤ ind P ω := by
  unfold ind; split_ifs <;> norm_num

lemma prob_eq_sum_ind (P : Ω → Prop) : prob P = (∑ ω, ind P ω) / Fintype.card Ω := by
  classical
  rw [prob_def]; congr 1
  simp [ind, sum_boole]

lemma ind_le_of_imp {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) (ω : Ω) : ind P ω ≤ ind Q ω := by
  unfold ind; by_cases hp : P ω
  · simp [hp, h ω hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num

lemma ind_or_le (P Q : Ω → Prop) (ω : Ω) :
    ind (fun ω => P ω ∨ Q ω) ω ≤ ind P ω + ind Q ω := by
  unfold ind; by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq]

lemma prob_le_of_sum_ind {P : Ω → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ ω, ind P ω ≤ c * Fintype.card Ω) : prob P ≤ c := by
  rw [prob_eq_sum_ind]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · simp only [h0, Nat.cast_zero, div_zero]; exact hc
  · rw [div_le_iff₀ (by exact_mod_cast h0)]; exact h

end

/-- Sum of `δ j` over `j ∈ [a, a + l)`. -/
noncomputable def segSum (δ : ℕ → ℝ) (a l : ℕ) : ℝ := ∑ j ∈ Ico a (a + l), δ j

lemma segSum_succ (δ : ℕ → ℝ) (a l : ℕ) : segSum δ a (l + 1) = δ a + segSum δ (a + 1) l := by
  unfold segSum
  rw [show a + (l + 1) = (a + 1) + l by omega, sum_eq_sum_Ico_succ_bot (by omega)]

lemma segSum_mono (δ : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j) (a : ℕ) {l l' : ℕ} (h : l ≤ l') :
    segSum δ a l ≤ segSum δ a l' :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega)) (fun j _ _ => hδ j)

/-- Adaptive union bound: if, after any history `h`, the next answer is bad with
probability at most `δ |h|` (relative to the history), the run hits a bad answer with
probability at most the sum of `δ j` over the queries made. -/
lemma sum_ind_badIn {X Y Ω : Type} [Fintype Y] [Fintype Ω] (O : Ω → X → Y)
    (bad : List (X × Y) → X → Y → Prop) (δ : ℕ → ℝ)
    (hδ : ∀ (h : List (X × Y)) (x : X),
      ∑ ω, ind (fun ω => Agrees (O ω) h ∧ bad h x (O ω x)) ω
        ≤ δ h.length * ∑ ω, ind (fun ω => Agrees (O ω) h) ω) :
    ∀ (c : OComp X Y Bool) (h : List (X × Y)),
      ∑ ω, ind (fun ω => Agrees (O ω) h ∧ OComp.BadIn bad (O ω) h c) ω
        ≤ ∑ ω, ind (fun ω => Agrees (O ω) h) ω
            * segSum δ h.length ((c.transcript (O ω)).length) := by
  classical
  intro c
  induction c with
  | ret a =>
    intro h
    simp [OComp.BadIn, OComp.transcript, segSum, ind]
  | query x k ih =>
    intro h
    have split1 : ∀ ω, ind (fun ω => Agrees (O ω) h ∧ OComp.BadIn bad (O ω) h (OComp.query x k)) ω
        ≤ ind (fun ω => Agrees (O ω) h ∧ bad h x (O ω x)) ω
          + ind (fun ω => Agrees (O ω) (h ++ [(x, O ω x)]) ∧
              OComp.BadIn bad (O ω) (h ++ [(x, O ω x)]) (k (O ω x))) ω := by
      intro ω
      refine le_trans (ind_le_of_imp (Q := fun ω => (Agrees (O ω) h ∧ bad h x (O ω x)) ∨
        (Agrees (O ω) (h ++ [(x, O ω x)]) ∧
          OComp.BadIn bad (O ω) (h ++ [(x, O ω x)]) (k (O ω x)))) ?_ ω) (ind_or_le _ _ ω)
      intro ω ⟨hA, hB⟩
      simp only [OComp.BadIn] at hB
      rcases hB with hB | hB
      · exact Or.inl ⟨hA, hB⟩
      · refine Or.inr ⟨?_, hB⟩
        intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hA p hp
        · rfl
    -- regroup the second sum by the answer `a = O ω x`
    have regroup : ∀ F : Y → Ω → ℝ,
        ∑ ω, F (O ω x) ω = ∑ a, ∑ ω, (if O ω x = a then F a ω else 0) := by
      intro F
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [sum_ite_eq]; simp
    have hA_iff : ∀ (a : Y) (ω : Ω), (O ω x = a ∧ Agrees (O ω) h) ↔
        Agrees (O ω) (h ++ [(x, a)]) := by
      intro a ω
      simp only [Agrees, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨rfl, hA⟩ p (hp | rfl)
        · exact hA p hp
        · rfl
      · intro hA
        exact ⟨hA (x, a) (Or.inr rfl), fun p hp => hA p (Or.inl hp)⟩
    have step2 : ∑ ω, ind (fun ω => Agrees (O ω) (h ++ [(x, O ω x)]) ∧
          OComp.BadIn bad (O ω) (h ++ [(x, O ω x)]) (k (O ω x))) ω
        ≤ ∑ ω, ind (fun ω => Agrees (O ω) h) ω
            * segSum δ (h.length + 1) (((k (O ω x)).transcript (O ω)).length) := by
      have r1 := regroup (fun a ω => ind (fun ω => Agrees (O ω) (h ++ [(x, a)]) ∧
          OComp.BadIn bad (O ω) (h ++ [(x, a)]) (k a)) ω)
      have r2 := regroup (fun a ω => ind (fun ω => Agrees (O ω) h) ω
            * segSum δ (h.length + 1) (((k a).transcript (O ω)).length))
      refine le_of_eq_of_le r1 (le_of_le_of_eq ?_ r2.symm)
      refine sum_le_sum fun a _ => ?_
      have e1 : ∀ ω, (if O ω x = a then ind (fun ω => Agrees (O ω) (h ++ [(x, a)]) ∧
          OComp.BadIn bad (O ω) (h ++ [(x, a)]) (k a)) ω else 0)
          = ind (fun ω => Agrees (O ω) (h ++ [(x, a)]) ∧
              OComp.BadIn bad (O ω) (h ++ [(x, a)]) (k a)) ω := by
        intro ω
        split_ifs with hx
        · rfl
        · unfold ind
          rw [if_neg]
          rintro ⟨hA, _⟩
          exact hx ((hA_iff a ω).2 hA).1
      have e2 : ∀ ω, (if O ω x = a then ind (fun ω => Agrees (O ω) h) ω
            * segSum δ (h.length + 1) (((k a).transcript (O ω)).length) else 0)
          = ind (fun ω => Agrees (O ω) (h ++ [(x, a)])) ω
            * segSum δ (h.length + 1) (((k a).transcript (O ω)).length) := by
        intro ω
        unfold ind
        by_cases hx : O ω x = a
        · by_cases hA : Agrees (O ω) h
          · have := (hA_iff a ω).1 ⟨hx, hA⟩
            simp [hx, hA, this]
          · have : ¬ Agrees (O ω) (h ++ [(x, a)]) := fun h' => hA ((hA_iff a ω).2 h').2
            simp [hx, hA, this]
        · have : ¬ Agrees (O ω) (h ++ [(x, a)]) := fun h' => hx ((hA_iff a ω).2 h').1
          simp [hx, this]
      simp_rw [e1, e2]
      have := ih a (h ++ [(x, a)])
      simpa using this
    calc _ ≤ ∑ ω, (ind (fun ω => Agrees (O ω) h ∧ bad h x (O ω x)) ω
          + ind (fun ω => Agrees (O ω) (h ++ [(x, O ω x)]) ∧
              OComp.BadIn bad (O ω) (h ++ [(x, O ω x)]) (k (O ω x))) ω) := sum_le_sum fun ω _ => split1 ω
      _ ≤ δ h.length * ∑ ω, ind (fun ω => Agrees (O ω) h) ω
          + ∑ ω, ind (fun ω => Agrees (O ω) h) ω
            * segSum δ (h.length + 1) (((k (O ω x)).transcript (O ω)).length) := by
          rw [sum_add_distrib]; exact add_le_add (hδ h x) step2
      _ = _ := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun ω _ => ?_
          simp only [OComp.transcript, List.length_cons, segSum_succ]
          ring

/-- Probability form of the adaptive union bound for a query-bounded algorithm. -/
lemma prob_badIn_le {X Y Ω : Type} [Fintype Y] [Fintype Ω] (O : Ω → X → Y)
    (bad : List (X × Y) → X → Y → Prop) (δ : ℕ → ℝ) (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : ∀ (h : List (X × Y)) (x : X),
      ∑ ω, ind (fun ω => Agrees (O ω) h ∧ bad h x (O ω x)) ω
        ≤ δ h.length * ∑ ω, ind (fun ω => Agrees (O ω) h) ω)
    (c : OComp X Y Bool) (q : ℕ) (hq : c.QueryBounded q) :
    prob (fun ω => OComp.BadIn bad (O ω) [] c) ≤ ∑ j ∈ range q, δ j := by
  have := sum_ind_badIn O bad δ hδ c []
  apply prob_le_of_sum_ind (sum_nonneg fun j _ => hδ0 j)
  have hS : ∀ ω, segSum δ 0 ((c.transcript (O ω)).length) ≤ ∑ j ∈ range q, δ j := by
    intro ω
    have := segSum_mono δ hδ0 0 (hq (O ω))
    simpa [segSum] using this
  calc ∑ ω, ind (fun ω => OComp.BadIn bad (O ω) [] c) ω
      = ∑ ω, ind (fun ω => Agrees (O ω) [] ∧ OComp.BadIn bad (O ω) [] c) ω := by
        refine sum_congr rfl fun ω _ => ?_
        unfold ind; congr 1; apply propext; simp [Agrees]
    _ ≤ ∑ ω, ind (fun ω => Agrees (O ω) []) ω * segSum δ 0 ((c.transcript (O ω)).length) := this
    _ ≤ ∑ ω, (∑ j ∈ range q, δ j) := by
        refine sum_le_sum fun ω _ => ?_
        have h1 : ind (fun ω => Agrees (O ω) []) ω = 1 := by simp [ind, Agrees]
        rw [h1, one_mul]; exact hS ω
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

end LubyRackoff


namespace LubyRackoff

open Finset

section Transfer
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

lemma prob_transfer (e : Ω ≃ Ω') (P : Ω → Prop) : prob P = prob (fun ω' => P (e.symm ω')) := by
  classical
  rw [prob_def, prob_def, Fintype.card_congr e]
  congr 2
  refine card_bij (fun ω _ => e ω) (by intro ω hω; simpa using hω)
    (by intro a _ b _ h; exact e.injective h) ?_
  intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

lemma sum_ind_prod {A B : Type*} [Fintype A] [Fintype B] (P : A → Prop) (Q : A → B → Prop) :
    ∑ x : A × B, ind (fun x => P x.1 ∧ Q x.1 x.2) x
      = ∑ a, ind P a * ∑ b, ind (Q a) b := by
  classical
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold ind; by_cases hp : P a <;> by_cases hq : Q a b <;> simp [hp, hq]

lemma prob_prod_indep {A B : Type*} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    prob (fun x : A × B => P x.1 ∧ Q x.2) = prob P * prob Q := by
  classical
  rw [prob_eq_sum_ind, prob_eq_sum_ind, prob_eq_sum_ind,
    sum_ind_prod P (fun _ => Q), Fintype.card_prod, ← sum_mul]
  push_cast
  rw [div_mul_div_comm]

end Transfer

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

local notation "N" => (Fintype.card G : ℝ)

lemma N_pos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos

/-- Two distinct points of a uniform function differ by a given amount with probability `1/N`. -/
lemma prob_fun_shift (a b c : G) (hab : a ≠ b) :
    prob (fun f : G → G => f a = f b + c) = N⁻¹ := by
  classical
  rw [prob_eq_sum (fun f : G → G => f a = f b + c) (fun f => f b) univ (by simp)]
  have : ∀ y : G, prob (fun f : G → G => f a = f b + c ∧ f b = y)
      = prob (fun f : G → G => Agrees f [(a, y + c), (b, y)]) := by
    intro y; apply prob_congr; intro f
    simp only [Agrees, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2], h2⟩
  simp_rw [this]
  rw [sum_congr rfl fun y _ => prob_fun_agrees [(a, y + c), (b, y)] (by simp [hab])]
  simp only [List.length_cons, List.length_nil]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have := N_pos (G := G)
  rw [show (0 + 1 + 1 : ℕ) = 2 by rfl]
  field_simp

/-- Collisions of `p ↦ p.1 + f p.2` over distinct points. -/
lemma prob_collide (l : List (G × G)) (hl : l.Nodup) :
    prob (fun f : G → G => ¬ (l.map (fun p => p.1 + f p.2)).Nodup)
      ≤ (l.length : ℝ) * (l.length - 1) / (2 * N) := by
  classical
  induction l with
  | nil => simp [prob_def]
  | cons p l ih =>
    rw [List.nodup_cons] at hl
    have hN := N_pos (G := G)
    calc prob (fun f : G → G => ¬ ((p :: l).map (fun p => p.1 + f p.2)).Nodup)
        ≤ prob (fun f : G → G => (∃ r ∈ l.toFinset, p.1 + f p.2 = r.1 + f r.2)
            ∨ ¬ (l.map (fun p => p.1 + f p.2)).Nodup) := by
          apply prob_mono; intro f hf
          simp only [List.map_cons, List.nodup_cons, not_and_or, not_not, List.mem_map] at hf
          rcases hf with ⟨r, hr, he⟩ | hf
          · exact Or.inl ⟨r, List.mem_toFinset.2 hr, he.symm⟩
          · exact Or.inr hf
      _ ≤ prob (fun f : G → G => ∃ r ∈ l.toFinset, p.1 + f p.2 = r.1 + f r.2)
          + prob (fun f : G → G => ¬ (l.map (fun p => p.1 + f p.2)).Nodup) := by
          have := prob_exists_le ({true, false} : Finset Bool)
            (fun b (f : G → G) => if b then (∃ r ∈ l.toFinset, p.1 + f p.2 = r.1 + f r.2)
              else ¬ (l.map (fun p => p.1 + f p.2)).Nodup)
          simp only [mem_insert, mem_singleton, Bool.true_eq_false, not_false_eq_true,
            sum_insert, sum_singleton, if_true, Bool.false_eq_true, if_false] at this
          refine le_trans (prob_mono ?_) this
          intro f hf
          rcases hf with hf | hf
          · exact ⟨true, by simp, by simpa using hf⟩
          · exact ⟨false, by simp, by simpa using hf⟩
      _ ≤ (l.length : ℝ) * N⁻¹ + (l.length : ℝ) * (l.length - 1) / (2 * N) := by
          refine add_le_add ?_ (ih hl.2)
          refine le_trans (prob_exists_le _ _) ?_
          rw [← List.toFinset_card_of_nodup hl.2]
          rw [← nsmul_eq_mul]
          rw [← sum_const]
          refine sum_le_sum fun r hr => ?_
          have hr' : r ∈ l := List.mem_toFinset.1 hr
          have hne : p ≠ r := fun h => hl.1 (h ▸ hr')
          by_cases hR : p.2 = r.2
          · have hL : p.1 ≠ r.1 := fun h => hne (Prod.ext h hR)
            have : prob (fun f : G → G => p.1 + f p.2 = r.1 + f r.2) = 0 := by
              rw [prob_def]
              have : univ.filter (fun f : G → G => p.1 + f p.2 = r.1 + f r.2) = ∅ := by
                ext f; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
                rw [hR]; intro h; exact hL (add_right_cancel h)
              simp [this]
            rw [this]; positivity
          · rw [show (fun f : G → G => p.1 + f p.2 = r.1 + f r.2)
                = (fun f : G → G => f p.2 = f r.2 + (r.1 - p.1)) by
                funext f; apply propext; constructor
                · intro h
                  calc f p.2 = (p.1 + f p.2) - p.1 := by abel
                    _ = (r.1 + f r.2) - p.1 := by rw [h]
                    _ = f r.2 + (r.1 - p.1) := by abel
                · intro h
                  rw [h]; abel]
            rw [prob_fun_shift _ _ _ hR]
      _ = ((p :: l).length : ℝ) * ((p :: l).length - 1) / (2 * N) := by
          simp only [List.length_cons]; push_cast; field_simp; ring

end LubyRackoff

namespace LubyRackoff

open Finset

section Cond
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

lemma sum_ind_eq_prob_mul (P : B → Prop) : ∑ b, ind P b = prob P * Fintype.card B := by
  rw [prob_eq_sum_ind]
  rcases Nat.eq_zero_or_pos (Fintype.card B) with h0 | h0
  · have : IsEmpty B := Fintype.card_eq_zero_iff.1 h0
    simp
  · field_simp

lemma prob_cond [Nonempty B] (P : A → Prop) (Q : A → B → Prop) (u : ℝ) (hu : ∀ a, P a → prob (Q a) = u) :
    prob (fun x : A × B => P x.1 ∧ Q x.1 x.2) = prob P * u := by
  classical
  rw [prob_eq_sum_ind, sum_ind_prod, prob_eq_sum_ind, Fintype.card_prod]
  have : ∀ a, ind P a * ∑ b, ind (Q a) b = ind P a * (u * Fintype.card B) := by
    intro a
    unfold ind; by_cases hp : P a
    · simp only [hp, if_true, one_mul]
      rw [← hu a hp, ← sum_ind_eq_prob_mul]; rfl
    · simp [hp]
  simp_rw [this]
  rw [← sum_mul]
  have h0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
end Cond

end LubyRackoff


namespace LubyRackoff

open Finset

namespace OComp
variable {X Y X' Y' α β : Type}

lemma eval_bind (c : OComp X Y α) (k : α → OComp X Y β) (O : X → Y) :
    (bind c k).eval O = (k (c.eval O)).eval O := by
  induction c with
  | ret a => rfl
  | query x c ih => exact ih (O x)

lemma length_bind (c : OComp X Y α) (k : α → OComp X Y β) (O : X → Y) :
    ((bind c k).transcript O).length
      = (c.transcript O).length + ((k (c.eval O)).transcript O).length := by
  induction c with
  | ret a => simp [bind, transcript, eval]
  | query x c ih =>
    simp only [bind, transcript, List.length_cons, eval]
    rw [ih]; omega

lemma eval_simulate (h : X' → OComp X Y Y') (D : OComp X' Y' α) (O : X → Y) :
    (simulate h D).eval O = D.eval (fun x' => (h x').eval O) := by
  induction D with
  | ret a => rfl
  | query x' c ih =>
    simp only [simulate, eval]
    rw [eval_bind]; exact ih _

lemma length_simulate (h : X' → OComp X Y Y') (hh : ∀ x' O, ((h x').transcript O).length ≤ 1)
    (D : OComp X' Y' α) (O : X → Y) :
    ((simulate h D).transcript O).length ≤ (D.transcript (fun x' => (h x').eval O)).length := by
  induction D with
  | ret a => simp [simulate, transcript]
  | query x' c ih =>
    simp only [simulate, transcript, List.length_cons]
    rw [length_bind]
    have := hh x' O
    have := ih ((h x').eval O)
    omega

lemma queryBounded_simulate (h : X' → OComp X Y Y') (hh : ∀ x' O, ((h x').transcript O).length ≤ 1)
    (D : OComp X' Y' α) (q : ℕ) (hq : D.QueryBounded q) : (simulate h D).QueryBounded q :=
  fun O => (length_simulate h hh D O).trans (hq _)

lemma eval_steps {ι : Type} (op : ι → α → OComp X Y α) (O : X → Y) :
    ∀ (l : List ι) (c : OComp X Y α),
      (steps op l c).eval O = l.foldl (fun y j => (op j y).eval O) (c.eval O) := by
  intro l
  induction l with
  | nil => intro c; rfl
  | cons j l ih =>
    intro c
    simp only [steps, List.foldl_cons] at ih ⊢
    rw [ih, eval_bind]

lemma length_steps {ι : Type} (op : ι → α → OComp X Y α) (b : ι → ℕ)
    (hb : ∀ j y O, ((op j y).transcript O).length ≤ b j) (O : X → Y) :
    ∀ (l : List ι) (c : OComp X Y α),
      ((steps op l c).transcript O).length ≤ (c.transcript O).length + (l.map b).sum := by
  intro l
  induction l with
  | nil => intro c; simp [steps]
  | cons j l ih =>
    intro c
    simp only [steps, List.foldl_cons, List.map_cons, List.sum_cons] at ih ⊢
    refine (ih _).trans ?_
    rw [length_bind]
    have := hb j (c.eval O) O
    omega

end OComp

variable {G : Type} [AddCommGroup G]

lemma foldl_trans_apply {β : Type} (l : List (Equiv.Perm β)) :
    ∀ (e : Equiv.Perm β) (x : β),
      (l.foldl (fun acc r => acc.trans r) e) x = l.foldl (fun y r => r y) (e x) := by
  induction l with
  | nil => intro e x; rfl
  | cons r l ih => intro e x; simp only [List.foldl_cons]; rw [ih]; rfl

lemma foldl_trans_symm_apply {β : Type} (l : List (Equiv.Perm β)) :
    ∀ (e : Equiv.Perm β) (y : β),
      (l.foldl (fun acc r => acc.trans r) e).symm y = e.symm (l.foldr (fun r y => r.symm y) y) := by
  induction l with
  | nil => intro e y; rfl
  | cons r l ih => intro e y; simp only [List.foldl_cons, List.foldr_cons]; rw [ih]; rfl

lemma feistel_apply_eq {k : ℕ} (f : Fin k → G → G) (x : G × G) :
    feistel f x = (List.finRange k).foldl (fun y j => round (f j) y) x := by
  unfold feistel
  rw [foldl_trans_apply, List.ofFn_eq_map, List.foldl_map]; rfl

lemma feistel_symm_eq {k : ℕ} (f : Fin k → G → G) (y : G × G) :
    (feistel f).symm y
      = ((List.finRange k).reverse).foldl (fun y j => (round (f j)).symm y) y := by
  unfold feistel
  rw [foldl_trans_symm_apply, List.ofFn_eq_map, List.foldr_map, List.foldr_eq_foldl_reverse]; rfl

/-- Forward round `j`, with round `i` asked to the oracle. -/
lemma eval_fwdSim {k : ℕ} (g : Fin k → G → G) (i : Fin k) (O : G → G) (x : G × G) :
    (fwdSim g i x).eval O = feistel (Function.update g i O) x := by
  unfold fwdSim
  rw [OComp.eval_steps, feistel_apply_eq]
  congr 1
  funext y j
  unfold fwdOp
  by_cases hj : j = i
  · subst hj; simp [OComp.eval, round]
  · simp [hj, OComp.eval, Function.update_of_ne hj]

lemma eval_invSim {k : ℕ} (g : Fin k → G → G) (i : Fin k) (O : G → G) (y : G × G) :
    (invSim g i y).eval O = (feistel (Function.update g i O)).symm y := by
  unfold invSim
  rw [OComp.eval_steps, feistel_symm_eq]
  congr 1
  funext y j
  unfold invOp
  by_cases hj : j = i
  · subst hj; simp [OComp.eval, round]
  · simp [hj, OComp.eval, Function.update_of_ne hj]

lemma sum_ite_finRange {k : ℕ} (i : Fin k) (l : List (Fin k)) (hl : l.Nodup) :
    (l.map (fun j => if j = i then 1 else 0)).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = i
    · subst ha
      have : (l.map (fun j => if j = a then 1 else 0)).sum = 0 := by
        rw [List.sum_eq_zero]
        intro n hn
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hn
        have : j ≠ a := fun h => hl.1 (h ▸ hj)
        simp [this]
      simp [this]
    · simpa [ha] using ih hl.2

lemma length_fwdSim {k : ℕ} (g : Fin k → G → G) (i : Fin k) (x : G × G) (O : G → G) :
    ((fwdSim g i x).transcript O).length ≤ 1 := by
  unfold fwdSim
  refine (OComp.length_steps _ (fun j => if j = i then 1 else 0) ?_ O _ _).trans ?_
  · intro j y O
    unfold fwdOp
    by_cases hj : j = i <;> simp [hj, OComp.transcript]
  · simpa [OComp.transcript] using sum_ite_finRange i _ (List.nodup_finRange k)

lemma length_invSim {k : ℕ} (g : Fin k → G → G) (i : Fin k) (y : G × G) (O : G → G) :
    ((invSim g i y).transcript O).length ≤ 1 := by
  unfold invSim
  refine (OComp.length_steps _ (fun j => if j = i then 1 else 0) ?_ O _ _).trans ?_
  · intro j y O
    unfold invOp
    by_cases hj : j = i <;> simp [hj, OComp.transcript]
  · simpa [OComp.transcript] using
      sum_ite_finRange i _ (List.nodup_reverse.2 (List.nodup_finRange k))

end LubyRackoff


namespace LubyRackoff

open Finset

/-- Resampling one coordinate: averaging `H ω (get ω)` equals averaging over a fresh value. -/
lemma resample {Ω A : Type} [Fintype Ω] [Fintype A] (get : Ω → A) (set : Ω → A → Ω)
    (hgs : ∀ ω a, get (set ω a) = a) (hsg : ∀ ω a, set (set ω a) (get ω) = ω)
    (H : Ω → A → ℝ) (hH : ∀ ω a b, H (set ω a) b = H ω b) :
    (Fintype.card A : ℝ) * ∑ ω, H ω (get ω) = ∑ ω, ∑ a, H ω a := by
  let e : Ω × A ≃ Ω × A :=
    { toFun := fun x => (set x.1 x.2, get x.1)
      invFun := fun x => (set x.1 x.2, get x.1)
      left_inv := fun x => by simp [hgs, hsg]
      right_inv := fun x => by simp [hgs, hsg] }
  have h1 : ∑ ω, ∑ a, H ω a = ∑ x : Ω × A, H (e x).1 (get (e x).1) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_congr _ _ fun x => ?_
    simp only [e, Equiv.coe_fn_mk, hgs, hH]
  rw [h1, Equiv.sum_comp e (fun x => H x.1 (get x.1)), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [mul_sum]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

section Hybrid
variable {K : Type} [Fintype K] [Nonempty K] (F : K → G → G) {Q : Type}
  (acc : Equiv.Perm (G × G) → Q → G × G) (k : ℕ)
  (sim : (Fin k → G → G) → Fin k → Q → OComp G G (G × G))

/-- The `i`-th hybrid: rounds `j < i` random, rounds `j ≥ i` keyed. -/
def hyb (i : ℕ) (ω : (Fin k → K) × (Fin k → G → G)) : Fin k → G → G :=
  fun j => if (j : ℕ) < i then ω.2 j else F (ω.1 j)

/-- Acceptance probability of `D` in the `i`-th hybrid. -/
noncomputable def pH (D : Dist Q (G × G)) (i : ℕ) : ℝ :=
  prob (fun ω : (Fin k → K) × (Fin k → G → G) => D.eval (acc (feistel (hyb F k i ω))) = true)

variable (hsim : ∀ g i O x, (sim g i x).eval O = acc (feistel (Function.update g i O)) x)
  (hlen : ∀ g i x O, ((sim g i x).transcript O).length ≤ 1)
include hsim hlen

lemma hybrid_step (D : Dist Q (G × G)) (q : ℕ) (hq : D.QueryBounded q) (i : Fin k) :
    ∃ B : Dist G G, B.QueryBounded q ∧
      |pH F acc k D i - pH F acc k D (i + 1)| ≤ prfAdv F B := by
  classical
  set Ω := (Fin k → K) × (Fin k → G → G)
  -- the other rounds, with round `i` blanked
  obtain ⟨g, hg⟩ : ∃ g : Ω → Fin k → G → G,
      g = fun ω => Function.update (hyb F k i ω) i (fun _ => 0) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Ω → Dist G G, B = fun ω => OComp.simulate (sim (g ω) i) D :=
    ⟨_, rfl⟩
  have hB : ∀ ω O, (B ω).eval O = D.eval (acc (feistel (Function.update (g ω) i O))) := by
    intro ω O
    simp only [hBdef, OComp.eval_simulate]
    congr 1; funext x; exact hsim _ _ _ _
  have hBq : ∀ ω, (B ω).QueryBounded q := fun ω => by
    rw [hBdef]; exact OComp.queryBounded_simulate _ (fun x O => hlen _ _ _ _) D q hq
  have hi : ∀ ω, hyb F k i ω = Function.update (g ω) i (F (ω.1 i)) := by
    intro ω; funext j
    by_cases hj : j = i
    · subst hj; simp [hyb, hg]
    · simp [hg, Function.update_of_ne hj]
  have hi1 : ∀ ω, hyb F k (i + 1) ω = Function.update (g ω) i (ω.2 i) := by
    intro ω; funext j
    by_cases hj : j = i
    · subst hj; simp [hyb]
    · have : ((j : ℕ) < i + 1 ↔ (j : ℕ) < i) := by
        have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
        omega
      simp [hg, hyb, Function.update_of_ne hj, this]
  -- invariance of `g` under resampling coordinate `i`
  have hgK : ∀ ω (κ : K), g (Function.update ω.1 i κ, ω.2) = g ω := by
    intro ω κ; funext j
    by_cases hj : j = i
    · subst hj; simp [hg]
    · simp [hg, hyb, Function.update_of_ne hj]
  have hgF : ∀ ω (f : G → G), g (ω.1, Function.update ω.2 i f) = g ω := by
    intro ω f; funext j
    by_cases hj : j = i
    · subst hj; simp [hg]
    · simp [hg, hyb, Function.update_of_ne hj]
  -- Φ ω = advantage of `B ω`
  let a : Ω → ℝ := fun ω => prob (fun κ : K => (B ω).eval (F κ) = true)
  let b : Ω → ℝ := fun ω => prob (fun f : G → G => (B ω).eval f = true)
  have hcardΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card (G → G) := by exact_mod_cast Fintype.card_pos
  have hpa : pH F acc k D i = (∑ ω, a ω) / Fintype.card Ω := by
    unfold pH
    rw [prob_eq_sum_ind]
    congr 1
    have := resample (Ω := Ω) (A := K) (fun ω => ω.1 i) (fun ω κ => (Function.update ω.1 i κ, ω.2))
      (by intro ω κ; simp) (by intro ω κ; simp)
      (fun ω κ => ind (fun _ : Unit => (B ω).eval (F κ) = true) ())
      (by
        intro ω κ c
        have : B (Function.update ω.1 i κ, ω.2) = B ω := by simp only [hBdef, hgK]
        rw [this])
    have e1 : ∀ ω, ind (fun ω : Ω => D.eval (acc (feistel (hyb F k i ω))) = true) ω
        = ind (fun _ : Unit => (B ω).eval (F (ω.1 i)) = true) () := by
      intro ω; unfold ind; rw [hB, ← hi]
    have e2 : ∀ ω, a ω = (∑ κ, ind (fun _ : Unit => (B ω).eval (F κ) = true) ()) / Fintype.card K := by
      intro ω
      rw [show a ω = prob (fun κ : K => (B ω).eval (F κ) = true) from rfl, prob_eq_sum_ind]; rfl
    rw [sum_congr rfl (fun ω _ => e1 ω), sum_congr rfl (fun ω _ => e2 ω), ← sum_div, ← this]
    field_simp
  have hpb : pH F acc k D (i + 1) = (∑ ω, b ω) / Fintype.card Ω := by
    unfold pH
    rw [prob_eq_sum_ind]
    congr 1
    have := resample (Ω := Ω) (A := G → G) (fun ω => ω.2 i) (fun ω f => (ω.1, Function.update ω.2 i f))
      (by intro ω f; simp) (by intro ω f; simp)
      (fun ω f => ind (fun _ : Unit => (B ω).eval f = true) ())
      (by
        intro ω f c
        have : B (ω.1, Function.update ω.2 i f) = B ω := by simp only [hBdef, hgF]
        rw [this])
    have e1 : ∀ ω, ind (fun ω : Ω => D.eval (acc (feistel (hyb F k (↑i + 1) ω))) = true) ω
        = ind (fun _ : Unit => (B ω).eval (ω.2 i) = true) () := by
      intro ω; unfold ind; rw [hB, ← hi1]
    have e2 : ∀ ω, b ω = (∑ f, ind (fun _ : Unit => (B ω).eval f = true) ()) / Fintype.card (G → G) := by
      intro ω
      rw [show b ω = prob (fun f : G → G => (B ω).eval f = true) from rfl, prob_eq_sum_ind]; rfl
    rw [sum_congr rfl (fun ω _ => e1 ω), sum_congr rfl (fun ω _ => e2 ω), ← sum_div, ← this]
    field_simp
  obtain ⟨ω0, -, hmax⟩ := Finset.exists_max_image (univ : Finset Ω) (fun ω => |a ω - b ω|)
    univ_nonempty
  refine ⟨B ω0, hBq ω0, ?_⟩
  rw [hpa, hpb, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hcardΩ,
    div_le_iff₀ hcardΩ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ ω, |a ω - b ω| ≤ ∑ _ω : Ω, |a ω0 - b ω0| := sum_le_sum fun ω _ => hmax ω (mem_univ ω)
    _ = |a ω0 - b ω0| * Fintype.card Ω := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = _ := by simp only [a, b, prfAdv, adv]

lemma hybrid_total (D : Dist Q (G × G)) (q : ℕ) (hq : D.QueryBounded q) :
    ∃ B : Dist G G, B.QueryBounded q ∧
      |pH F acc k D 0 - pH F acc k D k| ≤ k * prfAdv F B := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨OComp.ret true, fun O => by simp [OComp.transcript], by simp⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  choose B hBq hB using hybrid_step F acc k sim hsim hlen D q hq
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin k))
    (fun i => prfAdv F (B i)) univ_nonempty
  refine ⟨B i0, hBq i0, ?_⟩
  have tele : ∀ n ≤ k, |pH F acc k D 0 - pH F acc k D n| ≤ n * prfAdv F (B i0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hB ⟨n, by omega⟩
      have h3 := hmax ⟨n, by omega⟩ (mem_univ _)
      simp only at h2 h3
      calc |pH F acc k D 0 - pH F acc k D (n + 1)|
          ≤ |pH F acc k D 0 - pH F acc k D n| + |pH F acc k D n - pH F acc k D (n + 1)| :=
            abs_sub_le _ _ _
        _ ≤ n * prfAdv F (B i0) + prfAdv F (B i0) := add_le_add h1 (h2.trans h3)
        _ = (n + 1 : ℕ) * prfAdv F (B i0) := by push_cast; ring
  exact tele k le_rfl

lemma pH_zero (D : Dist Q (G × G)) :
    pH F acc k D 0 = prob (fun κ : Fin k → K => D.eval (acc (feistel fun j => F (κ j))) = true) := by
  classical
  unfold pH
  have := prob_prod_indep (fun κ : Fin k → K => D.eval (acc (feistel fun j => F (κ j))) = true)
    (fun _ : Fin k → G → G => True)
  have h1 : prob (fun _ : Fin k → G → G => True) = 1 := by rw [prob_def]; simp
  rw [h1, mul_one] at this
  rw [← this]
  apply prob_congr; intro ω
  have : hyb F k 0 ω = fun j => F (ω.1 j) := by funext j; simp [hyb]
  simp [this]

lemma pH_k (D : Dist Q (G × G)) :
    pH F acc k D k = prob (fun f : Fin k → G → G => D.eval (acc (feistel f)) = true) := by
  classical
  unfold pH
  have := prob_prod_indep (fun _ : Fin k → K => True)
    (fun f : Fin k → G → G => D.eval (acc (feistel f)) = true)
  have h1 : prob (fun _ : Fin k → K => True) = 1 := by rw [prob_def]; simp
  rw [h1, one_mul] at this
  rw [← this]
  apply prob_congr; intro ω
  have : hyb F k k ω = ω.2 := by funext j; simp [hyb]
  simp [this]

end Hybrid

end LubyRackoff


namespace LubyRackoff

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem main_proof {K : Type} [Fintype K] [Nonempty K] (F : K → G → G) (q : ℕ) :
    (∀ D : Dist (G × G) (G × G), D.QueryBounded q →
      ∃ B : Dist G G, B.QueryBounded q ∧
        prpAdvF F 3 D ≤ 3 * prfAdv F B + (q : ℝ) * (q - 1) / Fintype.card G
          + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2)) ∧
    (∀ D : Dist ((G × G) ⊕ (G × G)) (G × G), D.QueryBounded q →
      ∃ B : Dist G G, B.QueryBounded q ∧
        sprpAdvF F 4 D ≤ 4 * prfAdv F B + (q : ℝ) * (q - 1) / Fintype.card G
          + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2)) := by
  constructor
  · intro D hq
    have hsim : ∀ (g : Fin 3 → G → G) i O x,
        (fwdSim g i x).eval O = fwd (feistel (Function.update g i O)) x :=
      fun g i O x => eval_fwdSim g i O x
    have hlen : ∀ (g : Fin 3 → G → G) i x O, ((fwdSim g i x).transcript O).length ≤ 1 :=
      fun g i x O => length_fwdSim g i x O
    obtain ⟨B, hB, hle⟩ := hybrid_total F fwd 3 fwdSim hsim hlen D q hq
    refine ⟨B, hB, ?_⟩
    have h3 := LubyRackoff.three_round D q hq
    unfold prpAdv adv at h3
    unfold prpAdvF adv
    rw [pH_zero F fwd 3 fwdSim hsim hlen, pH_k F fwd 3 fwdSim hsim hlen] at hle
    push_cast at hle
    have := abs_sub_le (prob fun κ : Fin 3 → K => (D.eval (fwd (feistel fun i => F (κ i)))) = true)
      (prob fun f : Fin 3 → G → G => (D.eval (fwd (feistel f))) = true)
      (prob fun π : Equiv.Perm (G × G) => (D.eval (fwd π)) = true)
    linarith
  · intro D hq
    let sim : (Fin 4 → G → G) → Fin 4 → (G × G) ⊕ (G × G) → OComp G G (G × G) :=
      fun g i => Sum.elim (fwdSim g i) (invSim g i)
    have hsim : ∀ g i O x, (sim g i x).eval O = both (feistel (Function.update g i O)) x := by
      intro g i O x
      rcases x with x | y
      · exact eval_fwdSim g i O x
      · exact eval_invSim g i O y
    have hlen : ∀ g i x O, ((sim g i x).transcript O).length ≤ 1 := by
      intro g i x O
      rcases x with x | y
      · exact length_fwdSim g i x O
      · exact length_invSim g i y O
    obtain ⟨B, hB, hle⟩ := hybrid_total F both 4 sim hsim hlen D q hq
    refine ⟨B, hB, ?_⟩
    have h4 := LubyRackoff.four_round D q hq
    unfold sprpAdv adv at h4
    unfold sprpAdvF adv
    rw [pH_zero F both 4 sim hsim hlen, pH_k F both 4 sim hsim hlen] at hle
    push_cast at hle
    have := abs_sub_le (prob fun κ : Fin 4 → K => (D.eval (both (feistel fun i => F (κ i)))) = true)
      (prob fun f : Fin 4 → G → G => (D.eval (both (feistel f))) = true)
      (prob fun π : Equiv.Perm (G × G) => (D.eval (both π)) = true)
    linarith

end LubyRackoff


namespace LubyRackoff

open Finset

lemma prob_prod_avg {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty Ω] [Nonempty A]
    (P : Ω → A → Prop) :
    prob (fun p : Ω × A => P p.1 p.2) = (∑ ω, prob (P ω)) / Fintype.card Ω := by
  classical
  have h := sum_ind_prod (fun _ : Ω => True) P
  have e : ∀ x : Ω × A, ind (fun x : Ω × A => P x.1 x.2) x
      = ind (fun x : Ω × A => True ∧ P x.1 x.2) x := by
    intro x; unfold ind; simp
  have h1 : ∀ ω, ind (fun _ : Ω => True) ω = 1 := by intro ω; unfold ind; simp
  rw [prob_eq_sum_ind, sum_congr rfl (fun x _ => e x), h]
  simp only [h1, one_mul, prob_eq_sum_ind]
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [← sum_div, Fintype.card_prod]
  push_cast
  field_simp

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

section Hybrid
variable {K : Type} [Fintype K] [Nonempty K] (F : K → G → G) {Q : Type}
  (acc : Equiv.Perm (G × G) → Q → G × G) (k : ℕ)
  (sim : (Fin k → G → G) → Fin k → Q → OComp G G (G × G))
variable (hsim : ∀ g i O x, (sim g i x).eval O = acc (feistel (Function.update g i O)) x)
  (hlen : ∀ g i x O, ((sim g i x).transcript O).length ≤ 1)
include hsim hlen

lemma hybrid_stepR (D : Dist Q (G × G)) (i : Fin k) :
    |pH F acc k D i - pH F acc k D (i + 1)|
      = prfAdvR F (fun ω => OComp.simulate (sim (Function.update (hyb F k i ω) i (fun _ => 0)) i) D) := by
  classical
  set Ω := (Fin k → K) × (Fin k → G → G)
  -- the other rounds, with round `i` blanked
  obtain ⟨g, hg⟩ : ∃ g : Ω → Fin k → G → G,
      g = fun ω => Function.update (hyb F k i ω) i (fun _ => 0) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Ω → Dist G G, B = fun ω => OComp.simulate (sim (g ω) i) D :=
    ⟨_, rfl⟩
  have hB : ∀ ω O, (B ω).eval O = D.eval (acc (feistel (Function.update (g ω) i O))) := by
    intro ω O
    simp only [hBdef, OComp.eval_simulate]
    congr 1; funext x; exact hsim _ _ _ _
  have hi : ∀ ω, hyb F k i ω = Function.update (g ω) i (F (ω.1 i)) := by
    intro ω; funext j
    by_cases hj : j = i
    · subst hj; simp [hyb, hg]
    · simp [hg, Function.update_of_ne hj]
  have hi1 : ∀ ω, hyb F k (i + 1) ω = Function.update (g ω) i (ω.2 i) := by
    intro ω; funext j
    by_cases hj : j = i
    · subst hj; simp [hyb]
    · have : ((j : ℕ) < i + 1 ↔ (j : ℕ) < i) := by
        have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
        omega
      simp [hg, hyb, Function.update_of_ne hj, this]
  -- invariance of `g` under resampling coordinate `i`
  have hgK : ∀ ω (κ : K), g (Function.update ω.1 i κ, ω.2) = g ω := by
    intro ω κ; funext j
    by_cases hj : j = i
    · subst hj; simp [hg]
    · simp [hg, hyb, Function.update_of_ne hj]
  have hgF : ∀ ω (f : G → G), g (ω.1, Function.update ω.2 i f) = g ω := by
    intro ω f; funext j
    by_cases hj : j = i
    · subst hj; simp [hg]
    · simp [hg, hyb, Function.update_of_ne hj]
  -- Φ ω = advantage of `B ω`
  let a : Ω → ℝ := fun ω => prob (fun κ : K => (B ω).eval (F κ) = true)
  let b : Ω → ℝ := fun ω => prob (fun f : G → G => (B ω).eval f = true)
  have hcardΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card (G → G) := by exact_mod_cast Fintype.card_pos
  have hpa : pH F acc k D i = (∑ ω, a ω) / Fintype.card Ω := by
    unfold pH
    rw [prob_eq_sum_ind]
    congr 1
    have := resample (Ω := Ω) (A := K) (fun ω => ω.1 i) (fun ω κ => (Function.update ω.1 i κ, ω.2))
      (by intro ω κ; simp) (by intro ω κ; simp)
      (fun ω κ => ind (fun _ : Unit => (B ω).eval (F κ) = true) ())
      (by
        intro ω κ c
        have : B (Function.update ω.1 i κ, ω.2) = B ω := by simp only [hBdef, hgK]
        rw [this])
    have e1 : ∀ ω, ind (fun ω : Ω => D.eval (acc (feistel (hyb F k i ω))) = true) ω
        = ind (fun _ : Unit => (B ω).eval (F (ω.1 i)) = true) () := by
      intro ω; unfold ind; rw [hB, ← hi]
    have e2 : ∀ ω, a ω = (∑ κ, ind (fun _ : Unit => (B ω).eval (F κ) = true) ()) / Fintype.card K := by
      intro ω
      rw [show a ω = prob (fun κ : K => (B ω).eval (F κ) = true) from rfl, prob_eq_sum_ind]; rfl
    rw [sum_congr rfl (fun ω _ => e1 ω), sum_congr rfl (fun ω _ => e2 ω), ← sum_div, ← this]
    field_simp
  have hpb : pH F acc k D (i + 1) = (∑ ω, b ω) / Fintype.card Ω := by
    unfold pH
    rw [prob_eq_sum_ind]
    congr 1
    have := resample (Ω := Ω) (A := G → G) (fun ω => ω.2 i) (fun ω f => (ω.1, Function.update ω.2 i f))
      (by intro ω f; simp) (by intro ω f; simp)
      (fun ω f => ind (fun _ : Unit => (B ω).eval f = true) ())
      (by
        intro ω f c
        have : B (ω.1, Function.update ω.2 i f) = B ω := by simp only [hBdef, hgF]
        rw [this])
    have e1 : ∀ ω, ind (fun ω : Ω => D.eval (acc (feistel (hyb F k (↑i + 1) ω))) = true) ω
        = ind (fun _ : Unit => (B ω).eval (ω.2 i) = true) () := by
      intro ω; unfold ind; rw [hB, ← hi1]
    have e2 : ∀ ω, b ω = (∑ f, ind (fun _ : Unit => (B ω).eval f = true) ()) / Fintype.card (G → G) := by
      intro ω
      rw [show b ω = prob (fun f : G → G => (B ω).eval f = true) from rfl, prob_eq_sum_ind]; rfl
    rw [sum_congr rfl (fun ω _ => e1 ω), sum_congr rfl (fun ω _ => e2 ω), ← sum_div, ← this]
    field_simp
  have hBeq : (fun ω => OComp.simulate (sim (Function.update (hyb F k i ω) i (fun _ => 0)) i) D)
      = B := by rw [hBdef, hg]
  rw [hBeq]
  unfold prfAdvR
  rw [prob_prod_avg (fun ω κ => (B ω).eval (F κ) = true),
    prob_prod_avg (fun ω (f : G → G) => (B ω).eval f = true), hpa, hpb]

lemma hybrid_totalR (D : Dist Q (G × G)) :
    |pH F acc k D 0 - pH F acc k D k|
      ≤ ∑ i : Fin k,
          prfAdvR F (fun ω => OComp.simulate (sim (Function.update (hyb F k i ω) i (fun _ => 0)) i) D) := by
  rw [← sum_congr rfl (fun i _ => hybrid_stepR F acc k sim hsim hlen D i)]
  rw [Fin.sum_univ_eq_sum_range (fun j => |pH F acc k D j - pH F acc k D (j + 1)|) k,
    ← sum_range_sub' (fun j => pH F acc k D j) k]
  exact abs_sum_le_sum_abs _ _

end Hybrid

theorem main_red_proof {K : Type} [Fintype K] [Nonempty K] (F : K → G → G) (q : ℕ) :
    (∀ D : Dist (G × G) (G × G), D.QueryBounded q →
      (∀ i ω, (prpRed F 3 D i ω).QueryBounded q) ∧
        prpAdvF F 3 D ≤ ∑ i : Fin 3, prfAdvR F (prpRed F 3 D i)
          + (q : ℝ) * (q - 1) / Fintype.card G
          + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2)) ∧
    (∀ D : Dist ((G × G) ⊕ (G × G)) (G × G), D.QueryBounded q →
      (∀ i ω, (sprpRed F 4 D i ω).QueryBounded q) ∧
        sprpAdvF F 4 D ≤ ∑ i : Fin 4, prfAdvR F (sprpRed F 4 D i)
          + (q : ℝ) * (q - 1) / Fintype.card G
          + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2)) := by
  constructor
  · intro D hq
    have hsim : ∀ (g : Fin 3 → G → G) i O x,
        (fwdSim g i x).eval O = fwd (feistel (Function.update g i O)) x :=
      fun g i O x => eval_fwdSim g i O x
    have hlen : ∀ (g : Fin 3 → G → G) i x O, ((fwdSim g i x).transcript O).length ≤ 1 :=
      fun g i x O => length_fwdSim g i x O
    refine ⟨fun i ω => OComp.queryBounded_simulate _ (fun x O => hlen _ _ _ _) D q hq, ?_⟩
    have hle := hybrid_totalR F fwd 3 fwdSim hsim hlen D
    have h3 := LubyRackoff.three_round D q hq
    unfold prpAdv adv at h3
    unfold prpAdvF adv
    rw [pH_zero F fwd 3 fwdSim hsim hlen, pH_k F fwd 3 fwdSim hsim hlen] at hle
    have hred : ∀ i : Fin 3, prpRed F 3 D i
        = fun ω => OComp.simulate (fwdSim (Function.update (hyb F 3 i ω) i (fun _ => 0)) i) D :=
      fun i => rfl
    simp only [hred]
    have := abs_sub_le (prob fun κ : Fin 3 → K => (D.eval (fwd (feistel fun i => F (κ i)))) = true)
      (prob fun f : Fin 3 → G → G => (D.eval (fwd (feistel f))) = true)
      (prob fun π : Equiv.Perm (G × G) => (D.eval (fwd π)) = true)
    linarith
  · intro D hq
    let sim : (Fin 4 → G → G) → Fin 4 → (G × G) ⊕ (G × G) → OComp G G (G × G) :=
      fun g i x => Sum.elim (fwdSim g i) (invSim g i) x
    have hsim : ∀ g i O x, (sim g i x).eval O = both (feistel (Function.update g i O)) x := by
      intro g i O x
      rcases x with x | y
      · exact eval_fwdSim g i O x
      · exact eval_invSim g i O y
    have hlen : ∀ g i x O, ((sim g i x).transcript O).length ≤ 1 := by
      intro g i x O
      rcases x with x | y
      · exact length_fwdSim g i x O
      · exact length_invSim g i y O
    refine ⟨fun i ω => OComp.queryBounded_simulate _ (fun x O => hlen _ _ _ _) D q hq, ?_⟩
    have hle := hybrid_totalR F both 4 sim hsim hlen D
    have h4 := LubyRackoff.four_round D q hq
    unfold sprpAdv adv at h4
    unfold sprpAdvF adv
    rw [pH_zero F both 4 sim hsim hlen, pH_k F both 4 sim hsim hlen] at hle
    have hred : ∀ i : Fin 4, sprpRed F 4 D i
        = fun ω => OComp.simulate (sim (Function.update (hyb F 4 i ω) i (fun _ => 0)) i) D :=
      fun i => rfl
    simp only [hred]
    have := abs_sub_le (prob fun κ : Fin 4 → K => (D.eval (both (feistel fun i => F (κ i)))) = true)
      (prob fun f : Fin 4 → G → G => (D.eval (both (feistel f))) = true)
      (prob fun π : Equiv.Perm (G × G) => (D.eval (both π)) = true)
    linarith

end LubyRackoff

open LubyRackoff

theorem solution {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Type} [Fintype K] [Nonempty K] (F : K → G → G) (q : ℕ) :
    (∀ D : Dist (G × G) (G × G), D.QueryBounded q →
      (∀ i ω, (prpRed F 3 D i ω).QueryBounded q) ∧
        prpAdvF F 3 D ≤ ∑ i : Fin 3, prfAdvR F (prpRed F 3 D i)
          + (q : ℝ) * (q - 1) / Fintype.card G
          + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2)) ∧
    (∀ D : Dist ((G × G) ⊕ (G × G)) (G × G), D.QueryBounded q →
      (∀ i ω, (sprpRed F 4 D i ω).QueryBounded q) ∧
        sprpAdvF F 4 D ≤ ∑ i : Fin 4, prfAdvR F (sprpRed F 4 D i)
          + (q : ℝ) * (q - 1) / Fintype.card G
          + (q : ℝ) * (q - 1) / (2 * (Fintype.card G : ℝ) ^ 2)) :=
  main_red_proof F q
