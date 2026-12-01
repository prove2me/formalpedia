-- Prove2me | solution 1 for CityEM.whitening_needed
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:18:27.31093+00:00
-- url     : https://prove2.me/submissions/c268f989-1ffe-420a-b8db-d824391af346

import Definitions.hex_f6.hex_f4.Def_LubyRackoff
import Definitions.hex_f6.hex_84.Def_CityEM
import Theorems.hex_26.hex_96.Thm_LubyRackoff_hcoeff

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



namespace CityEM

open LubyRackoff Finset

section Core

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]

/-- Constraint on the construction recorded by a transcript entry. -/
def fe : Query X × X → Option (X × X)
  | (Sum.inl (Sum.inl x), y) => some (x, y)
  | (Sum.inl (Sum.inr y), x) => some (x, y)
  | _ => none

/-- Constraint on the public permutation recorded by a transcript entry. -/
def fp : Query X × X → Option (X × X)
  | (Sum.inr (Sum.inl x), y) => some (x, y)
  | (Sum.inr (Sum.inr y), x) => some (x, y)
  | _ => none

lemma oracle_entry (E P : Equiv.Perm X) (p : Query X × X) :
    oracle E P p.1 = p.2 ↔
      (∀ c ∈ fe p, E c.1 = c.2) ∧ (∀ c ∈ fp p, P c.1 = c.2) := by
  rcases p with ⟨((x | y) | (x | y)), z⟩ <;>
    simp [oracle, both, fe, fp, Equiv.eq_symm_apply, eq_comm]

lemma oracle_iff (E P : Equiv.Perm X) (τ : List (Query X × X)) :
    (∀ p ∈ τ, oracle E P p.1 = p.2) ↔
      Agrees E (τ.filterMap fe) ∧ Agrees P (τ.filterMap fp) := by
  constructor
  · intro h
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨p, hp, hpc⟩ := List.mem_filterMap.1 hc
      exact ((oracle_entry E P p).1 (h p hp)).1 c hpc
    · obtain ⟨p, hp, hpc⟩ := List.mem_filterMap.1 hc
      exact ((oracle_entry E P p).1 (h p hp)).2 c hpc
  · rintro ⟨h1, h2⟩ p hp
    exact (oracle_entry E P p).2
      ⟨fun c hc => h1 c (List.mem_filterMap.2 ⟨p, hp, hc⟩),
       fun c hc => h2 c (List.mem_filterMap.2 ⟨p, hp, hc⟩)⟩

lemma len_fe (τ : List (Query X × X)) :
    (τ.filterMap fe).length ≤ (τ.filter fun p => p.1.isLeft).length := by
  induction τ with
  | nil => simp
  | cons p τ ih =>
    rcases p with ⟨((x | y) | (x | y)), z⟩ <;> simp [fe, List.filterMap_cons, List.filter_cons] <;>
      omega

lemma len_fp (τ : List (Query X × X)) :
    (τ.filterMap fp).length ≤ (τ.filter fun p => p.1.isRight).length := by
  induction τ with
  | nil => simp
  | cons p τ ih =>
    rcases p with ⟨((x | y) | (x | y)), z⟩ <;> simp [fp, List.filterMap_cons, List.filter_cons] <;>
      omega

lemma agrees_dedup {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (l : List (α × β)) : Agrees f l ↔ Agrees f l.dedup := by
  simp [Agrees, List.mem_dedup]

lemma nodup_fst_of_agrees (π : Equiv.Perm X) (l : List (X × X)) (h : Agrees π l) :
    (l.dedup.map Prod.fst).Nodup := by
  refine List.Nodup.map_on (fun p hp q hq hpq => Prod.ext hpq ?_) (List.nodup_dedup l)
  rw [← h p (List.mem_dedup.1 hp), ← h q (List.mem_dedup.1 hq), hpq]

lemma nodup_snd_of_agrees (π : Equiv.Perm X) (l : List (X × X)) (h : Agrees π l) :
    (l.dedup.map Prod.snd).Nodup := by
  refine List.Nodup.map_on (fun p hp q hq hpq => Prod.ext ?_ hpq) (List.nodup_dedup l)
  apply π.injective
  rw [h p (List.mem_dedup.1 hp), h q (List.mem_dedup.1 hq), hpq]

lemma transcript_sound {Y α : Type} {Z : Type} (O : Z → Y) (c : OComp Z Y α) :
    ∀ p ∈ c.transcript O, O p.1 = p.2 := by
  induction c with
  | ret a => simp [OComp.transcript]
  | query x k ih =>
    intro p hp
    simp only [OComp.transcript, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih _ p hp

/-- Shift a list of constraints by the keys. -/
def sh (k : X × X) (l : List (X × X)) : List (X × X) :=
  l.map fun c => (c.1 + k.1, c.2 - k.2)

lemma em_apply (k₁ k₂ : X) (P : Equiv.Perm X) (x : X) : em k₁ k₂ P x = P (x + k₁) + k₂ := rfl

lemma agrees_em (k : X × X) (P : Equiv.Perm X) (l : List (X × X)) :
    Agrees (em k.1 k.2 P) l ↔ Agrees P (sh k l) := by
  simp only [Agrees, sh, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    em_apply, eq_sub_iff_add_eq]

/-- Keys for which shifted construction constraints do not collide with permutation ones. -/
def good (A B : List (X × X)) (k : X × X) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, p.1 + k.1 ≠ q.1 ∧ p.2 - k.2 ≠ q.2

/-- `∏_{i<m} (N - i)⁻¹`. -/
noncomputable def pp (X : Type) [Fintype X] (m : ℕ) : ℝ :=
  ∏ i ∈ range m, ((Fintype.card X : ℝ) - i)⁻¹

lemma pp_nonneg_of_le (m : ℕ) (hm : m ≤ Fintype.card X) : 0 ≤ pp X m := by
  unfold pp
  refine prod_nonneg fun i hi => inv_nonneg.2 ?_
  have : i < Fintype.card X := lt_of_lt_of_le (mem_range.1 hi) hm
  have : (i : ℝ) < Fintype.card X := by exact_mod_cast this
  linarith

lemma pp_mul_le (a b : ℕ) (h : a + b ≤ Fintype.card X) : pp X a * pp X b ≤ pp X (a + b) := by
  unfold pp
  rw [prod_range_add]
  apply mul_le_mul_of_nonneg_left _ (pp_nonneg_of_le a (by omega))
  refine prod_le_prod (fun i hi => inv_nonneg.2 ?_) (fun i hi => ?_)
  · have : i < Fintype.card X := by have := mem_range.1 hi; omega
    have : (i : ℝ) < Fintype.card X := by exact_mod_cast this
    linarith
  · have hi' : a + i < Fintype.card X := by have := mem_range.1 hi; omega
    have : ((a + i : ℕ) : ℝ) < Fintype.card X := by exact_mod_cast hi'
    push_cast at this ⊢
    apply inv_anti₀ (by linarith)
    have : (0 : ℝ) ≤ a := by positivity
    push_cast; linarith

lemma prob_agrees_pp (l : List (X × X)) (h1 : (l.map Prod.fst).Nodup)
    (h2 : (l.map Prod.snd).Nodup) :
    prob (fun π : Equiv.Perm X => Agrees π l) = pp X l.length :=
  prob_perm_agrees l h1 h2

lemma length_le_card (l : List (X × X)) (h1 : (l.map Prod.fst).Nodup) :
    l.length ≤ Fintype.card X := by
  have := (l.map Prod.fst).toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup h1, List.length_map] at this
  exact this

lemma nodup_sh_append (k : X × X) (A B : List (X × X)) (hk : good A B k)
    (hA1 : (A.map Prod.fst).Nodup) (hA2 : (A.map Prod.snd).Nodup)
    (hB1 : (B.map Prod.fst).Nodup) (hB2 : (B.map Prod.snd).Nodup) :
    ((sh k A ++ B).map Prod.fst).Nodup ∧ ((sh k A ++ B).map Prod.snd).Nodup := by
  constructor
  · rw [List.map_append, List.nodup_append]
    refine ⟨?_, hB1, ?_⟩
    · have : (sh k A).map Prod.fst = (A.map Prod.fst).map (· + k.1) := by
        simp [sh, Function.comp_def]
      rw [this]; exact hA1.map (add_left_injective k.1)
    · intro a ha b hb hab
      simp only [sh, List.map_map, List.mem_map, Function.comp_apply] at ha hb
      obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, rfl⟩ := hb
      exact (hk p hp q hq).1 hab
  · rw [List.map_append, List.nodup_append]
    refine ⟨?_, hB2, ?_⟩
    · have : (sh k A).map Prod.snd = (A.map Prod.snd).map (· - k.2) := by
        simp [sh, Function.comp_def]
      rw [this]; exact hA2.map (sub_left_injective)
    · intro a ha b hb hab
      simp only [sh, List.map_map, List.mem_map, Function.comp_apply] at ha hb
      obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, rfl⟩ := hb
      exact (hk p hp q hq).2 hab

lemma prob_not_good {K : Type} [Fintype K] (κ : K → X × X) (δ : ℝ)
    (hδ : ∀ a : X, prob (fun k : K => (κ k).1 = a) ≤ δ ∧ prob (fun k : K => (κ k).2 = a) ≤ δ)
    (A B : List (X × X)) :
    prob (fun k : K => ¬ good A B (κ k)) ≤ 2 * A.length * B.length * δ := by
  classical
  have hδ0 : 0 ≤ δ := le_trans (prob_nonneg _) (hδ 0).1
  set s := (A.toFinset ×ˢ B.toFinset) ×ˢ (univ : Finset Bool)
  let E : ((X × X) × (X × X)) × Bool → K → Prop := fun i k =>
    if i.2 then (κ k).1 = i.1.2.1 - i.1.1.1 else (κ k).2 = i.1.1.2 - i.1.2.2
  have h1 : prob (fun k : K => ¬ good A B (κ k)) ≤ prob (fun k => ∃ i ∈ s, E i k) := by
    apply prob_mono
    intro k hk
    simp only [good, not_forall, not_and_or, not_not] at hk
    obtain ⟨p, hp, q, hq, h | h⟩ := hk
    · refine ⟨((p, q), true), by simp [s, hp, hq], ?_⟩
      simp only [E, if_true]
      rw [← h]; abel
    · refine ⟨((p, q), false), by simp [s, hp, hq], ?_⟩
      simp only [E]
      simp only [Bool.false_eq_true, if_false]
      rw [← h]; abel
  refine le_trans h1 (le_trans (prob_exists_le s E) ?_)
  have h2 : ∀ i ∈ s, prob (E i) ≤ δ := by
    intro i _
    rcases i with ⟨pq, b⟩
    cases b
    · simpa [E] using (hδ _).2
    · simpa [E] using (hδ _).1
  refine le_trans (sum_le_card_nsmul s _ δ h2) ?_
  rw [nsmul_eq_mul]
  have hc : (s.card : ℝ) ≤ 2 * A.length * B.length := by
    have : s.card ≤ A.length * B.length * 2 := by
      simp only [s, card_product, card_univ, Fintype.card_bool]
      exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul (List.toFinset_card_le A)
        (List.toFinset_card_le B))
    have : (s.card : ℝ) ≤ (A.length * B.length * 2 : ℕ) := by exact_mod_cast this
    push_cast at this; linarith
  exact mul_le_mul_of_nonneg_right hc hδ0

theorem key_dist_proof {K : Type} [Fintype K] [Nonempty K] (κ : K → X × X) (δ : ℝ)
    (hδ : ∀ a : X, prob (fun k : K => (κ k).1 = a) ≤ δ ∧ prob (fun k : K => (κ k).2 = a) ≤ δ)
    (D : Dist (Query X) X) (qe qp : ℕ) (hD : QueryBounded D qe qp) :
    advK κ D ≤ 2 * qe * qp * δ := by
  classical
  have hδ0 : 0 ≤ δ := le_trans (prob_nonneg _) (hδ 0).1
  have key := hcoeff D (fun ω : K × Equiv.Perm X => oracle (em (κ ω.1).1 (κ ω.1).2 ω.2) ω.2)
    (fun ω : Equiv.Perm X × Equiv.Perm X => oracle ω.1 ω.2) (fun _ => True)
    (2 * qe * qp * δ) 0 (by positivity) ?_ ?_
  · simpa [advK] using key
  · rintro ⟨π₀, P₀⟩ -
    set τ := D.transcript (oracle π₀ P₀)
    set A := (τ.filterMap fe).dedup
    set B := (τ.filterMap fp).dedup
    have hcons := (oracle_iff π₀ P₀ τ).1 (transcript_sound _ D)
    have hA : Agrees π₀ A := (agrees_dedup _ _).1 hcons.1
    have hB : Agrees P₀ B := (agrees_dedup _ _).1 hcons.2
    have hA1 := nodup_fst_of_agrees π₀ _ hcons.1
    have hA2 := nodup_snd_of_agrees π₀ _ hcons.1
    have hB1 := nodup_fst_of_agrees P₀ _ hcons.2
    have hB2 := nodup_snd_of_agrees P₀ _ hcons.2
    have hAlen : A.length ≤ qe :=
      le_trans (List.dedup_sublist _).length_le (le_trans (len_fe τ) (hD _).1)
    have hBlen : B.length ≤ qp :=
      le_trans (List.dedup_sublist _).length_le (le_trans (len_fp τ) (hD _).2)
    -- ideal world
    have hideal : prob (fun ω : Equiv.Perm X × Equiv.Perm X =>
        ∀ p ∈ τ, oracle ω.1 ω.2 p.1 = p.2) = pp X A.length * pp X B.length := by
      rw [← prob_agrees_pp A hA1 hA2, ← prob_agrees_pp B hB1 hB2, ← prob_prod_indep]
      apply prob_congr; intro ω
      rw [oracle_iff, agrees_dedup _ (τ.filterMap fe), agrees_dedup _ (τ.filterMap fp)]
    -- real world
    have hreal : prob (fun k : K => good A B (κ k)) * pp X (A.length + B.length) ≤
        prob (fun ω : K × Equiv.Perm X =>
          ∀ p ∈ τ, oracle (em (κ ω.1).1 (κ ω.1).2 ω.2) ω.2 p.1 = p.2) := by
      rw [← prob_cond (fun k : K => good A B (κ k))
        (fun k (P : Equiv.Perm X) => Agrees P (sh (κ k) A ++ B)) (pp X (A.length + B.length))]
      · apply prob_mono
        rintro ⟨k, P⟩ ⟨-, hP⟩
        rw [oracle_iff, agrees_dedup _ (τ.filterMap fe), agrees_dedup _ (τ.filterMap fp)]
        refine ⟨(agrees_em (κ k) P A).2 fun c hc => hP c (List.mem_append_left _ hc),
          fun c hc => hP c (List.mem_append_right _ hc)⟩
      · intro k hk
        obtain ⟨h1, h2⟩ := nodup_sh_append (κ k) A B hk hA1 hA2 hB1 hB2
        rw [prob_agrees_pp _ h1 h2, List.length_append, sh, List.length_map]
    have hng := prob_not_good κ δ hδ A B
    rw [prob_not] at hng
    have hε : 2 * (A.length : ℝ) * B.length * δ ≤ 2 * qe * qp * δ := by
      have : (A.length : ℝ) * B.length ≤ qe * qp := by
        have : A.length * B.length ≤ qe * qp := Nat.mul_le_mul hAlen hBlen
        exact_mod_cast this
      nlinarith
    rw [hideal]
    have hppA := pp_nonneg_of_le (X := X) _ (length_le_card A (by simpa using hA1))
    have hppB := pp_nonneg_of_le (X := X) _ (length_le_card B (by simpa using hB1))
    by_cases hpos : 1 - 2 * (qe : ℝ) * qp * δ ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hpos (mul_nonneg hppA hppB))
        (prob_nonneg _)
    · push_neg at hpos
      have hpg : 0 < prob (fun k : K => good A B (κ k)) := by linarith
      obtain ⟨k, hk⟩ : ∃ k, good A B (κ k) := by
        by_contra hne
        push_neg at hne
        have : prob (fun k : K => good A B (κ k)) = 0 := by
          rw [prob_def]; simp [hne]
        linarith
      obtain ⟨h1, -⟩ := nodup_sh_append (κ k) A B hk hA1 hA2 hB1 hB2
      have hlen := length_le_card (sh (κ k) A ++ B) h1
      rw [List.length_append, sh, List.length_map] at hlen
      have hmul := pp_mul_le (X := X) _ _ hlen
      calc (1 - 2 * (qe : ℝ) * qp * δ) * (pp X A.length * pp X B.length)
          ≤ prob (fun k : K => good A B (κ k)) * (pp X A.length * pp X B.length) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hppA hppB)
        _ ≤ prob (fun k : K => good A B (κ k)) * pp X (A.length + B.length) :=
            mul_le_mul_of_nonneg_left hmul (prob_nonneg _)
        _ ≤ _ := hreal
  · simp [prob_def]

end Core

end CityEM




namespace CityEM

open LubyRackoff Finset

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]

lemma prob_eq_pt (a : X) : prob (fun x : X => x = a) = 1 / Fintype.card X := by
  classical
  rw [prob_def, Finset.filter_eq' univ a]; simp

lemma prob_fst_eq (a : X) : prob (fun k : X × X => k.1 = a) = 1 / Fintype.card X := by
  have := prob_prod_indep (fun x : X => x = a) (fun _ : X => True)
  rw [prob_congr (Q := fun k : X × X => k.1 = a ∧ True) (by simp)] at *
  rw [this, prob_eq_pt]
  have : prob (fun _ : X => True) = 1 := by
    classical
    rw [prob_def]; simp [Fintype.card_ne_zero]
  rw [this, mul_one]

lemma prob_snd_eq (a : X) : prob (fun k : X × X => k.2 = a) = 1 / Fintype.card X := by
  have := prob_prod_indep (fun _ : X => True) (fun x : X => x = a)
  rw [prob_congr (Q := fun k : X × X => True ∧ k.2 = a) (by simp)] at *
  rw [this, prob_eq_pt]
  have : prob (fun _ : X => True) = 1 := by
    classical
    rw [prob_def]; simp [Fintype.card_ne_zero]
  rw [this, one_mul]

theorem two_key_proof (D : Dist (Query X) X) (qe qp : ℕ) (hD : QueryBounded D qe qp) :
    emAdv D ≤ 2 * qe * qp / Fintype.card X := by
  have := key_dist_proof (K := X × X) (fun k => k) (1 / Fintype.card X)
    (fun a => ⟨(prob_fst_eq a).le, (prob_snd_eq a).le⟩) D qe qp hD
  unfold emAdv; rw [mul_one_div] at this; exact this

theorem one_key_proof (D : Dist (Query X) X) (qe qp : ℕ) (hD : QueryBounded D qe qp) :
    emAdv1 D ≤ 2 * qe * qp / Fintype.card X := by
  have := key_dist_proof (K := X) (fun k => (k, k)) (1 / Fintype.card X)
    (fun a => ⟨(prob_eq_pt a).le, (prob_eq_pt a).le⟩) D qe qp hD
  unfold emAdv1; rw [mul_one_div] at this; exact this

end CityEM



namespace CityEM

open LubyRackoff Finset

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]

/-- For a uniform permutation, `π a = h (π b)` with `h` fixed-point free has
probability `1/(N-1)`. -/
lemma prob_perm_rel (a b : X) (hab : a ≠ b) (h : X → X) (hh : ∀ y, h y ≠ y) :
    prob (fun π : Equiv.Perm X => π a = h (π b)) = 1 / ((Fintype.card X : ℝ) - 1) := by
  classical
  rw [prob_eq_sum (fun π : Equiv.Perm X => π a = h (π b)) (fun π => π b) univ (by simp)]
  have : ∀ y : X, prob (fun π : Equiv.Perm X => π a = h (π b) ∧ π b = y)
      = pp X 2 := by
    intro y
    have e := prob_agrees_pp [(a, h y), (b, y)] (by simp [hab]) (by simp [hh y])
    rw [show ([(a, h y), (b, y)] : List (X × X)).length = 2 from rfl] at e
    rw [← e]
    apply prob_congr; intro π
    constructor
    · rintro ⟨h1, rfl⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h1
      · rfl
    · intro hA
      have h1 := hA (a, h y) (by simp)
      have h2 := hA (b, y) (by simp)
      simp only at h1 h2
      exact ⟨by rw [h1, h2], h2⟩
  simp_rw [this]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hN : (2 : ℝ) ≤ Fintype.card X := by
    have : 2 ≤ Fintype.card X := by
      have := Finset.card_le_univ ({a, b} : Finset X)
      rwa [Finset.card_pair hab] at this
    exact_mod_cast this
  unfold pp
  simp [Finset.prod_range_succ]
  have h1 : (Fintype.card X : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (Fintype.card X : ℝ) ≠ 0 := by linarith
  field_simp

lemma prob_true_eq_one {Ω : Type} [Fintype Ω] [Nonempty Ω] :
    prob (fun _ : Ω => True) = 1 := by
  classical
  rw [prob_def]; simp [Fintype.card_ne_zero]

/-- Conditioning on the second coordinate. -/
lemma prob_pair_snd {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Q : A → B → Prop) (u : ℝ) (hu : ∀ b, prob (fun a => Q a b) = u) :
    prob (fun x : A × B => Q x.1 x.2) = u := by
  classical
  rw [prob_transfer (Equiv.prodComm A B)]
  have := prob_cond (A := B) (B := A) (fun _ => True) (fun b a => Q a b) u (fun b _ => hu b)
  rw [prob_true_eq_one, one_mul] at this
  rw [← this]; apply prob_congr; intro x; simp

end CityEM



namespace CityEM

open LubyRackoff Finset

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]

/-- Attack on `k₂ = 0`: recover `k₁ = P⁻¹(E 0)` and check it at `x₁`. -/
def attR (x₁ : X) : Dist (Query X) X :=
  .query (.inl (.inl 0)) fun y =>
  .query (.inr (.inr y)) fun g =>
  .query (.inl (.inl x₁)) fun e =>
  .query (.inr (.inl (g + x₁))) fun z =>
  .ret (decide (e = z))

/-- Attack on `k₁ = 0`: `E - P` is constant. -/
def attL (x₁ : X) : Dist (Query X) X :=
  .query (.inr (.inl 0)) fun z₀ =>
  .query (.inl (.inl 0)) fun e₀ =>
  .query (.inr (.inl x₁)) fun z₁ =>
  .query (.inl (.inl x₁)) fun e₁ =>
  .ret (decide (e₁ - z₁ = e₀ - z₀))

lemma attR_bounded (x₁ : X) : QueryBounded (attR x₁) 2 2 := by
  intro O; simp [attR, OComp.transcript, List.filter_cons]

lemma attL_bounded (x₁ : X) : QueryBounded (attL x₁) 2 2 := by
  intro O; simp [attL, OComp.transcript, List.filter_cons]

lemma adv_ge {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] (D : Dist (Query X) X)
    (O₁ : Ω₁ → Query X → X) (O₂ : Ω₂ → Query X → X) (h1 : ∀ ω, D.eval (O₁ ω) = true) (p : ℝ)
    (h2 : prob (fun ω => D.eval (O₂ ω) = true) ≤ p) : 1 - p ≤ adv D O₁ O₂ := by
  unfold adv
  rw [prob_congr (Q := fun _ => True) (fun ω => by simp [h1 ω]), prob_true_eq_one]
  exact le_trans (by linarith) (le_abs_self _)

theorem whitening_needed_proof (hX : 2 ≤ Fintype.card X) :
    (∃ D : Dist (Query X) X, QueryBounded D 2 2 ∧
      1 - 1 / ((Fintype.card X : ℝ) - 1) ≤ advK (fun k : X => (k, 0)) D) ∧
    (∃ D : Dist (Query X) X, QueryBounded D 2 2 ∧
      1 - 1 / ((Fintype.card X : ℝ) - 1) ≤ advK (fun k : X => (0, k)) D) := by
  classical
  obtain ⟨x₁, hx₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) (0 : X)
  refine ⟨⟨attR x₁, attR_bounded x₁, ?_⟩, ⟨attL x₁, attL_bounded x₁, ?_⟩⟩
  · apply adv_ge
    · rintro ⟨k, P⟩
      simp [attR, OComp.eval, oracle, both, em_apply, add_comm]
    · apply le_of_eq
      apply prob_pair_snd (fun (π P : Equiv.Perm X) => (attR x₁).eval (oracle π P) = true)
      intro P
      rw [← prob_perm_rel x₁ 0 hx₁ (fun y => P (P.symm y + x₁)) ?_]
      · apply prob_congr; intro π; exact decide_eq_true_iff
      · intro y h
        have : P.symm y + x₁ = P.symm y := P.injective (by rw [h, Equiv.apply_symm_apply])
        exact hx₁ (by simpa using this)
  · apply adv_ge
    · rintro ⟨k, P⟩
      simp [attL, OComp.eval, oracle, both, em_apply]
    · apply le_of_eq
      apply prob_pair_snd (fun (π P : Equiv.Perm X) => (attL x₁).eval (oracle π P) = true)
      intro P
      rw [← prob_perm_rel x₁ 0 hx₁ (fun y => y + (P x₁ - P 0)) ?_]
      · apply prob_congr; intro π
        refine decide_eq_true_iff.trans ?_
        show π x₁ - P x₁ = π 0 - P 0 ↔ _
        constructor
        · intro h; rw [sub_eq_iff_eq_add.1 h]; abel
        · intro h; rw [h]; abel
      · intro y h
        have : P x₁ - P 0 = 0 := by simpa using h
        exact hx₁ (P.injective (sub_eq_zero.1 this))

end CityEM


open LubyRackoff CityEM in
theorem solution {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) :
    (∃ D : LubyRackoff.Dist (Query X) X, QueryBounded D 2 2 ∧
      1 - 1 / ((Fintype.card X : ℝ) - 1) ≤ advK (fun k : X => (k, 0)) D) ∧
    (∃ D : LubyRackoff.Dist (Query X) X, QueryBounded D 2 2 ∧
      1 - 1 / ((Fintype.card X : ℝ) - 1) ≤ advK (fun k : X => (0, k)) D) := by
  exact whitening_needed_proof hX
