-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.Supplement.generalized_potential_growth
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:18:49.362981+00:00
-- url     : https://prove2.me/submissions/4ad7b125-7526-4bbb-974e-3ed369f25a37

import Definitions.hex_d4.hex_df.Def_RandomStreamCI_CodeIntersection_Supplement_Agreement
import Definitions.hex_54.hex_08.Def_RandomStreamCI_CodeIntersection_Supplement_Potential
import Theorems.hex_47.hex_96.Thm_RandomStreamCI_CodeIntersection_Supplement_few_high_value_polynomials

noncomputable section

open RandomStreamCI.CodeIntersection RandomStreamCI.CodeIntersection.Supplement
open scoped BigOperators

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L26

variable {n : ℕ} {Alphabet : Type*} [Fintype Alphabet]


lemma sp_nonneg (E : Sample n Alphabet → Prop) : 0 ≤ streamProbability E := by
  unfold streamProbability uniformProbability eventMass
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> positivity

lemma sp_mono {E F : Sample n Alphabet → Prop} (h : ∀ x, E x → F x) :
    streamProbability E ≤ streamProbability F := by
  unfold streamProbability uniformProbability eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hE : E x
  · rw [if_pos hE, if_pos (h x hE)]
  · rw [if_neg hE]; split_ifs <;> positivity

lemma sp_congr {E F : Sample n Alphabet → Prop} (h : ∀ x, E x ↔ F x) :
    streamProbability E = streamProbability F := by
  have : E = F := funext fun x => propext (h x)
  rw [this]

lemma sp_false : streamProbability (fun _ : Sample n Alphabet => False) = 0 := by
  unfold streamProbability uniformProbability eventMass
  simp

lemma sp_equiv (σ : Sample n Alphabet ≃ Sample n Alphabet) (E : Sample n Alphabet → Prop) :
    streamProbability (fun ω => E (σ ω)) = streamProbability E := by
  unfold streamProbability uniformProbability eventMass
  exact Equiv.sum_comp σ (fun ω => if E ω then (Fintype.card (Sample n Alphabet) : ℝ)⁻¹ else 0)

lemma sp_partition {β : Type*} [Fintype β] (E : Sample n Alphabet → Prop)
    (f : Sample n Alphabet → β) :
    ∑ b, streamProbability (fun ω => E ω ∧ f ω = b) = streamProbability E := by
  unfold streamProbability uniformProbability eventMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hE : E ω
  · simp only [hE, true_and, if_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hE]

lemma sp_le_one (E : Sample n Alphabet → Prop) : streamProbability E ≤ 1 := by
  have h1 : streamProbability E ≤ streamProbability (fun _ : Sample n Alphabet => True) :=
    sp_mono (fun _ _ => trivial)
  have h2 : streamProbability (fun _ : Sample n Alphabet => True) ≤ 1 := by
    unfold streamProbability uniformProbability eventMass
    simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : Fintype.card (Sample n Alphabet) = 0
    · rw [h]; simp
    · rw [mul_inv_cancel₀ (by exact_mod_cast h)]
  linarith

variable [DecidableEq Alphabet]

lemma mem_seen {π : Order n Alphabet} {t : ℕ} {u : Address n Alphabet} :
    u ∈ seen π t ↔ (π.symm u).val < t := by
  unfold seen
  simp

lemma self_not_mem_seen (π : Order n Alphabet) (t : Fin (Fintype.card (Address n Alphabet))) :
    π t ∉ seen π t.val := by
  rw [mem_seen]
  simp

lemma seen_succ (π : Order n Alphabet) (t : Fin (Fintype.card (Address n Alphabet))) :
    seen π (t.val + 1) = insert (π t) (seen π t.val) := by
  ext u
  rw [Finset.mem_insert, mem_seen, mem_seen]
  constructor
  · intro h
    by_cases hu : u = π t
    · left; exact hu
    · right
      have hne : (π.symm u) ≠ t := by
        intro h'
        apply hu
        rw [← h']
        simp
      have hne' : (π.symm u).val ≠ t.val := fun h' => hne (Fin.ext h')
      omega
  · rintro (rfl | h)
    · simp
    · omega

lemma state_congr {w : ℕ} (B : BranchingProgram n Alphabet w) (ω ω' : Sample n Alphabet) :
    ∀ t : ℕ, (∀ s : Fin (Fintype.card (Address n Alphabet)), s.val < t →
      streamItem ω s = streamItem ω' s) → B.state ω t = B.state ω' t
  | 0 => fun _ => rfl
  | t + 1 => fun h => by
      simp only [BranchingProgram.state]
      by_cases ht : t < Fintype.card (Address n Alphabet)
      · rw [dif_pos ht, dif_pos ht, state_congr B ω ω' t (fun s hs => h s (by omega)),
          h ⟨t, ht⟩ (by simp)]
      · rw [dif_neg ht, dif_neg ht]
        exact state_congr B ω ω' t (fun s hs => h s (by omega))

/-- Swap two addresses in both the oracle and the order. -/
def swapS (a a' : Address n Alphabet) : Sample n Alphabet ≃ Sample n Alphabet where
  toFun ω := (fun u => ω.1 (Equiv.swap a a' u), ω.2.trans (Equiv.swap a a'))
  invFun ω := (fun u => ω.1 (Equiv.swap a a' u), ω.2.trans (Equiv.swap a a'))
  left_inv ω := Prod.ext (funext fun u => by simp) (Equiv.ext fun u => by simp)
  right_inv ω := Prod.ext (funext fun u => by simp) (Equiv.ext fun u => by simp)

/-- Flip the oracle bit at one address. -/
def flipS (a : Address n Alphabet) : Sample n Alphabet ≃ Sample n Alphabet where
  toFun ω := (Function.update ω.1 a (!ω.1 a), ω.2)
  invFun ω := (Function.update ω.1 a (!ω.1 a), ω.2)
  left_inv ω := Prod.ext (funext fun u => by
      by_cases h : u = a
      · subst h; simp
      · simp [Function.update_of_ne h]) rfl
  right_inv ω := Prod.ext (funext fun u => by
      by_cases h : u = a
      · subst h; simp
      · simp [Function.update_of_ne h]) rfl


lemma swap_mem_iff {A : Finset (Address n Alphabet)} {a a' : Address n Alphabet} (ha : a ∉ A)
    (ha' : a' ∉ A) (u : Address n Alphabet) : Equiv.swap a a' u ∈ A ↔ u ∈ A := by
  have hfix : ∀ x ∈ A, Equiv.swap a a' x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => ha' (h ▸ hx))
  constructor
  · intro h
    have := hfix _ h
    rw [Equiv.swap_apply_self] at this
    rw [this]; exact h
  · intro h; rw [hfix u h]; exact h

/-- The fresh step: the next address is uniform on the unseen addresses and its bit is a fair coin,
independently of the current vertex and of the oracle on the seen addresses. -/
lemma kf {w : ℕ} (B : BranchingProgram n Alphabet w) (t : Fin (Fintype.card (Address n Alphabet)))
    (A : Finset (Address n Alphabet)) (hA : A.card = t.val) (v : Fin w)
    (Q : Oracle n Alphabet → Prop)
    (hQ : ∀ H H' : Oracle n Alphabet, (∀ u ∈ A, H u = H' u) → (Q H ↔ Q H'))
    (a : Address n Alphabet) (ha : a ∉ A) (b : Bool) :
    streamProbability (fun ω => B.vertexEvent t v A ω ∧ Q ω.1 ∧ ω.2 t = a ∧ ω.1 a = b) *
      (2 * ((Fintype.card (Address n Alphabet) : ℝ) - t.val)) =
    streamProbability (fun ω => B.vertexEvent t v A ω ∧ Q ω.1) := by
  let E : Address n Alphabet → Bool → Sample n Alphabet → Prop :=
    fun a b ω => B.vertexEvent t v A ω ∧ Q ω.1 ∧ ω.2 t = a ∧ ω.1 a = b
  have hbit : ∀ a, a ∉ A → ∀ b, streamProbability (E a b) = streamProbability (E a true) := by
    intro a ha b
    cases b
    · rw [← sp_equiv (flipS a) (E a true)]
      apply sp_congr
      intro ω
      obtain ⟨H, π⟩ := ω
      simp only [E, flipS, Equiv.coe_fn_mk, BranchingProgram.vertexEvent]
      have hstate : seen π t.val = A →
          B.state (Function.update H a (!H a), π) t.val = B.state (H, π) t.val := by
        intro hs
        apply state_congr
        intro s hs'
        have hmem : π s ∈ A := by rw [← hs, mem_seen]; simpa using hs'
        have hne : π s ≠ a := fun h => ha (h ▸ hmem)
        simp [streamItem, Function.update_of_ne hne]
      have hQ' : Q (Function.update H a (!H a)) ↔ Q H := hQ _ _ (fun u hu => by
        have hne : u ≠ a := fun h => ha (h ▸ hu)
        simp [Function.update_of_ne hne])
      constructor
      · rintro ⟨⟨hs, hv⟩, hq, hpa, hb⟩
        refine ⟨⟨hs, (hstate hs).trans hv⟩, hQ'.mpr hq, hpa, ?_⟩
        simp [hb]
      · rintro ⟨⟨hs, hv⟩, hq, hpa, hb⟩
        refine ⟨⟨hs, (hstate hs).symm.trans hv⟩, hQ'.mp hq, hpa, ?_⟩
        simpa using hb
    · rfl
  have haddr : ∀ a', a' ∉ A → streamProbability (E a' true) = streamProbability (E a true) := by
    intro a' ha'
    rw [← sp_equiv (swapS a a') (E a true)]
    apply sp_congr
    intro ω
    obtain ⟨H, π⟩ := ω
    simp only [E, swapS, Equiv.coe_fn_mk, BranchingProgram.vertexEvent]
    have hfix : ∀ u ∈ A, Equiv.swap a a' u = u := fun u hu =>
      Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hu)) (fun h => ha' (h ▸ hu))
    have hseen_iff : ∀ u, u ∈ seen (π.trans (Equiv.swap a a')) t.val ↔
        Equiv.swap a a' u ∈ seen π t.val := by
      intro u
      rw [mem_seen, mem_seen]
      simp [Equiv.symm_trans_apply]
    have hseen : seen (π.trans (Equiv.swap a a')) t.val = A ↔ seen π t.val = A := by
      constructor
      · intro h
        ext u
        rw [← swap_mem_iff ha ha' u, ← h, hseen_iff, Equiv.swap_apply_self]
      · intro h
        ext u
        rw [hseen_iff, h, swap_mem_iff ha ha']
    have hstate : seen π t.val = A →
        B.state ((fun u => H (Equiv.swap a a' u)), π.trans (Equiv.swap a a')) t.val =
          B.state (H, π) t.val := by
      intro hs
      apply state_congr
      intro s hs'
      have hmem : π s ∈ A := by rw [← hs, mem_seen]; simpa using hs'
      simp [streamItem, hfix _ hmem]
    have hQ' : Q (fun u => H (Equiv.swap a a' u)) ↔ Q H :=
      hQ _ _ (fun u hu => by simp [hfix u hu])
    constructor
    · rintro ⟨⟨hs, hv⟩, hq, hpa, hb⟩
      refine ⟨⟨hseen.mpr hs, (hstate hs).trans hv⟩, hQ'.mpr hq, ?_, ?_⟩
      · rw [Equiv.trans_apply, hpa, Equiv.swap_apply_right]
      · show H (Equiv.swap a a' a) = true
        rw [Equiv.swap_apply_left]
        exact hb
    · rintro ⟨⟨hs, hv⟩, hq, hpa, hb⟩
      have hs' := hseen.mp hs
      refine ⟨⟨hs', (hstate hs').symm.trans hv⟩, hQ'.mp hq, ?_, ?_⟩
      · rw [Equiv.trans_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hpa
        exact hpa
      · have : H (Equiv.swap a a' a) = true := hb
        rwa [Equiv.swap_apply_left] at this
  have hterm : ∀ a' b', streamProbability (fun ω => (B.vertexEvent t v A ω ∧ Q ω.1) ∧
      (ω.2 t, ω.1 (ω.2 t)) = (a', b')) = if a' ∈ A then 0 else streamProbability (E a true) := by
    intro a' b'
    by_cases ha' : a' ∈ A
    · rw [if_pos ha', ← (sp_false (n := n) (Alphabet := Alphabet))]
      apply sp_congr
      intro ω
      constructor
      · rintro ⟨⟨hs, _⟩, hp⟩
        have h1 : ω.2 t = a' := (Prod.mk.inj hp).1
        exfalso
        apply self_not_mem_seen ω.2 t
        rw [hs.1, h1]
        exact ha'
      · intro h; exact h.elim
    · rw [if_neg ha', ← haddr a' ha', ← hbit a' ha' b']
      apply sp_congr
      intro ω
      simp only [E, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hv, hq⟩, h1, h2⟩
        exact ⟨hv, hq, h1, h1 ▸ h2⟩
      · rintro ⟨hv, hq, h1, h2⟩
        exact ⟨⟨hv, hq⟩, h1, by rw [h1]; exact h2⟩
  have hpart := sp_partition (fun ω => B.vertexEvent t v A ω ∧ Q ω.1)
    (fun ω => (ω.2 t, ω.1 (ω.2 t)))
  rw [← hpart, Fintype.sum_prod_type]
  simp_rw [hterm]
  have hcard : ((Finset.univ.filter (fun a' : Address n Alphabet => a' ∉ A)).card : ℝ) =
      (Fintype.card (Address n Alphabet) : ℝ) - t.val := by
    have hc : Finset.univ.filter (fun a' : Address n Alphabet => a' ∉ A) = Aᶜ := by
      ext u; simp
    rw [hc, Finset.card_compl, hA]
    rw [Nat.cast_sub (by rw [← hA]; exact Finset.card_le_univ A)]
  have hE : streamProbability (fun ω => B.vertexEvent t v A ω ∧ Q ω.1 ∧ ω.2 t = a ∧ ω.1 a = b) =
      streamProbability (E a true) := hbit a ha b
  rw [hE]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    nsmul_eq_mul, hcard]
  push_cast
  ring

lemma value_eq_iff (H : Oracle n Alphabet) (c : Word n Alphabet) (A : Finset (Address n Alphabet)) :
    value H c A = observedCount c A ↔ ∀ u ∈ wordAddresses c ∩ A, H u = true := by
  unfold value observedCount
  exact Finset.card_filter_eq_iff

lemma value_insert_iff (H : Oracle n Alphabet) (c : Word n Alphabet)
    (A : Finset (Address n Alphabet)) (a : Address n Alphabet) :
    value H c (insert a A) = observedCount c (insert a A) ↔
      (value H c A = observedCount c A ∧ (a ∈ wordAddresses c → H a = true)) := by
  rw [value_eq_iff, value_eq_iff]
  constructor
  · intro h
    refine ⟨fun u hu => h u ?_, fun ha => h a ?_⟩
    · rw [Finset.mem_inter] at hu ⊢
      exact ⟨hu.1, Finset.mem_insert_of_mem hu.2⟩
    · rw [Finset.mem_inter]
      exact ⟨ha, Finset.mem_insert_self a A⟩
  · rintro ⟨h1, h2⟩ u hu
    rw [Finset.mem_inter, Finset.mem_insert] at hu
    rcases hu with ⟨hu1, rfl | hu2⟩
    · exact h2 hu1
    · exact h1 u (Finset.mem_inter.mpr ⟨hu1, hu2⟩)

lemma observedCount_insert (c : Word n Alphabet) (A : Finset (Address n Alphabet))
    (a : Address n Alphabet) (ha : a ∉ A) :
    (observedCount c (insert a A) : ℤ) =
      observedCount c A + (if a ∈ wordAddresses c then 1 else 0) := by
  unfold observedCount
  by_cases hT : a ∈ wordAddresses c
  · have : wordAddresses c ∩ insert a A = insert a (wordAddresses c ∩ A) := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, rfl | h2⟩
        · left; rfl
        · right; exact ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hT, Or.inl rfl⟩
        · exact ⟨h1, Or.inr h2⟩
    rw [this, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_inter.mp h).2), if_pos hT]
    push_cast
    ring
  · have : wordAddresses c ∩ insert a A = wordAddresses c ∩ A := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, rfl | h2⟩
        · exact absurd h1 hT
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inr h2⟩
    rw [this, if_neg hT]
    ring

lemma edge_iff {w : ℕ} (B : BranchingProgram n Alphabet w)
    (t : Fin (Fintype.card (Address n Alphabet))) (A : Finset (Address n Alphabet))
    (a : Address n Alphabet) (ha : a ∉ A) (v : Fin w) (b : Bool) (ω : Sample n Alphabet) :
    B.edgeEvent t (v, (a, b)) (insert a A) ω ↔ B.vertexEvent t v A ω ∧ ω.2 t = a ∧ ω.1 a = b := by
  unfold BranchingProgram.edgeEvent BranchingProgram.vertexEvent BranchingProgram.edge
  simp only [streamItem, Prod.mk.injEq]
  rw [seen_succ]
  constructor
  · rintro ⟨hs, hv, hpa, hb⟩
    refine ⟨⟨?_, hv⟩, hpa, by rw [← hpa]; exact hb⟩
    have h1 : ω.2 t ∉ seen ω.2 t.val := self_not_mem_seen ω.2 t
    rw [hpa] at hs h1
    rw [← Finset.erase_insert h1, hs, Finset.erase_insert ha]
  · rintro ⟨⟨hs, hv⟩, hpa, hb⟩
    exact ⟨by rw [hs, hpa], hv, hpa, by rw [hpa]; exact hb⟩

lemma edge_empty {w : ℕ} (B : BranchingProgram n Alphabet w)
    (t : Fin (Fintype.card (Address n Alphabet))) (A' : Finset (Address n Alphabet))
    (a : Address n Alphabet) (ha : a ∉ A') (v : Fin w) (b : Bool) (ω : Sample n Alphabet) :
    ¬ B.edgeEvent t (v, (a, b)) A' ω := by
  unfold BranchingProgram.edgeEvent BranchingProgram.edge
  simp only [streamItem, Prod.mk.injEq]
  rintro ⟨hs, _, hpa, _⟩
  apply ha
  rw [← hs, seen_succ, hpa]
  exact Finset.mem_insert_self _ _

/-- Edge masses through the fresh step. -/
lemma edge_mass {w : ℕ} (B : BranchingProgram n Alphabet w)
    (t : Fin (Fintype.card (Address n Alphabet))) (A : Finset (Address n Alphabet))
    (hA : A.card = t.val) (a : Address n Alphabet) (ha : a ∉ A) (v : Fin w) (b : Bool) :
    streamProbability (B.edgeEvent t (v, (a, b)) (insert a A)) *
      (2 * ((Fintype.card (Address n Alphabet) : ℝ) - t.val)) =
    streamProbability (B.vertexEvent t v A) := by
  have h := kf B t A hA v (fun _ => True) (fun _ _ _ => Iff.rfl) a ha b
  have e1 : streamProbability (B.edgeEvent t (v, (a, b)) (insert a A)) =
      streamProbability (fun ω => B.vertexEvent t v A ω ∧ True ∧ ω.2 t = a ∧ ω.1 a = b) :=
    sp_congr (fun ω => by rw [edge_iff B t A a ha v b ω]; simp)
  have e2 : streamProbability (B.vertexEvent t v A) =
      streamProbability (fun ω => B.vertexEvent t v A ω ∧ True) :=
    sp_congr (fun ω => by simp)
  rw [e1, e2]
  exact h

lemma edge_mass_X {w : ℕ} (B : BranchingProgram n Alphabet w)
    (t : Fin (Fintype.card (Address n Alphabet))) (A : Finset (Address n Alphabet))
    (hA : A.card = t.val) (a : Address n Alphabet) (ha : a ∉ A) (v : Fin w) (b : Bool)
    (c : Word n Alphabet) :
    streamProbability (fun ω => B.edgeEvent t (v, (a, b)) (insert a A) ω ∧
        value ω.1 c (insert a A) = observedCount c (insert a A)) *
      (2 * ((Fintype.card (Address n Alphabet) : ℝ) - t.val)) =
    if (a ∈ wordAddresses c → b = true) then
      streamProbability (fun ω => B.vertexEvent t v A ω ∧ value ω.1 c A = observedCount c A)
    else 0 := by
  have hQ : ∀ H H' : Oracle n Alphabet, (∀ u ∈ A, H u = H' u) →
      (value H c A = observedCount c A ↔ value H' c A = observedCount c A) := by
    intro H H' hHH
    rw [value_eq_iff, value_eq_iff]
    constructor
    · intro h u hu
      rw [← hHH u (Finset.mem_inter.mp hu).2]
      exact h u hu
    · intro h u hu
      rw [hHH u (Finset.mem_inter.mp hu).2]
      exact h u hu
  split_ifs with hcond
  · have h := kf B t A hA v (fun H => value H c A = observedCount c A) hQ a ha b
    rw [← h]
    congr 1
    apply sp_congr
    intro ω
    rw [edge_iff B t A a ha v b ω, value_insert_iff]
    constructor
    · rintro ⟨⟨hv, hpa, hb⟩, hx, _⟩
      exact ⟨hv, hx, hpa, hb⟩
    · rintro ⟨hv, hx, hpa, hb⟩
      exact ⟨⟨hv, hpa, hb⟩, hx, fun hT => by rw [hb]; exact hcond hT⟩
  · have : streamProbability (fun ω => B.edgeEvent t (v, (a, b)) (insert a A) ω ∧
        value ω.1 c (insert a A) = observedCount c (insert a A)) = 0 := by
      rw [← (sp_false (n := n) (Alphabet := Alphabet))]
      apply sp_congr
      intro ω
      constructor
      · rintro ⟨he, hx⟩
        rw [edge_iff B t A a ha v b ω] at he
        rw [value_insert_iff] at hx
        apply hcond
        intro hT
        rw [← he.2.2]
        exact hx.2 hT
      · intro h; exact h.elim
    rw [this, zero_mul]

lemma mul_max_div (η q r : ℝ) (hr0 : 0 ≤ r) (hrq : r ≤ q) :
    q * max (r / q - 2 * η) 0 = max (r - 2 * η * q) 0 := by
  rcases (hr0.trans hrq).eq_or_lt with hq | hq
  · have hr : r = 0 := le_antisymm (hq ▸ hrq) hr0
    rw [← hq, hr]
    simp
  · rw [mul_max_of_nonneg _ _ hq.le, mul_zero, mul_sub, mul_div_cancel₀ _ hq.ne']
    ring_nf

lemma max_div_pos (x d : ℝ) (hd : 0 < d) : max (x / d) 0 = max x 0 / d := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hd.le), max_eq_right h, zero_div]
  · rw [max_eq_left (div_nonneg h hd.le), max_eq_left h]

/-- One fresh step for a fixed seen set `A`, new address `a` and codeword `c`. -/

lemma reindex {α : Type*} [Fintype α] [DecidableEq α] (t : ℕ) (g : Finset α → α → ℝ) :
    ∑ A' ∈ (Finset.univ : Finset α).powersetCard (t + 1), ∑ a ∈ A', g A' a =
      ∑ A ∈ (Finset.univ : Finset α).powersetCard t, ∑ a ∈ Aᶜ, g (insert a A) a := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun y _ => ⟨insert y.2 y.1, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A', a⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [Finset.card_erase_of_mem hx.2, hx.1]; rfl
    · rw [Finset.mem_compl]; exact Finset.notMem_erase a A'
  · rintro ⟨A, a⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hy ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hy.2, hy.1], Finset.mem_insert_self a A⟩
  · rintro ⟨A', a⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp only [Finset.insert_erase hx.2]
  · rintro ⟨A, a⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_compl] at hy
    simp only [Finset.erase_insert hy.2]
  · rintro ⟨A', a⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp only [Finset.insert_erase hx.2]

/-- The event mass of the restricted posterior is the posterior of the corresponding event. -/
lemma eventMass_restricted {w : ℕ} (B : BranchingProgram n Alphabet w) (t : ℕ) (v : Fin w)
    (A : Finset (Address n Alphabet)) (E : (A → Bool) → Prop) :
    eventMass (B.restrictedPosterior t v A) E =
      streamProbability (fun ω => B.vertexEvent t v A ω ∧ E (fun u : A => ω.1 u)) /
        streamProbability (B.vertexEvent t v A) := by
  unfold eventMass BranchingProgram.restrictedPosterior BranchingProgram.posterior
  rw [← sp_partition (fun ω => B.vertexEvent t v A ω ∧ E (fun u : A => ω.1 u))
    (fun ω => (fun u : A => ω.1 u)), Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : E x
  · rw [if_pos hx]
    congr 1
    apply sp_congr
    intro ω
    constructor
    · rintro ⟨hv, hω⟩
      exact ⟨⟨hv, hω ▸ hx⟩, hω⟩
    · rintro ⟨⟨hv, _⟩, hω⟩
      exact ⟨hv, hω⟩
  · rw [if_neg hx]
    have : streamProbability (fun ω => (B.vertexEvent t v A ω ∧ E (fun u : A => ω.1 u)) ∧
        (fun u : A => ω.1 u) = x) = 0 := by
      rw [← (sp_false (n := n) (Alphabet := Alphabet))]
      apply sp_congr
      intro ω
      constructor
      · rintro ⟨⟨_, hE⟩, hω⟩
        exact hx (hω ▸ hE)
      · intro h; exact h.elim
    rw [this, zero_div]


lemma reshuffle {ι α γ : Type*} [Fintype ι] (S : Finset α) (F : α → Finset γ)
    (q : ι → α → ℝ) (W : α → γ → ℝ) (m : ι → α → γ → ℝ) :
    ∑ i, ∑ A ∈ S, q i A * ∑ c ∈ F A, W A c * m i A c =
      ∑ A ∈ S, ∑ c ∈ F A, W A c * ∑ i, q i A * m i A c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring


omit [DecidableEq Alphabet] in
lemma sp_pos_exists {E : Sample n Alphabet → Prop} (h : 0 < streamProbability E) :
    ∃ x, E x := by
  by_contra hne'
  have hne : ∀ x, ¬ E x := fun x hx => hne' ⟨x, hx⟩
  have : streamProbability E = 0 := by
    unfold streamProbability uniformProbability eventMass
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (hne x)]
  linarith

omit [DecidableEq Alphabet] in
lemma sp_pos_of {E : Sample n Alphabet → Prop} {x : Sample n Alphabet} (hx : E x) :
    0 < streamProbability E := by
  have h1 : streamProbability (fun ω => ω = x) ≤ streamProbability E :=
    sp_mono (fun ω h => h ▸ hx)
  have h2 : 0 < streamProbability (fun ω : Sample n Alphabet => ω = x) := by
    unfold streamProbability uniformProbability eventMass
    have : 0 < Fintype.card (Sample n Alphabet) := Fintype.card_pos_iff.mpr ⟨x⟩
    simp [Finset.sum_ite_eq']
    exact Fintype.card_pos_iff.mpr ⟨x.2⟩
  linarith

/-- Flipping the oracle on `A` by `y`. -/
def oflip {m : ℕ} {Alph : Type*} [Fintype Alph] [DecidableEq Alph] (A : Finset (Address m Alph))
    (y : A → Bool) (H : Oracle m Alph) : Oracle m Alph :=
  fun u => if h : u ∈ A then xor (H u) (y ⟨u, h⟩) else H u

lemma flip_flip {m : ℕ} {Alph : Type*} [Fintype Alph] [DecidableEq Alph] (A : Finset (Address m Alph))
    (y : A → Bool) (H : Oracle m Alph) : oflip A y (oflip A y H) = H := by
  funext u
  unfold oflip
  by_cases h : u ∈ A
  · simp only [dif_pos h]
    cases H u <;> cases y ⟨u, h⟩ <;> rfl
  · simp only [dif_neg h]

lemma flip_restrict {m : ℕ} {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    (A : Finset (Address m Alph)) (y : A → Bool) (H : Oracle m Alph) :
    (fun u : A => oflip A y H u) = fun u : A => xor (H u.1) (y u) := by
  funext u
  unfold oflip
  rw [dif_pos u.2]

/-- The sample-space bijection flipping the oracle on `A`. -/
def flipEquiv (A : Finset (Address n Alphabet)) (y : A → Bool) :
    Sample n Alphabet ≃ Sample n Alphabet where
  toFun ω := (oflip A y ω.1, ω.2)
  invFun ω := (oflip A y ω.1, ω.2)
  left_inv ω := by simp [flip_flip]
  right_inv ω := by simp [flip_flip]


/-- Proposition 9 (generalized to arbitrary universes). -/
lemma prop9 {n w : ℕ} {Alphabet : Type*} [Fintype Alphabet]
    [DecidableEq Alphabet] (B : BranchingProgram n Alphabet w)
    (t : ℕ) (ht : t ≤ Fintype.card (Address n Alphabet))
    (A : Finset (Address n Alphabet)) (hA : A.card = t) (ε : ℝ) (hε : 0 < ε) :
    (∑ v : Fin w,
      if 0 < streamProbability (B.vertexEvent t v A) ∧
          minEntropy (B.restrictedPosterior t v A) < (t : ℝ) - log₂ w - log₂ (1 / ε)
      then streamProbability (B.vertexEvent t v A) else 0) /
      streamProbability (fun ω => seen ω.2 t = A) ≤ ε := by
  have hw : 0 < w := Fin.pos B.start
  set pA := streamProbability (fun ω : Sample n Alphabet => seen ω.2 t = A) with hpA
  have hpA0 : 0 ≤ pA := sp_nonneg _
  rcases hpA0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact hε.le
  -- by the oflip symmetry, every restriction value has the same mass
  have hsame : ∀ x x' : A → Bool,
      streamProbability (fun ω : Sample n Alphabet => seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x) =
      streamProbability (fun ω : Sample n Alphabet => seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x') := by
    intro x x'
    rw [← sp_equiv (flipEquiv A (fun u => xor (x u) (x' u)))
      (fun ω : Sample n Alphabet => seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x)]
    congr 1
    funext ω
    show (seen ω.2 t = A ∧ (fun u : A => oflip A (fun u => xor (x u) (x' u)) ω.1 u) = x) =
      (seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x')
    rw [flip_restrict]
    apply propext
    apply and_congr_right
    intro _
    constructor
    · intro h
      funext u
      have := congrFun h u
      cases hx : x u <;> cases hx' : x' u <;> cases hH : ω.1 u <;> simp_all
    · intro h
      funext u
      have := congrFun h u
      cases hx : x u <;> cases hx' : x' u <;> cases hH : ω.1 u <;> simp_all
  have hind : ∀ x : A → Bool,
      streamProbability (fun ω : Sample n Alphabet => seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x) =
        pA * (1 / 2 ^ t) := by
    intro x
    have hpart := sp_partition (fun ω : Sample n Alphabet => seen ω.2 t = A)
      (fun ω : Sample n Alphabet => (fun u : A => ω.1 u))
    rw [Finset.sum_congr rfl (fun x' _ => hsame x' x), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hA, nsmul_eq_mul] at hpart
    rw [hpA, ← hpart]
    push_cast
    field_simp
  -- a bad vertex has small conditional mass
  have hbad : ∀ v : Fin w, 0 < streamProbability (B.vertexEvent t v A) →
      minEntropy (B.restrictedPosterior t v A) < (t : ℝ) - log₂ w - log₂ (1 / ε) →
      streamProbability (B.vertexEvent t v A) < ε / w * pA := by
    intro v hv hbadv
    set a := streamProbability (B.vertexEvent t v A) with ha
    have hpost : ∀ x, B.restrictedPosterior t v A x ≤ pA * (1 / 2 ^ t) / a := by
      intro x
      unfold BranchingProgram.restrictedPosterior BranchingProgram.posterior
      apply div_le_div_of_nonneg_right _ hv.le
      rw [← hind x]
      apply sp_mono
      rintro ω ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    obtain ⟨ω0, hω0⟩ := sp_pos_exists hv
    have hx0 : 0 < B.restrictedPosterior t v A (fun u : A => ω0.1 u) := by
      unfold BranchingProgram.restrictedPosterior BranchingProgram.posterior
      apply div_pos _ hv
      exact sp_pos_of (E := fun ω : Sample n Alphabet =>
        B.vertexEvent t v A ω ∧ (fun u : A => ω.1 u) = (fun u : A => ω0.1 u)) ⟨hω0, rfl⟩
    have h2t : (0 : ℝ) < 2 ^ t := by positivity
    have hq : 0 < pA * (1 / 2 ^ t) / a := by positivity
    have hmin : log₂ (a / (pA * (1 / 2 ^ t))) ≤ minEntropy (B.restrictedPosterior t v A) := by
      unfold minEntropy
      refine le_csInf ?_ ?_
      · exact ⟨_, (fun u : A => ω0.1 u), hx0, rfl⟩
      rintro h ⟨x, hx, rfl⟩
      unfold log₂
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have := one_div_le_one_div_of_le hx (hpost x)
      rwa [one_div_div] at this
    have hR : log₂ (2 ^ t * ε / w) = (t : ℝ) - log₂ w - log₂ (1 / ε) := by
      unfold log₂
      have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
      rw [Real.logb_div (by positivity) hw', Real.logb_mul (by positivity) hε.ne', Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), one_div, Real.logb_inv]
      ring
    have hlt : log₂ (a / (pA * (1 / 2 ^ t))) < log₂ (2 ^ t * ε / w) := by
      rw [hR]; linarith
    unfold log₂ at hlt
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    rw [Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)] at hlt
    rw [div_lt_div_iff₀ (by positivity) hw'] at hlt
    have hsimp : 2 ^ t * ε * (pA * (1 / 2 ^ t)) = ε * pA := by field_simp
    have h3 : a * w < ε * pA := by linarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ hw']
    linarith
  -- summing over the at most `w` bad vertices
  have hsum : (∑ v : Fin w,
      if 0 < streamProbability (B.vertexEvent t v A) ∧
          minEntropy (B.restrictedPosterior t v A) < (t : ℝ) - log₂ w - log₂ (1 / ε)
      then streamProbability (B.vertexEvent t v A) else 0) ≤ ∑ _v : Fin w, ε / w * pA := by
    apply Finset.sum_le_sum
    intro v _
    split_ifs with h
    · exact (hbad v h.1 h.2).le
    · positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [div_le_iff₀ hpos]
  calc _ ≤ (w : ℝ) * (ε / w * pA) := hsum
    _ = ε * pA := by field_simp



/-! ### New ingredients for the generalized potential -/

lemma value_le_observed (H : Oracle n Alphabet) (c : Word n Alphabet) (A : Finset (Address n Alphabet)) :
    value H c A ≤ observedCount c A := by
  unfold value observedCount
  exact Finset.card_filter_le _ _

lemma value_insert (H : Oracle n Alphabet) (c : Word n Alphabet) (A : Finset (Address n Alphabet))
    (a : Address n Alphabet) (ha : a ∉ A) :
    value H c (insert a A) = value H c A + (if a ∈ wordAddresses c ∧ H a = true then 1 else 0) := by
  unfold value
  by_cases hT : a ∈ wordAddresses c ∧ H a = true
  · rw [if_pos hT]
    have : (wordAddresses c ∩ insert a A).filter (fun u => H u = true) =
        insert a ((wordAddresses c ∩ A).filter (fun u => H u = true)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, rfl | h2⟩, h3⟩
        · left; rfl
        · right; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨hT.1, Or.inl rfl⟩, hT.2⟩
        · exact ⟨⟨h1, Or.inr h2⟩, h3⟩
    rw [this, Finset.card_insert_of_notMem]
    intro h
    exact ha (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
  · rw [if_neg hT, add_zero]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, rfl | h2⟩, h3⟩
      · exact absurd ⟨h1, h3⟩ hT
      · exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, Or.inr h2⟩, h3⟩

/-- Edge masses of the threshold events through the fresh step. -/
lemma edge_mass_val {w : ℕ} (B : BranchingProgram n Alphabet w)
    (t : Fin (Fintype.card (Address n Alphabet))) (A : Finset (Address n Alphabet))
    (hA : A.card = t.val) (a : Address n Alphabet) (ha : a ∉ A) (v : Fin w) (b : Bool)
    (c : Word n Alphabet) (j : ℕ) :
    streamProbability (fun ω => B.edgeEvent t (v, (a, b)) (insert a A) ω ∧
        j ≤ value ω.1 c (insert a A)) *
      (2 * ((Fintype.card (Address n Alphabet) : ℝ) - t.val)) =
    streamProbability (fun ω => B.vertexEvent t v A ω ∧
      j - (if a ∈ wordAddresses c ∧ b = true then 1 else 0) ≤ value ω.1 c A) := by
  set δ : ℕ := if a ∈ wordAddresses c ∧ b = true then 1 else 0 with hδ
  have hQ : ∀ H H' : Oracle n Alphabet, (∀ u ∈ A, H u = H' u) →
      (j - δ ≤ value H c A ↔ j - δ ≤ value H' c A) := by
    intro H H' hHH
    have : value H c A = value H' c A := by
      unfold value
      congr 1
      apply Finset.filter_congr
      intro u hu
      rw [hHH u (Finset.mem_inter.mp hu).2]
    rw [this]
  have h := kf B t A hA v (fun H => j - δ ≤ value H c A) hQ a ha b
  rw [← h]
  congr 1
  apply sp_congr
  intro ω
  rw [edge_iff B t A a ha v b ω, value_insert ω.1 c A a ha]
  constructor
  · rintro ⟨⟨hv, hpa, hb⟩, hx⟩
    refine ⟨hv, ?_, hpa, hb⟩
    rw [hb] at hx
    show j - δ ≤ value ω.1 c A
    rw [hδ]
    split_ifs at hx ⊢ <;> omega
  · rintro ⟨hv, hx, hpa, hb⟩
    refine ⟨⟨hv, hpa, hb⟩, ?_⟩
    rw [hb]
    change j - δ ≤ value ω.1 c A at hx
    rw [hδ] at hx
    split_ifs at hx ⊢ <;> omega

lemma beta_nat (m k : ℕ) : beta m (k : ℤ) = (m.choose k : ℝ) / 2 ^ m := by
  unfold beta
  split_ifs with h
  · simp
  · have hk : m < k := by
      by_contra hk
      exact h ⟨by positivity, by exact_mod_cast not_lt.mp hk⟩
    rw [Nat.choose_eq_zero_of_lt hk]; simp

lemma beta_neg (m : ℕ) (r : ℤ) (hr : r < 0) : beta m r = 0 := by
  unfold beta
  rw [if_neg (fun h => by omega)]

lemma beta_nonneg (m : ℕ) (r : ℤ) : 0 ≤ beta m r := by
  unfold beta
  split_ifs <;> positivity

lemma beta_pascal (m : ℕ) (r : ℤ) : beta (m + 1) r = (beta m r + beta m (r - 1)) / 2 := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [beta_neg _ _ hr, beta_neg _ _ hr, beta_neg _ _ (by omega)]; simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k := ⟨r.toNat, (Int.toNat_of_nonneg hr).symm⟩
    rw [beta_nat, beta_nat]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [beta_neg _ _ (by norm_num)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_succ]
      ring
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by push_cast; ring
      rw [this, beta_nat, Nat.choose_succ_succ', pow_succ]
      push_cast
      field_simp
      ring

/-- Sum over a set where all terms outside a second set vanish. -/
lemma sum_le_of_zero_outside {s t : Finset ℕ} (g : ℕ → ℝ) (hg : ∀ j ∈ t, 0 ≤ g j)
    (hz : ∀ j ∈ s, j ∉ t → g j = 0) : ∑ j ∈ s, g j ≤ ∑ j ∈ t, g j := by
  have hsd := Finset.sum_sdiff (f := g) (Finset.inter_subset_left : s ∩ t ⊆ s)
  have h0 : ∑ j ∈ s \ (s ∩ t), g j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_inter] at hj
    exact hz j hj.1 (fun h => hj.2 ⟨hj.1, h⟩)
  rw [← hsd, h0, zero_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun j hj _ => hg j hj)

lemma sum_Icc_shift (g : ℕ → ℝ) (a b : ℕ) :
    ∑ j ∈ Finset.Icc (a + 1) (b + 1), g j = ∑ j ∈ Finset.Icc a b, g (j + 1) := by
  rw [← Finset.map_add_right_Icc a b 1, Finset.sum_map]
  rfl

/-- The one-codeword comparison behind (98)–(100). -/
lemma pascal_ineq (F : ℕ → ℝ) (hF0 : ∀ j, 0 ≤ F j) (k M' τ κ0 κ1 : ℕ)
    (hFk : ∀ j, k < j → F j = 0) (hκ0 : 1 ≤ κ0) (hκ : κ1 = κ0 ∨ κ1 = κ0 + 1) (hτ : 1 ≤ τ) :
    ∑ j ∈ Finset.Icc κ1 (min (k + 1) τ), beta M' ((τ : ℤ) - j) * (F j + F (j - 1)) -
      2 * ∑ j ∈ Finset.Icc κ0 (min k τ), beta (M' + 1) ((τ : ℤ) - j) * F j ≤
      beta M' ((τ : ℤ) - κ0) * F (κ0 - 1) := by
  set g1 : ℕ → ℝ := fun j => beta M' ((τ : ℤ) - j) * F j with hg1
  set g2 : ℕ → ℝ := fun j => beta M' ((τ : ℤ) - (j + 1 : ℕ)) * F j with hg2
  have hg1n : ∀ j, 0 ≤ g1 j := fun j => mul_nonneg (beta_nonneg _ _) (hF0 j)
  have hg2n : ∀ j, 0 ≤ g2 j := fun j => mul_nonneg (beta_nonneg _ _) (hF0 j)
  -- Pascal
  have hV : 2 * ∑ j ∈ Finset.Icc κ0 (min k τ), beta (M' + 1) ((τ : ℤ) - j) * F j =
      ∑ j ∈ Finset.Icc κ0 (min k τ), g1 j + ∑ j ∈ Finset.Icc κ0 (min k τ), g2 j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [beta_pascal, hg1, hg2]
    simp only
    have : ((τ : ℤ) - j - 1) = (τ : ℤ) - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; ring
  -- split W
  have hW : ∑ j ∈ Finset.Icc κ1 (min (k + 1) τ), beta M' ((τ : ℤ) - j) * (F j + F (j - 1)) =
      ∑ j ∈ Finset.Icc κ1 (min (k + 1) τ), g1 j +
        ∑ j ∈ Finset.Icc κ1 (min (k + 1) τ), beta M' ((τ : ℤ) - j) * F (j - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hg1]; ring
  -- part 1
  have h1 : ∑ j ∈ Finset.Icc κ1 (min (k + 1) τ), g1 j ≤ ∑ j ∈ Finset.Icc κ0 (min k τ), g1 j := by
    apply sum_le_of_zero_outside g1 (fun j _ => hg1n j)
    intro j hj hj'
    rw [Finset.mem_Icc] at hj hj'
    have hjk : k < j := by
      by_contra hc
      apply hj'
      refine ⟨by omega, ?_⟩
      omega
    rw [hg1]; simp only; rw [hFk j hjk, mul_zero]
  -- part 2 (shift)
  have hb : min (k + 1) τ = min k (τ - 1) + 1 := by omega
  have hshift : ∑ j ∈ Finset.Icc κ1 (min (k + 1) τ), beta M' ((τ : ℤ) - j) * F (j - 1) =
      ∑ j ∈ Finset.Icc (κ1 - 1) (min k (τ - 1)), g2 j := by
    have hκ1 : κ1 = (κ1 - 1) + 1 := by omega
    rw [hb, hκ1, sum_Icc_shift, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hg2]; simp
  have hsub : ∑ j ∈ Finset.Icc κ0 (min k (τ - 1)), g2 j ≤ ∑ j ∈ Finset.Icc κ0 (min k τ), g2 j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hg2n j)
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  have hRHS0 : 0 ≤ beta M' ((τ : ℤ) - κ0) * F (κ0 - 1) := mul_nonneg (beta_nonneg _ _) (hF0 _)
  rcases hκ with h | h
  · -- κ1 = κ0
    have h2 : ∑ j ∈ Finset.Icc (κ1 - 1) (min k (τ - 1)), g2 j ≤
        g2 (κ0 - 1) + ∑ j ∈ Finset.Icc κ0 (min k (τ - 1)), g2 j := by
      have hsub2 : Finset.Icc (κ1 - 1) (min k (τ - 1)) ⊆
          insert (κ0 - 1) (Finset.Icc κ0 (min k (τ - 1))) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_insert, Finset.mem_Icc]
        omega
      calc ∑ j ∈ Finset.Icc (κ1 - 1) (min k (τ - 1)), g2 j
          ≤ ∑ j ∈ insert (κ0 - 1) (Finset.Icc κ0 (min k (τ - 1))), g2 j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun j _ _ => hg2n j)
        _ = g2 (κ0 - 1) + ∑ j ∈ Finset.Icc κ0 (min k (τ - 1)), g2 j := by
            rw [Finset.sum_insert]
            rw [Finset.mem_Icc]; omega
    have hg2κ : g2 (κ0 - 1) = beta M' ((τ : ℤ) - κ0) * F (κ0 - 1) := by
      rw [hg2]; simp only
      congr 3
      push_cast
      rw [Nat.cast_sub hκ0]; ring
    rw [hW, hV, hshift]
    linarith
  · -- κ1 = κ0 + 1
    have h1' : ∑ j ∈ Finset.Icc (κ1 - 1) (min k (τ - 1)), g2 j ≤ ∑ j ∈ Finset.Icc κ0 (min k τ), g2 j := by
      rw [h, Nat.add_sub_cancel]; exact hsub
    rw [hW, hV, hshift]
    linarith

lemma kappa_pos (s : ℝ) (k : ℕ) : 1 ≤ surplusThreshold s k := by
  unfold surplusThreshold; omega

lemma kappa_step (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    surplusThreshold s (k + 1) = surplusThreshold s k ∨
      surplusThreshold s (k + 1) = surplusThreshold s k + 1 := by
  unfold surplusThreshold
  have h1 : ⌈(k : ℝ) / 2 + s⌉₊ ≤ ⌈((k + 1 : ℕ) : ℝ) / 2 + s⌉₊ := by
    apply Nat.ceil_mono
    push_cast
    linarith
  have h2 : ⌈((k + 1 : ℕ) : ℝ) / 2 + s⌉₊ ≤ ⌈(k : ℝ) / 2 + s⌉₊ + 1 := by
    rw [Nat.ceil_le]
    have := Nat.le_ceil ((k : ℝ) / 2 + s)
    push_cast
    linarith
  omega

lemma kappa_iff (s : ℝ) (k m : ℕ) :
    surplusThreshold s k - 1 ≤ m ↔ (k : ℝ) / 2 + s ≤ m := by
  unfold surplusThreshold
  rw [Nat.add_sub_cancel]
  exact Nat.ceil_le

lemma growth_le (n τ : ℕ) (κ : ℕ → ℕ) (k : ℕ) (hk : k < n) :
    ((n : ℝ) - k) / 2 * beta (n - k - 1) ((τ : ℤ) - (κ k : ℤ)) ≤ growthMaximum n τ κ := by
  unfold growthMaximum
  apply le_csSup
  · exact Set.Finite.bddAbove (Finset.finite_toSet _)
  · rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨k, Finset.mem_range.mpr hk, rfl⟩

lemma growth_nonneg (n τ : ℕ) (κ : ℕ → ℕ) (hn : 1 ≤ n) : 0 ≤ growthMaximum n τ κ := by
  have h := growth_le n τ κ 0 (by omega)
  have h0 : 0 ≤ ((n : ℝ) - (0:ℕ)) / 2 * beta (n - 0 - 1) ((τ : ℤ) - (κ 0 : ℤ)) := by
    apply mul_nonneg _ (beta_nonneg _ _)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp; positivity
  linarith

lemma card_restrict_eq (A : Finset (Address n Alphabet)) (c : Word n Alphabet) (H : Oracle n Alphabet) :
    (Finset.univ.filter (fun u : A => (u : Address n Alphabet) ∈ wordAddresses c ∧
        (fun u : A => H u) u = true)).card = value H c A := by
  unfold value
  rw [Finset.card_filter]
  rw [Finset.sum_coe_sort A (fun u => if u ∈ wordAddresses c ∧ H u = true then 1 else 0)]
  rw [← Finset.card_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_inter]
  tauto

/-- Lemma 25 and Proposition 9 bound the threshold-crossing posterior mass at a fixed seen set. -/
lemma high_bound {w : ℕ} (B : BranchingProgram n Alphabet w) (C : Finset (Word n Alphabet))
    (d : ℕ) (hd0 : 1 ≤ d) (hdn : d ≤ n) (hC : PairwiseAgreement C d) (s : ℝ)
    (hs : 3 * Real.sqrt (n : ℝ) ≤ s)
    (hS : log₂ (w : ℝ) ≤ s^2 / (8 * (d : ℝ)) - log₂ (C.card : ℝ)) (t : ℕ)
    (ht : t ≤ Fintype.card (Address n Alphabet)) (A : Finset (Address n Alphabet))
    (hA : A.card = t) :
    ∑ c ∈ C, ∑ v : Fin w, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
          surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) -
          2 * surplusEta n s * streamProbability (B.vertexEvent t v A)) 0
      ≤ ((n : ℝ) / ((d : ℝ) * surplusEta n s) + 1) * streamProbability (fun ω => seen ω.2 t = A) := by
  set η := surplusEta n s with hηdef
  have hη0 : 0 < η := Real.exp_pos _
  have hnR : (0:ℝ) < n := by exact_mod_cast (le_trans hd0 hdn)
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hcoef0 : 0 ≤ (n : ℝ) / ((d : ℝ) * η) := by positivity
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; exact B.start.elim0
    · exact h
  rcases Nat.eq_zero_or_pos C.card with hC0 | hCpos
  · have hCe : C = ∅ := Finset.card_eq_zero.mp hC0
    rw [hCe]
    simp only [Finset.sum_empty]
    exact mul_nonneg (by linarith) (sp_nonneg _)
  set ε : ℝ := 1 / (C.card : ℝ) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hlogε : log₂ (1 / ε) = log₂ C.card := by rw [hε, one_div_one_div]
  set D : ℝ := log₂ w + log₂ C.card with hD
  have hDle : D ≤ s^2 / (8 * (d : ℝ)) := by rw [hD]; linarith
  rw [Finset.sum_comm]
  have hprop9 := prop9 B t ht A hA ε hεpos
  rw [hlogε] at hprop9
  set bad : Fin w → Prop := fun v => 0 < streamProbability (B.vertexEvent t v A) ∧
    minEntropy (B.restrictedPosterior t v A) < (t : ℝ) - log₂ w - log₂ C.card with hbad_def
  have hsumv : ∑ v : Fin w, streamProbability (B.vertexEvent t v A) =
      streamProbability (fun ω => seen ω.2 t = A) := by
    rw [← sp_partition (fun ω => seen ω.2 t = A) (fun ω => B.state ω t)]
    rfl
  have hbadsum : (∑ v : Fin w, if bad v then streamProbability (B.vertexEvent t v A) else 0) ≤
      ε * streamProbability (fun ω => seen ω.2 t = A) := by
    rcases (sp_nonneg (fun ω : Sample n Alphabet => seen ω.2 t = A)).eq_or_lt with h0 | hpos
    · have hz : ∀ v : Fin w, streamProbability (B.vertexEvent t v A) = 0 := by
        intro v
        apply le_antisymm _ (sp_nonneg _)
        rw [h0]
        exact sp_mono (fun ω h => h.1)
      rw [← h0, mul_zero]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro v _
      split_ifs <;> simp [hz v]
    · exact (div_le_iff₀ hpos).mp hprop9
  have key : ∀ v : Fin w,
      ∑ c ∈ C, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
          surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) 0
      ≤ (n : ℝ) / ((d : ℝ) * η) * streamProbability (B.vertexEvent t v A) +
          (C.card : ℝ) * (if bad v then streamProbability (B.vertexEvent t v A) else 0) := by
    intro v
    set pv := streamProbability (B.vertexEvent t v A) with hpv
    have hp0 : 0 ≤ pv := sp_nonneg _
    have hq : ∀ c : Word n Alphabet, streamProbability (fun ω => B.vertexEvent t v A ω ∧
        surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) ≤ pv :=
      fun c => sp_mono (fun ω h => h.1)
    rcases hp0.eq_or_lt with hpz | hppos
    · have hzero : ∀ c : Word n Alphabet, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
          surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) - 2 * η * pv) 0 = 0 := by
        intro c
        have h1 := hq c
        rw [← hpz] at h1 ⊢
        rw [mul_zero, sub_zero]
        exact max_eq_right h1
      rw [Finset.sum_congr rfl (fun c _ => hzero c), Finset.sum_const_zero]
      have hs' : streamProbability (B.vertexEvent t v A) = 0 := by rw [← hpv]; exact hpz.symm
      split_ifs <;> simp [hs']
    · by_cases hb : bad v
      · rw [if_pos hb]
        have h1 : ∑ c ∈ C, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
              surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) - 2 * η * pv) 0 ≤
            ∑ c ∈ C, pv := by
          apply Finset.sum_le_sum
          intro c _
          apply max_le
          · have := hq c
            have : 0 ≤ 2 * η * pv := by positivity
            linarith
          · exact hp0
        have h2 : ∑ c ∈ C, pv = (C.card : ℝ) * pv := by
          rw [Finset.sum_const, nsmul_eq_mul]
        have h3 : 0 ≤ (n : ℝ) / ((d : ℝ) * η) * pv := mul_nonneg hcoef0 hp0
        linarith
      · rw [if_neg hb, mul_zero, add_zero]
        have hgood : (t : ℝ) - log₂ w - log₂ C.card ≤ minEntropy (B.restrictedPosterior t v A) := by
          by_contra hlt
          exact hb ⟨hppos, lt_of_not_ge hlt⟩
        have hr0 : ∀ x, 0 ≤ B.restrictedPosterior t v A x := by
          intro x
          unfold BranchingProgram.restrictedPosterior BranchingProgram.posterior
          exact div_nonneg (sp_nonneg _) hp0
        have hrsum : ∑ x, B.restrictedPosterior t v A x = 1 := by
          have := eventMass_restricted B t v A (fun _ => True)
          unfold eventMass at this
          simp only [if_true, and_true] at this
          rw [this]
          exact div_self hppos.ne'
        let X : PMF (A → Bool) := PMF.ofFintype
          (fun x => ENNReal.ofReal (B.restrictedPosterior t v A x)) (by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hr0 x), hrsum, ENNReal.ofReal_one])
        have hwX : weights X = B.restrictedPosterior t v A := by
          funext x
          unfold weights
          simp only [X, PMF.ofFintype_apply]
          exact ENNReal.toReal_ofReal (hr0 x)
        have hent : (A.card : ℝ) - D ≤ minEntropy (weights X) := by
          rw [hwX, hA, hD]
          linarith
        have h25 := (few_high_value_polynomials hd0 hdn C hC A X D s hent hs hDle).2
        have hmass : ∀ c : Word n Alphabet, highValueProbability A X c s =
            streamProbability (fun ω => B.vertexEvent t v A ω ∧
              surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) / pv := by
          intro c
          unfold highValueProbability
          rw [hwX, eventMass_restricted]
          congr 1
          apply sp_congr
          intro ω
          rw [kappa_iff]
          unfold HighValue
          rw [card_restrict_eq A c ω.1]
        calc ∑ c ∈ C, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
              surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) - 2 * η * pv) 0
            = pv * ∑ c ∈ C, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
              surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) / pv - 2 * η) 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [mul_max_div η _ _ (sp_nonneg _) (hq c)]
          _ = pv * ∑ c ∈ C, max (highValueProbability A X c s - 2 * η) 0 := by
              congr 1
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hmass c]
          _ ≤ pv * ((n : ℝ) / ((d : ℝ) * η)) := mul_le_mul_of_nonneg_left h25 hp0
          _ = (n : ℝ) / ((d : ℝ) * η) * pv := mul_comm _ _
  calc ∑ v : Fin w, ∑ c ∈ C, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
          surplusThreshold s (observedCount c A) - 1 ≤ value ω.1 c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) 0
      ≤ ∑ v : Fin w, ((n : ℝ) / ((d : ℝ) * η) * streamProbability (B.vertexEvent t v A) +
          (C.card : ℝ) * (if bad v then streamProbability (B.vertexEvent t v A) else 0)) :=
        Finset.sum_le_sum (fun v _ => key v)
    _ = (n : ℝ) / ((d : ℝ) * η) * streamProbability (fun ω => seen ω.2 t = A) +
          (C.card : ℝ) * ∑ v : Fin w, (if bad v then streamProbability (B.vertexEvent t v A) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumv]
    _ ≤ (n : ℝ) / ((d : ℝ) * η) * streamProbability (fun ω => seen ω.2 t = A) +
          (C.card : ℝ) * (ε * streamProbability (fun ω => seen ω.2 t = A)) := by
        have : (0:ℝ) ≤ C.card := Nat.cast_nonneg _
        nlinarith [hbadsum]
    _ = ((n : ℝ) / ((d : ℝ) * η) + 1) * streamProbability (fun ω => seen ω.2 t = A) := by
        rw [hε]
        have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hCpos.ne'
        field_simp

lemma reshuffle2 {ι α γ : Type*} [Fintype ι] (S : Finset α) (C : Finset γ) (I : α → γ → Finset ℕ)
    (q : ι → α → ℝ) (W : α → γ → ℕ → ℝ) (m : ι → α → γ → ℕ → ℝ) :
    ∑ i, ∑ A ∈ S, q i A * ∑ c ∈ C, ∑ j ∈ I A c, W A c j * m i A c j =
      ∑ A ∈ S, ∑ c ∈ C, ∑ j ∈ I A c, W A c j * ∑ i, q i A * m i A c j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- The fresh-step value of the edge terms for one new address. -/
lemma edge_term_gen {w : ℕ} (B : BranchingProgram n Alphabet w)
    (t : Fin (Fintype.card (Address n Alphabet))) (A : Finset (Address n Alphabet))
    (hA : A.card = t.val) (a : Address n Alphabet) (ha : a ∉ A) (c : Word n Alphabet)
    (η : ℝ) (j : ℕ) :
    ∑ v : Fin w, ∑ b : Bool,
        max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) (insert a A) ω ∧
            j ≤ value ω.1 c (insert a A)) -
          2 * η * streamProbability (B.edgeEvent t (v, (a, b)) (insert a A))) 0 =
    (∑ v : Fin w, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧ j ≤ value ω.1 c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) 0 +
      ∑ v : Fin w, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
          j - (if a ∈ wordAddresses c then 1 else 0) ≤ value ω.1 c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) 0) /
      (2 * ((Fintype.card (Address n Alphabet) : ℝ) - t.val)) := by
  set K : ℝ := (Fintype.card (Address n Alphabet) : ℝ) - t.val with hK
  have hKpos : 0 < K := by
    have := t.isLt
    rw [hK]
    have h2 : (t.val : ℝ) < Fintype.card (Address n Alphabet) := by exact_mod_cast this
    linarith
  have hP : ∀ v b, streamProbability (B.edgeEvent t (v, (a, b)) (insert a A)) =
      streamProbability (B.vertexEvent t v A) / (2 * K) := by
    intro v b
    rw [eq_div_iff (by positivity)]
    exact edge_mass B t A hA a ha v b
  have hQ : ∀ v b, streamProbability (fun ω => B.edgeEvent t (v, (a, b)) (insert a A) ω ∧
      j ≤ value ω.1 c (insert a A)) =
      streamProbability (fun ω => B.vertexEvent t v A ω ∧
        j - (if a ∈ wordAddresses c ∧ b = true then 1 else 0) ≤ value ω.1 c A) / (2 * K) := by
    intro v b
    rw [eq_div_iff (by positivity)]
    exact edge_mass_val B t A hA a ha v b c j
  simp_rw [hP, hQ]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Fintype.sum_bool]
  have e1 : ∀ x y : ℝ, max (x / (2 * K) - 2 * η * (y / (2 * K))) 0 = max (x - 2 * η * y) 0 / (2 * K) := by
    intro x y
    rw [← max_div_pos _ _ (by positivity)]
    congr 1; ring
  rw [e1, e1, ← add_div]
  congr 1
  have h1 : (if a ∈ wordAddresses c ∧ false = true then 1 else 0) = 0 := by simp
  have h2 : (if a ∈ wordAddresses c ∧ true = true then 1 else 0) =
      (if a ∈ wordAddresses c then 1 else 0) := by simp
  rw [h1, h2, Nat.sub_zero, add_comm]

lemma per_codeword (F : ℕ → ℝ) (hF0 : ∀ j, 0 ≤ F j) (n k τ : ℕ) (hkn : k ≤ n)
    (hFk : ∀ j, k < j → F j = 0) (κ : ℕ → ℕ) (hκ1 : ∀ k, 1 ≤ κ k)
    (hκs : ∀ k, κ (k + 1) = κ k ∨ κ (k + 1) = κ k + 1) (hτ : 1 ≤ τ) (K : ℝ) (hK : 0 < K)
    (Nin Nout : ℝ) (hNin : Nin = (n : ℝ) - k) (hNout : Nin + Nout = K) (G : ℝ)
    (hG : k < n → ((n : ℝ) - k) / 2 * beta (n - k - 1) ((τ : ℤ) - (κ k : ℤ)) ≤ G) (hG0 : 0 ≤ G) :
    Nin * (∑ j ∈ Finset.Icc (κ (k + 1)) (min (k + 1) τ),
        beta (n - (k + 1)) ((τ : ℤ) - j) * ((F j + F (j - 1)) / (2 * K))) +
      Nout * (∑ j ∈ Finset.Icc (κ k) (min k τ),
        beta (n - k) ((τ : ℤ) - j) * ((F j + F j) / (2 * K))) -
      ∑ j ∈ Finset.Icc (κ k) (min k τ), beta (n - k) ((τ : ℤ) - j) * F j ≤
      G / K * F (κ k - 1) := by
  set W := ∑ j ∈ Finset.Icc (κ (k + 1)) (min (k + 1) τ),
    beta (n - (k + 1)) ((τ : ℤ) - j) * (F j + F (j - 1)) with hWdef
  set V := ∑ j ∈ Finset.Icc (κ k) (min k τ), beta (n - k) ((τ : ℤ) - j) * F j with hVdef
  have e1 : ∑ j ∈ Finset.Icc (κ (k + 1)) (min (k + 1) τ),
      beta (n - (k + 1)) ((τ : ℤ) - j) * ((F j + F (j - 1)) / (2 * K)) = W / (2 * K) := by
    rw [hWdef, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have e2 : ∑ j ∈ Finset.Icc (κ k) (min k τ),
      beta (n - k) ((τ : ℤ) - j) * ((F j + F j) / (2 * K)) = V / K := by
    rw [hVdef, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    field_simp; ring
  rw [e1, e2]
  have hFκ0 : 0 ≤ F (κ k - 1) := hF0 _
  rcases Nat.lt_or_ge k n with hlt | hge
  · have hp := pascal_ineq F hF0 k (n - k - 1) τ (κ k) (κ (k + 1)) hFk (hκ1 k) (hκs k) hτ
    have hm1 : n - (k + 1) = n - k - 1 := by omega
    have hm3 : n - (k + 1) + 1 = n - k := by omega
    rw [← hm1, hm3] at hp
    have hGk := hG hlt
    have hkR : (k : ℝ) < n := by exact_mod_cast hlt
    have hNin0 : 0 ≤ Nin := by rw [hNin]; linarith
    have hkey : Nin * (W / (2 * K)) + Nout * (V / K) - V = Nin * (W - 2 * V) / (2 * K) := by
      have hNout' : Nout = K - Nin := by linarith
      rw [hNout']
      field_simp
      ring
    rw [hkey]
    have h1 : Nin * (W - 2 * V) ≤ Nin * (beta (n - (k + 1)) ((τ : ℤ) - (κ k : ℤ)) * F (κ k - 1)) :=
      mul_le_mul_of_nonneg_left hp hNin0
    have h2 : Nin * (beta (n - (k + 1)) ((τ : ℤ) - (κ k : ℤ)) * F (κ k - 1)) / (2 * K) =
        (((n : ℝ) - k) / 2 * beta (n - k - 1) ((τ : ℤ) - (κ k : ℤ))) / K * F (κ k - 1) := by
      rw [hNin, hm1]
      field_simp
    calc Nin * (W - 2 * V) / (2 * K)
        ≤ Nin * (beta (n - (k + 1)) ((τ : ℤ) - (κ k : ℤ)) * F (κ k - 1)) / (2 * K) := by
          apply div_le_div_of_nonneg_right h1 (by positivity)
      _ = (((n : ℝ) - k) / 2 * beta (n - k - 1) ((τ : ℤ) - (κ k : ℤ))) / K * F (κ k - 1) := h2
      _ ≤ G / K * F (κ k - 1) := by
          apply mul_le_mul_of_nonneg_right _ hFκ0
          exact div_le_div_of_nonneg_right hGk hK.le
  · have hkn' : k = n := le_antisymm hkn hge
    have hNin0 : Nin = 0 := by rw [hNin, hkn']; ring
    have hNout' : Nout = K := by linarith
    rw [hNin0, hNout', zero_mul, zero_add, mul_div_cancel₀ _ hK.ne', sub_self]
    exact mul_nonneg (div_nonneg hG0 hK.le) hFκ0

end L26

open L26

theorem solution {n d w : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hd0 : 1 ≤ d) (hdn : d ≤ n) (C : Finset (Word n Alphabet))
    (hC : PairwiseAgreement C d) (s : ℝ)
    (hs : 3 * Real.sqrt (n : ℝ) ≤ s) (hη : surplusEta n s < 1/2)
    (B : BranchingProgram n Alphabet w) (τ : ℕ) (hτ0 : 1 ≤ τ) (hτn : τ ≤ n)
    (hS : log₂ (w : ℝ) ≤ s^2 / (8 * (d : ℝ)) - log₂ (C.card : ℝ))
    (t : Fin (Fintype.card (Address n Alphabet))) :
    edgePotential B C (surplusEta n s) (surplusThreshold s) τ t -
        vertexPotential B C (surplusEta n s) (surplusThreshold s) τ t.val ≤
      (((n : ℝ) / ((d : ℝ) * surplusEta n s) + 1) /
        ((Fintype.card (Address n Alphabet) : ℝ) - t.val)) *
        growthMaximum n τ (surplusThreshold s) := by
  have hn1 : 1 ≤ n := le_trans hd0 hdn
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  set η := surplusEta n s with hηdef
  have hη0 : 0 < η := Real.exp_pos _
  set κ := surplusThreshold s with hκdef
  set K : ℝ := (Fintype.card (Address n Alphabet) : ℝ) - t.val with hK
  have hKpos : 0 < K := by
    have := t.isLt
    rw [hK]
    have h2 : (t.val : ℝ) < Fintype.card (Address n Alphabet) := by exact_mod_cast this
    linarith
  set G := growthMaximum n τ κ with hGdef
  have hG0 : 0 ≤ G := growth_nonneg n τ κ hn1
  set Fv : Finset (Address n Alphabet) → Word n Alphabet → ℕ → ℝ := fun A c j =>
    ∑ v : Fin w, max (streamProbability (fun ω => B.vertexEvent t.val v A ω ∧ j ≤ value ω.1 c A) -
      2 * η * streamProbability (B.vertexEvent t.val v A)) 0 with hFv
  have hFv0 : ∀ A c j, 0 ≤ Fv A c j := fun A c j =>
    Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hFvk : ∀ A c j, observedCount c A < j → Fv A c j = 0 := by
    intro A c j hj
    simp only [hFv]
    apply Finset.sum_eq_zero
    intro v _
    have h0 : streamProbability (fun ω => B.vertexEvent t.val v A ω ∧ j ≤ value ω.1 c A) = 0 := by
      rw [← (sp_false (n := n) (Alphabet := Alphabet))]
      apply sp_congr
      intro ω
      constructor
      · rintro ⟨_, hjv⟩
        have := value_le_observed ω.1 c A
        omega
      · intro h; exact h.elim
    rw [h0]
    apply max_eq_right
    have : 0 ≤ 2 * η * streamProbability (B.vertexEvent t.val v A) := by
      have := sp_nonneg (B.vertexEvent t.val v A); positivity
    linarith
  -- the vertex potential
  have hV : vertexPotential B C η κ τ t.val =
      ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val, ∑ c ∈ C,
        ∑ j ∈ Finset.Icc (κ (observedCount c A)) (min (observedCount c A) τ),
          beta (n - observedCount c A) ((τ : ℤ) - (j : ℤ)) * Fv A c j := by
    unfold vertexPotential
    rw [reshuffle2 (Finset.univ.powersetCard t.val) C
      (fun A c => Finset.Icc (κ (observedCount c A)) (min (observedCount c A) τ))
      (fun v A => streamProbability (B.vertexEvent t.val v A))
      (fun A c j => beta (n - observedCount c A) ((τ : ℤ) - (j : ℤ)))
      (fun v A c j => max (B.posterior t.val v A (fun H => j ≤ value H c A) - 2 * η) 0)]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact mul_max_div η _ _ (sp_nonneg _) (sp_mono (fun ω h => h.1))
  -- the edge potential, through the fresh step
  have hE : edgePotential B C η κ τ t =
      ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val, ∑ c ∈ C, ∑ a ∈ Aᶜ,
        ∑ j ∈ Finset.Icc (κ (observedCount c (insert a A))) (min (observedCount c (insert a A)) τ),
          beta (n - observedCount c (insert a A)) ((τ : ℤ) - (j : ℤ)) *
            ((Fv A c j + Fv A c (j - (if a ∈ wordAddresses c then 1 else 0))) / (2 * K)) := by
    unfold edgePotential
    rw [reshuffle2 (Finset.univ.powersetCard (t.val + 1)) C
      (fun A c => Finset.Icc (κ (observedCount c A)) (min (observedCount c A) τ))
      (fun e A => streamProbability (B.edgeEvent t e A))
      (fun A c j => beta (n - observedCount c A) ((τ : ℤ) - (j : ℤ)))
      (fun e A c j => max (B.edgePosterior t e A (fun H => j ≤ value H c A) - 2 * η) 0)]
    have hstep1 : ∀ (A' : Finset (Address n Alphabet)) (c : Word n Alphabet) (j : ℕ),
        (∑ e : Fin w × Input n Alphabet, streamProbability (B.edgeEvent t e A') *
          max (B.edgePosterior t e A' (fun H => j ≤ value H c A') - 2 * η) 0) =
        ∑ a ∈ A', ∑ v : Fin w, ∑ b : Bool,
          max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
              j ≤ value ω.1 c A') -
            2 * η * streamProbability (B.edgeEvent t (v, (a, b)) A')) 0 := by
      intro A' c j
      have hterm : ∀ e : Fin w × Input n Alphabet, streamProbability (B.edgeEvent t e A') *
          max (B.edgePosterior t e A' (fun H => j ≤ value H c A') - 2 * η) 0 =
          max (streamProbability (fun ω => B.edgeEvent t e A' ω ∧ j ≤ value ω.1 c A') -
            2 * η * streamProbability (B.edgeEvent t e A')) 0 := by
        intro e
        exact mul_max_div η _ _ (sp_nonneg _) (sp_mono (fun ω h => h.1))
      rw [Finset.sum_congr rfl (fun e _ => hterm e)]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (α₁ := Address n Alphabet) (α₂ := Bool)]
      rw [Finset.sum_comm]
      symm
      apply Finset.sum_subset (Finset.subset_univ A')
      intro a _ ha
      apply Finset.sum_eq_zero
      intro v _
      apply Finset.sum_eq_zero
      intro b _
      have h1 : streamProbability (B.edgeEvent t (v, (a, b)) A') = 0 := by
        rw [← (sp_false (n := n) (Alphabet := Alphabet))]
        exact sp_congr (fun ω => ⟨fun h => edge_empty B t A' a ha v b ω h, fun h => h.elim⟩)
      have h2 : streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
          j ≤ value ω.1 c A') = 0 := by
        rw [← (sp_false (n := n) (Alphabet := Alphabet))]
        exact sp_congr (fun ω => ⟨fun h => edge_empty B t A' a ha v b ω h.1, fun h => h.elim⟩)
      rw [h1, h2]
      simp
    simp_rw [hstep1]
    have hstep2 : ∀ A' : Finset (Address n Alphabet),
        (∑ c ∈ C, ∑ j ∈ Finset.Icc (κ (observedCount c A')) (min (observedCount c A') τ),
          beta (n - observedCount c A') ((τ : ℤ) - (j : ℤ)) * ∑ a ∈ A', ∑ v : Fin w, ∑ b : Bool,
            max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
                j ≤ value ω.1 c A') -
              2 * η * streamProbability (B.edgeEvent t (v, (a, b)) A')) 0) =
        ∑ a ∈ A', ∑ c ∈ C, ∑ j ∈ Finset.Icc (κ (observedCount c A')) (min (observedCount c A') τ),
          beta (n - observedCount c A') ((τ : ℤ) - (j : ℤ)) * ∑ v : Fin w, ∑ b : Bool,
            max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
                j ≤ value ω.1 c A') -
              2 * η * streamProbability (B.edgeEvent t (v, (a, b)) A')) 0 := by
      intro A'
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
    simp_rw [hstep2]
    rw [reindex t.val (fun A' a => ∑ c ∈ C,
      ∑ j ∈ Finset.Icc (κ (observedCount c A')) (min (observedCount c A') τ),
        beta (n - observedCount c A') ((τ : ℤ) - (j : ℤ)) * ∑ v : Fin w, ∑ b : Bool,
          max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
              j ≤ value ω.1 c A') -
            2 * η * streamProbability (B.edgeEvent t (v, (a, b)) A')) 0)]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_compl] at ha
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact edge_term_gen B t A hA.2 a ha c η j
  have hcardT : ∀ c : Word n Alphabet, (wordAddresses c).card = n := by
    intro c
    unfold wordAddresses
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hperAc : ∀ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val, ∀ c ∈ C,
      (∑ a ∈ Aᶜ,
        ∑ j ∈ Finset.Icc (κ (observedCount c (insert a A))) (min (observedCount c (insert a A)) τ),
          beta (n - observedCount c (insert a A)) ((τ : ℤ) - (j : ℤ)) *
            ((Fv A c j + Fv A c (j - (if a ∈ wordAddresses c then 1 else 0))) / (2 * K))) -
      ∑ j ∈ Finset.Icc (κ (observedCount c A)) (min (observedCount c A) τ),
          beta (n - observedCount c A) ((τ : ℤ) - (j : ℤ)) * Fv A c j ≤
      G / K * Fv A c (κ (observedCount c A) - 1) := by
    intro A hA c _
    rw [Finset.mem_powersetCard] at hA
    set k := observedCount c A with hk
    have hkn : k ≤ n := by
      have h1 : (wordAddresses c ∩ A).card ≤ (wordAddresses c).card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [hcardT c] at h1
      rw [hk]; exact h1
    rw [← Finset.sum_filter_add_sum_filter_not Aᶜ (fun a => a ∈ wordAddresses c)]
    have hin : ∀ a ∈ Aᶜ.filter (fun a => a ∈ wordAddresses c),
        (∑ j ∈ Finset.Icc (κ (observedCount c (insert a A))) (min (observedCount c (insert a A)) τ),
          beta (n - observedCount c (insert a A)) ((τ : ℤ) - (j : ℤ)) *
            ((Fv A c j + Fv A c (j - (if a ∈ wordAddresses c then 1 else 0))) / (2 * K))) =
        ∑ j ∈ Finset.Icc (κ (k + 1)) (min (k + 1) τ),
          beta (n - (k + 1)) ((τ : ℤ) - (j : ℤ)) * ((Fv A c j + Fv A c (j - 1)) / (2 * K)) := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_compl] at ha
      have hk' : observedCount c (insert a A) = k + 1 := by
        have := observedCount_insert c A a ha.1
        rw [if_pos ha.2] at this
        omega
      rw [hk', if_pos ha.2]
    have hout : ∀ a ∈ Aᶜ.filter (fun a => ¬ a ∈ wordAddresses c),
        (∑ j ∈ Finset.Icc (κ (observedCount c (insert a A))) (min (observedCount c (insert a A)) τ),
          beta (n - observedCount c (insert a A)) ((τ : ℤ) - (j : ℤ)) *
            ((Fv A c j + Fv A c (j - (if a ∈ wordAddresses c then 1 else 0))) / (2 * K))) =
        ∑ j ∈ Finset.Icc (κ k) (min k τ),
          beta (n - k) ((τ : ℤ) - (j : ℤ)) * ((Fv A c j + Fv A c j) / (2 * K)) := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_compl] at ha
      have hk' : observedCount c (insert a A) = k := by
        have := observedCount_insert c A a ha.1
        rw [if_neg ha.2] at this
        omega
      rw [hk', if_neg ha.2]
      simp only [Nat.sub_zero]
    rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    have hfil : Aᶜ.filter (fun a => a ∈ wordAddresses c) = wordAddresses c \ A := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    have hNin : (((Aᶜ.filter (fun a => a ∈ wordAddresses c)).card : ℕ) : ℝ) = (n : ℝ) - k := by
      rw [hfil]
      have h1 : (wordAddresses c \ A).card + (wordAddresses c ∩ A).card = n := by
        rw [Finset.card_sdiff_add_card_inter, hcardT]
      have h2 : (wordAddresses c ∩ A).card = k := by rw [hk]; rfl
      have h3 : (((wordAddresses c \ A).card : ℕ) : ℝ) + k = n := by
        rw [← h2]; exact_mod_cast h1
      linarith
    have hNout : (((Aᶜ.filter (fun a => a ∈ wordAddresses c)).card : ℕ) : ℝ) +
        (((Aᶜ.filter (fun a => ¬ a ∈ wordAddresses c)).card : ℕ) : ℝ) = K := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Aᶜ)
        (fun a => a ∈ wordAddresses c)
      have h2 : ((Aᶜ).card : ℝ) = K := by
        rw [Finset.card_compl, hA.2, hK]
        rw [Nat.cast_sub (by rw [← hA.2]; exact Finset.card_le_univ A)]
      rw [← h2]
      exact_mod_cast h1
    exact per_codeword (Fv A c) (hFv0 A c) n k τ hkn (hFvk A c) κ (kappa_pos s) (kappa_step s hs0)
      hτ0 K hKpos _ _ hNin hNout G (fun hlt => growth_le n τ κ k hlt) hG0
  have hhigh : ∀ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
      ∑ c ∈ C, Fv A c (κ (observedCount c A) - 1) ≤
        ((n : ℝ) / ((d : ℝ) * η) + 1) * streamProbability (fun ω => seen ω.2 t.val = A) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    exact high_bound B C d hd0 hdn hC s hs hS t.val t.isLt.le A hA.2
  have hsumPr : ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
      streamProbability (fun ω => seen ω.2 t.val = A) ≤ 1 := by
    calc ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
          streamProbability (fun ω => seen ω.2 t.val = A)
        ≤ ∑ A : Finset (Address n Alphabet), streamProbability (fun ω => seen ω.2 t.val = A) :=
          Finset.sum_le_univ_sum_of_nonneg (fun A => sp_nonneg _)
      _ = streamProbability (fun _ : Sample n Alphabet => True) := by
          rw [← sp_partition (fun _ : Sample n Alphabet => True) (fun ω => seen ω.2 t.val)]
          refine Finset.sum_congr rfl fun A _ => ?_
          exact sp_congr (fun ω => by simp [eq_comm])
      _ ≤ 1 := sp_le_one _
  have hcoef : 0 ≤ (n : ℝ) / ((d : ℝ) * η) + 1 := by
    have : 0 ≤ (n : ℝ) / ((d : ℝ) * η) := by positivity
    linarith
  have hGK : 0 ≤ G / K := div_nonneg hG0 hKpos.le
  rw [hE, hV, ← Finset.sum_sub_distrib]
  calc ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
        ((∑ c ∈ C, ∑ a ∈ Aᶜ,
          ∑ j ∈ Finset.Icc (κ (observedCount c (insert a A))) (min (observedCount c (insert a A)) τ),
            beta (n - observedCount c (insert a A)) ((τ : ℤ) - (j : ℤ)) *
              ((Fv A c j + Fv A c (j - (if a ∈ wordAddresses c then 1 else 0))) / (2 * K))) -
        ∑ c ∈ C, ∑ j ∈ Finset.Icc (κ (observedCount c A)) (min (observedCount c A) τ),
          beta (n - observedCount c A) ((τ : ℤ) - (j : ℤ)) * Fv A c j)
      = ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val, ∑ c ∈ C,
        ((∑ a ∈ Aᶜ,
          ∑ j ∈ Finset.Icc (κ (observedCount c (insert a A))) (min (observedCount c (insert a A)) τ),
            beta (n - observedCount c (insert a A)) ((τ : ℤ) - (j : ℤ)) *
              ((Fv A c j + Fv A c (j - (if a ∈ wordAddresses c then 1 else 0))) / (2 * K))) -
        ∑ j ∈ Finset.Icc (κ (observedCount c A)) (min (observedCount c A) τ),
          beta (n - observedCount c A) ((τ : ℤ) - (j : ℤ)) * Fv A c j) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val, ∑ c ∈ C,
          G / K * Fv A c (κ (observedCount c A) - 1) :=
        Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun c hc => hperAc A hA c hc
    _ = G / K * ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
          ∑ c ∈ C, Fv A c (κ (observedCount c A) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
    _ ≤ G / K * ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
          ((n : ℝ) / ((d : ℝ) * η) + 1) * streamProbability (fun ω => seen ω.2 t.val = A) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hhigh) hGK
    _ ≤ G / K * ((n : ℝ) / ((d : ℝ) * η) + 1) := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hGK
        calc ((n : ℝ) / ((d : ℝ) * η) + 1) *
              ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
                streamProbability (fun ω => seen ω.2 t.val = A)
            ≤ ((n : ℝ) / ((d : ℝ) * η) + 1) * 1 := mul_le_mul_of_nonneg_left hsumPr hcoef
          _ = (n : ℝ) / ((d : ℝ) * η) + 1 := mul_one _
    _ = (((n : ℝ) / ((d : ℝ) * η) + 1) / K) * G := by ring
