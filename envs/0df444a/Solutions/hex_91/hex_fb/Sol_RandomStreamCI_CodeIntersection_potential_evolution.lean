-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.potential_evolution
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:50:32.046697+00:00
-- url     : https://prove2.me/submissions/ac4f706a-dcb0-457c-aea4-ce8aa745911f

import Definitions.hex_be.hex_81.Def_RandomStreamCI_CodeIntersection_Potential
import Theorems.hex_21.hex_9a.Thm_RandomStreamCI_CodeIntersection_strong_candidates
import Theorems.hex_8e.hex_98.Thm_RandomStreamCI_CodeIntersection_conditional_min_entropy

noncomputable section

open RandomStreamCI.CodeIntersection
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace L17

variable {n : ℕ} {Alphabet : Type} [Fintype Alphabet]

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
lemma edge_term {w : ℕ} (B : BranchingProgram n Alphabet w)
    (t : Fin (Fintype.card (Address n Alphabet))) (A : Finset (Address n Alphabet))
    (hA : A.card = t.val) (a : Address n Alphabet) (ha : a ∉ A) (c : Word n Alphabet)
    (η : ℝ) (hη : 0 ≤ η) :
    (2 : ℝ) ^ (-((n : ℝ) - (observedCount c (insert a A) : ℝ))) *
      ∑ v : Fin w, ∑ b : Bool,
        max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) (insert a A) ω ∧
            value ω.1 c (insert a A) = observedCount c (insert a A)) -
          2 * η * streamProbability (B.edgeEvent t (v, (a, b)) (insert a A))) 0 =
    (2 : ℝ) ^ (-((n : ℝ) - (observedCount c A : ℝ))) *
      (∑ v : Fin w, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
            value ω.1 c A = observedCount c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) 0) /
        ((Fintype.card (Address n Alphabet) : ℝ) - t.val) := by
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
      value ω.1 c (insert a A) = observedCount c (insert a A)) =
      (if (a ∈ wordAddresses c → b = true) then
        streamProbability (fun ω => B.vertexEvent t v A ω ∧ value ω.1 c A = observedCount c A)
      else 0) / (2 * K) := by
    intro v b
    rw [eq_div_iff (by positivity)]
    exact edge_mass_X B t A hA a ha v b c
  simp_rw [hP, hQ]
  have hk := observedCount_insert c A a ha
  by_cases hT : a ∈ wordAddresses c
  · rw [if_pos hT] at hk
    have hk' : (observedCount c (insert a A) : ℝ) = observedCount c A + 1 := by exact_mod_cast hk
    rw [hk']
    have hw : (2 : ℝ) ^ (-((n : ℝ) - ((observedCount c A : ℝ) + 1))) =
        (2 : ℝ) ^ (-((n : ℝ) - (observedCount c A : ℝ))) * 2 := by
      rw [show -((n : ℝ) - ((observedCount c A : ℝ) + 1)) =
          -((n : ℝ) - (observedCount c A : ℝ)) + 1 by ring,
        Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    rw [hw]
    have hv : ∀ v : Fin w, 2 * ∑ b : Bool,
        max ((if (a ∈ wordAddresses c → b = true) then
          streamProbability (fun ω => B.vertexEvent t v A ω ∧ value ω.1 c A = observedCount c A)
          else 0) / (2 * K) - 2 * η * (streamProbability (B.vertexEvent t v A) / (2 * K))) 0 =
        max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
            value ω.1 c A = observedCount c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) 0 / K := by
      intro v
      rw [Fintype.sum_bool]
      simp only [hT, true_implies, if_true, if_false]
      have hp0 : 0 ≤ streamProbability (B.vertexEvent t v A) := sp_nonneg _
      have hfalse : max ((0 : ℝ) / (2 * K) - 2 * η * (streamProbability (B.vertexEvent t v A) /
          (2 * K))) 0 = 0 := by
        apply max_eq_right
        have : 0 ≤ 2 * η * (streamProbability (B.vertexEvent t v A) / (2 * K)) := by positivity
        linarith [zero_div (2 * K)]
      have hfalse' : (false = true) = False := by simp
      simp only [hfalse', if_false] at *
      rw [hfalse, add_zero]
      have h1 : streamProbability (fun ω => B.vertexEvent t v A ω ∧
            value ω.1 c A = observedCount c A) / (2 * K) -
          2 * η * (streamProbability (B.vertexEvent t v A) / (2 * K)) =
          (streamProbability (fun ω => B.vertexEvent t v A ω ∧
            value ω.1 c A = observedCount c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) / (2 * K) := by ring
      rw [h1, max_div_pos _ _ (by positivity)]
      field_simp
    calc (2 : ℝ) ^ (-((n : ℝ) - (observedCount c A : ℝ))) * 2 * _
        = (2 : ℝ) ^ (-((n : ℝ) - (observedCount c A : ℝ))) * ∑ v : Fin w, (2 * ∑ b : Bool,
          max ((if (a ∈ wordAddresses c → b = true) then
            streamProbability (fun ω => B.vertexEvent t v A ω ∧ value ω.1 c A = observedCount c A)
            else 0) / (2 * K) - 2 * η * (streamProbability (B.vertexEvent t v A) / (2 * K))) 0) := by
          rw [mul_assoc, Finset.mul_sum]
      _ = _ := by
          simp_rw [hv]
          rw [← Finset.sum_div, mul_div_assoc]
  · rw [if_neg hT] at hk
    have hk' : (observedCount c (insert a A) : ℝ) = observedCount c A := by exact_mod_cast hk
    rw [hk']
    have hv : ∀ v : Fin w, ∑ b : Bool,
        max ((if (a ∈ wordAddresses c → b = true) then
          streamProbability (fun ω => B.vertexEvent t v A ω ∧ value ω.1 c A = observedCount c A)
          else 0) / (2 * K) - 2 * η * (streamProbability (B.vertexEvent t v A) / (2 * K))) 0 =
        max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
            value ω.1 c A = observedCount c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) 0 / K := by
      intro v
      rw [Fintype.sum_bool]
      simp only [hT, false_implies, if_true]
      have h1 : streamProbability (fun ω => B.vertexEvent t v A ω ∧
            value ω.1 c A = observedCount c A) / (2 * K) -
          2 * η * (streamProbability (B.vertexEvent t v A) / (2 * K)) =
          (streamProbability (fun ω => B.vertexEvent t v A ω ∧
            value ω.1 c A = observedCount c A) -
          2 * η * streamProbability (B.vertexEvent t v A)) / (2 * K) := by ring
      rw [h1, max_div_pos _ _ (by positivity)]
      field_simp
      ring
    simp_rw [hv]
    rw [← Finset.sum_div, mul_div_assoc]

/-- Reindexing `(A', a ∈ A')` with `|A'| = t+1` by `(A, a ∉ A)` with `|A| = t`. -/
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

lemma crossing_bound {w : ℕ} (B : BranchingProgram n Alphabet w) (C : Finset (Word n Alphabet))
    (ρ ℓ L γ η : ℝ) (hC : ListRecoverable C ρ ℓ L) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hη2 : η < 1 / 2) (hspace : log₂ w ≤ (1 - γ) * ℓ - log₂ C.card - log₂ (1 / η)) (t : ℕ)
    (ht : t ≤ Fintype.card (Address n Alphabet)) (A : Finset (Address n Alphabet))
    (hA : A.card = t) :
    ∑ c ∈ C.filter (fun c => (observedCount c A : ℤ) = crossingThreshold n ρ γ η - 1),
      ∑ v : Fin w, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
          value ω.1 c A = observedCount c A) - 2 * η * streamProbability (B.vertexEvent t v A)) 0
      ≤ (L + 1) * streamProbability (fun ω => seen ω.2 t = A) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; exact B.start.elim0
    · exact h
  have hlogw : 0 ≤ log₂ w := Real.logb_nonneg (by norm_num) (by exact_mod_cast hw1)
  have hlogC : 0 ≤ log₂ C.card := by
    rcases Nat.eq_zero_or_pos C.card with h | h
    · rw [h]; simp [log₂]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  have hlogη : 0 < log₂ (1 / η) := by
    unfold log₂
    apply Real.logb_pos (by norm_num)
    rw [lt_one_div (by norm_num) hη]
    linarith
  have hℓ : 0 < ℓ := by
    have h1 : 0 < (1 - γ) * ℓ := by linarith
    by_contra hneg
    push Not at hneg
    have : (1 - γ) * ℓ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    linarith
  have hL0 : 0 ≤ L := by
    have := hC (fun _ => ∅) (by simp; exact hℓ.le)
    exact le_trans (Nat.cast_nonneg _) this
  rcases Nat.eq_zero_or_pos C.card with hC0 | hCpos
  · have hCe : C = ∅ := Finset.card_eq_zero.mp hC0
    rw [hCe]
    simp only [Finset.filter_empty, Finset.sum_empty]
    exact mul_nonneg (by linarith) (sp_nonneg _)
  set ε : ℝ := 1 / (C.card : ℝ) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hlogε : log₂ (1 / ε) = log₂ C.card := by rw [hε, one_div_one_div]
  set D : ℝ := log₂ w + log₂ C.card with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hbudget : (D + log₂ (1 / η)) / (1 - γ) ≤ ℓ := by
    rw [div_le_iff₀ (by linarith)]
    rw [hD]
    linarith
  rw [Finset.sum_comm]
  -- the bad vertices (Proposition 9)
  have hprop9 := conditional_min_entropy B t ht A hA ε hεpos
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
  -- the per-vertex estimate
  have key : ∀ v : Fin w,
      ∑ c ∈ C.filter (fun c => (observedCount c A : ℤ) = crossingThreshold n ρ γ η - 1),
        max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
          value ω.1 c A = observedCount c A) - 2 * η * streamProbability (B.vertexEvent t v A)) 0
      ≤ L * streamProbability (B.vertexEvent t v A) +
          (C.card : ℝ) * (if bad v then streamProbability (B.vertexEvent t v A) else 0) := by
    intro v
    set pv := streamProbability (B.vertexEvent t v A) with hpv
    have hp0 : 0 ≤ pv := sp_nonneg _
    have hq : ∀ c : Word n Alphabet, streamProbability (fun ω => B.vertexEvent t v A ω ∧
        value ω.1 c A = observedCount c A) ≤ pv := fun c => sp_mono (fun ω h => h.1)
    rcases hp0.eq_or_lt with hpz | hppos
    · have hzero : ∀ c : Word n Alphabet, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
          value ω.1 c A = observedCount c A) - 2 * η * pv) 0 = 0 := by
        intro c
        have h1 := hq c
        rw [← hpz] at h1 ⊢
        have h2 := sp_nonneg (fun ω => B.vertexEvent t v A ω ∧ value ω.1 c A = observedCount c A)
        rw [mul_zero, sub_zero]
        exact max_eq_right h1
      rw [Finset.sum_congr rfl (fun c _ => hzero c), Finset.sum_const_zero]
      have hs : streamProbability (B.vertexEvent t v A) = 0 := by rw [← hpv]; exact hpz.symm
      split_ifs <;> simp [hs]
    · by_cases hb : bad v
      · rw [if_pos hb]
        have h1 : ∑ c ∈ C.filter (fun c => (observedCount c A : ℤ) = crossingThreshold n ρ γ η - 1),
            max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
              value ω.1 c A = observedCount c A) - 2 * η * pv) 0 ≤
            ∑ c ∈ C.filter (fun c => (observedCount c A : ℤ) = crossingThreshold n ρ γ η - 1),
              pv := by
          apply Finset.sum_le_sum
          intro c _
          apply max_le
          · have := hq c
            have : 0 ≤ 2 * η * pv := by positivity
            linarith
          · exact hp0
        have h2 : ∑ c ∈ C.filter (fun c => (observedCount c A : ℤ) = crossingThreshold n ρ γ η - 1),
            pv ≤ (C.card : ℝ) * pv := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hp0
          exact_mod_cast Finset.card_filter_le _ _
        have h3 : 0 ≤ L * pv := mul_nonneg hL0 hp0
        linarith
      · rw [if_neg hb, mul_zero, add_zero]
        have hgood : (t : ℝ) - log₂ w - log₂ C.card ≤ minEntropy (B.restrictedPosterior t v A) := by
          by_contra hlt
          push Not at hlt
          exact hb ⟨hppos, hlt⟩
        -- the posterior as a probability mass function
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
        have h16 := strong_candidates C ρ ℓ L hC A X γ η D hγ hγ1 hη hη2 hD0 hent hbudget
        rw [hwX] at h16
        -- the crossing codewords are strong
        have hsub : C.filter (fun c => (observedCount c A : ℤ) = crossingThreshold n ρ γ η - 1) ⊆
            C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)) := by
          intro c hc
          rw [Finset.mem_filter] at hc ⊢
          refine ⟨hc.1, ?_⟩
          have h1 := hc.2
          unfold crossingThreshold at h1
          have h2 : (observedCount c A : ℤ) = ⌈ρ * n + log₂ (1 / η) / γ⌉ := by linarith
          have h3 : ρ * n + log₂ (1 / η) / γ ≤ (⌈ρ * n + log₂ (1 / η) / γ⌉ : ℝ) := Int.le_ceil _
          rw [← h2] at h3
          exact_mod_cast h3
        have hmass : ∀ c : Word n Alphabet,
            eventMass (B.restrictedPosterior t v A)
              (fun x => ∀ u : A, u.val ∈ wordAddresses c → x u = true) =
            streamProbability (fun ω => B.vertexEvent t v A ω ∧
              value ω.1 c A = observedCount c A) / pv := by
          intro c
          rw [eventMass_restricted]
          congr 1
          apply sp_congr
          intro ω
          rw [value_eq_iff]
          constructor
          · rintro ⟨hv, h⟩
            refine ⟨hv, fun u hu => ?_⟩
            exact h ⟨u, (Finset.mem_inter.mp hu).2⟩ (Finset.mem_inter.mp hu).1
          · rintro ⟨hv, h⟩
            exact ⟨hv, fun u hu => h u.val (Finset.mem_inter.mpr ⟨hu, u.property⟩)⟩
        calc ∑ c ∈ C.filter (fun c => (observedCount c A : ℤ) = crossingThreshold n ρ γ η - 1),
              max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
                value ω.1 c A = observedCount c A) - 2 * η * pv) 0
            = pv * ∑ c ∈ C.filter (fun c => (observedCount c A : ℤ) =
                crossingThreshold n ρ γ η - 1),
                max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
                  value ω.1 c A = observedCount c A) / pv - 2 * η) 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [mul_max_div η _ _ (sp_nonneg _) (hq c)]
          _ ≤ pv * ∑ c ∈ C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)),
                max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
                  value ω.1 c A = observedCount c A) / pv - 2 * η) 0 := by
              apply mul_le_mul_of_nonneg_left _ hp0
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro c _ _
              exact le_max_right _ _
          _ = pv * ∑ c ∈ C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)),
                max (eventMass (B.restrictedPosterior t v A)
                  (fun x => ∀ u : A, u.val ∈ wordAddresses c → x u = true) - 2 * η) 0 := by
              congr 1
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hmass c]
          _ ≤ pv * L := mul_le_mul_of_nonneg_left h16 hp0
          _ = L * pv := mul_comm _ _
  calc ∑ v : Fin w,
        ∑ c ∈ C.filter (fun c => (observedCount c A : ℤ) = crossingThreshold n ρ γ η - 1),
          max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
            value ω.1 c A = observedCount c A) - 2 * η * streamProbability (B.vertexEvent t v A)) 0
      ≤ ∑ v : Fin w, (L * streamProbability (B.vertexEvent t v A) +
          (C.card : ℝ) * (if bad v then streamProbability (B.vertexEvent t v A) else 0)) :=
        Finset.sum_le_sum (fun v _ => key v)
    _ = L * streamProbability (fun ω => seen ω.2 t = A) +
          (C.card : ℝ) * ∑ v : Fin w, (if bad v then streamProbability (B.vertexEvent t v A) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumv]
    _ ≤ L * streamProbability (fun ω => seen ω.2 t = A) +
          (C.card : ℝ) * (ε * streamProbability (fun ω => seen ω.2 t = A)) := by
        have : (0:ℝ) ≤ C.card := Nat.cast_nonneg _
        nlinarith [hbadsum]
    _ = (L + 1) * streamProbability (fun ω => seen ω.2 t = A) := by
        rw [hε]
        have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hCpos.ne'
        field_simp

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

end L17

open L17 in
/-- Lemma 17, p. 14 (55)–(56), for width w = 2^S, i.e. S = log₂ w. Positive threshold is the standing domain in Definition 13; all subtraction in the bound is real. -/
theorem solution {n w : ℕ} {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] (B : BranchingProgram n Alphabet w)
    (C : Finset (Word n Alphabet)) (ρ γ η ℓ L : ℝ)
    (hC : ListRecoverable C ρ ℓ L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hη2 : η < 1 / 2)
    (hκ : 1 ≤ crossingThreshold n ρ γ η)
    (hκn : crossingThreshold n ρ γ η ≤ (n : ℤ))
    (hspace : log₂ w ≤ (1 - γ) * ℓ - log₂ C.card - log₂ (1 / η))
    (t : Fin (Fintype.card (Address n Alphabet))) :
    edgePotential B C η (crossingThreshold n ρ γ η) t -
      vertexPotential B C η (crossingThreshold n ρ γ η) t.val ≤
        (L + 1) * ((n : ℝ) - (crossingThreshold n ρ γ η : ℝ) + 1) *
          (2 : ℝ) ^ (-((n : ℝ) - (crossingThreshold n ρ γ η : ℝ) + 1)) /
            ((Fintype.card (Address n Alphabet) : ℝ) - t.val) := by
  set κ := crossingThreshold n ρ γ η with hκdef
  set K : ℝ := (Fintype.card (Address n Alphabet) : ℝ) - t.val with hK
  have hKpos : 0 < K := by
    have := t.isLt
    rw [hK]
    have h2 : (t.val : ℝ) < Fintype.card (Address n Alphabet) := by exact_mod_cast this
    linarith
  set W : Finset (Address n Alphabet) → Word n Alphabet → ℝ :=
    fun A c => (2 : ℝ) ^ (-((n : ℝ) - (observedCount c A : ℝ))) with hWdef
  set F : Finset (Address n Alphabet) → Finset (Word n Alphabet) :=
    fun A => C.filter (fun c => κ ≤ (observedCount c A : ℤ)) with hFdef
  set R : Finset (Address n Alphabet) → Word n Alphabet → ℝ := fun A c =>
    ∑ v : Fin w, max (streamProbability (fun ω => B.vertexEvent t v A ω ∧
        value ω.1 c A = observedCount c A) - 2 * η * streamProbability (B.vertexEvent t v A)) 0
    with hRdef
  have hW0 : ∀ A c, 0 ≤ W A c := fun A c => Real.rpow_nonneg (by norm_num) _
  have hR0 : ∀ A c, 0 ≤ R A c := fun A c => Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  -- the vertex potential
  have hV : vertexPotential B C η κ t.val =
      ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
        ∑ c ∈ F A, W A c * R A c := by
    unfold vertexPotential
    rw [reshuffle (Finset.univ.powersetCard t.val) F
      (fun v A => streamProbability (B.vertexEvent t.val v A)) W
      (fun v A c => max (B.posterior t.val v A
        (fun H => value H c A = observedCount c A) - 2 * η) 0)]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact mul_max_div η _ _ (sp_nonneg _) (sp_mono (fun ω h => h.1))
  -- the edge potential, through the fresh step
  have hE : edgePotential B C η κ t =
      ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
        ∑ a ∈ Aᶜ, ∑ c ∈ F (insert a A), W A c * R A c / K := by
    unfold edgePotential
    rw [reshuffle (Finset.univ.powersetCard (t.val + 1)) F
      (fun e A => streamProbability (B.edgeEvent t e A)) W
      (fun e A c => max (B.edgePosterior t e A
        (fun H => value H c A = observedCount c A) - 2 * η) 0)]
    have hstep1 : ∀ (A' : Finset (Address n Alphabet)) (c : Word n Alphabet),
        (∑ e : Fin w × Input n Alphabet, streamProbability (B.edgeEvent t e A') *
          max (B.edgePosterior t e A' (fun H => value H c A' = observedCount c A') - 2 * η) 0) =
        ∑ a ∈ A', ∑ v : Fin w, ∑ b : Bool,
          max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
              value ω.1 c A' = observedCount c A') -
            2 * η * streamProbability (B.edgeEvent t (v, (a, b)) A')) 0 := by
      intro A' c
      have hterm : ∀ e : Fin w × Input n Alphabet, streamProbability (B.edgeEvent t e A') *
          max (B.edgePosterior t e A' (fun H => value H c A' = observedCount c A') - 2 * η) 0 =
          max (streamProbability (fun ω => B.edgeEvent t e A' ω ∧
              value ω.1 c A' = observedCount c A') -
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
          value ω.1 c A' = observedCount c A') = 0 := by
        rw [← (sp_false (n := n) (Alphabet := Alphabet))]
        exact sp_congr (fun ω => ⟨fun h => edge_empty B t A' a ha v b ω h.1, fun h => h.elim⟩)
      rw [h1, h2]
      simp
    simp_rw [hstep1]
    have hstep2 : ∀ A' : Finset (Address n Alphabet),
        (∑ c ∈ F A', W A' c * ∑ a ∈ A', ∑ v : Fin w, ∑ b : Bool,
          max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
              value ω.1 c A' = observedCount c A') -
            2 * η * streamProbability (B.edgeEvent t (v, (a, b)) A')) 0) =
        ∑ a ∈ A', ∑ c ∈ F A', W A' c * ∑ v : Fin w, ∑ b : Bool,
          max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
              value ω.1 c A' = observedCount c A') -
            2 * η * streamProbability (B.edgeEvent t (v, (a, b)) A')) 0 := by
      intro A'
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hstep2]
    rw [reindex t.val (fun A' a => ∑ c ∈ F A', W A' c * ∑ v : Fin w, ∑ b : Bool,
          max (streamProbability (fun ω => B.edgeEvent t (v, (a, b)) A' ω ∧
              value ω.1 c A' = observedCount c A') -
            2 * η * streamProbability (B.edgeEvent t (v, (a, b)) A')) 0)]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mem_powersetCard] at hA
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_compl] at ha
    refine Finset.sum_congr rfl fun c _ => ?_
    exact edge_term B t A hA.2 a ha c η hη.le
  -- notation for the crossing codewords
  set Cr : Finset (Address n Alphabet) → Finset (Word n Alphabet) :=
    fun A => C.filter (fun c => (observedCount c A : ℤ) = κ - 1) with hCrdef
  set c0 : ℝ := ((n : ℝ) - (κ : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) - (κ : ℝ) + 1)) / K with hc0
  have hnκ : (0 : ℝ) ≤ (n : ℝ) - (κ : ℝ) + 1 := by
    have : (κ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hκn
    linarith
  have hc0nn : 0 ≤ c0 := by
    rw [hc0]
    apply div_nonneg _ hKpos.le
    exact mul_nonneg hnκ (Real.rpow_nonneg (by norm_num) _)
  have hcardT : ∀ c : Word n Alphabet, (wordAddresses c).card = n := by
    intro c
    unfold wordAddresses
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hperA : ∀ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
      ∑ a ∈ Aᶜ, ∑ c ∈ F (insert a A), W A c * R A c / K ≤
        ∑ c ∈ F A, W A c * R A c + c0 * ∑ c ∈ Cr A, R A c := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    have hpt : ∀ a ∈ Aᶜ, ∑ c ∈ F (insert a A), W A c * R A c / K ≤
        ∑ c ∈ F A, W A c * R A c / K +
          ∑ c ∈ Cr A, (if a ∈ wordAddresses c then W A c * R A c / K else 0) := by
      intro a ha
      rw [Finset.mem_compl] at ha
      simp only [hFdef, hCrdef]
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro c _
      have hk := observedCount_insert c A a ha
      have hf0 : 0 ≤ W A c * R A c / K := div_nonneg (mul_nonneg (hW0 A c) (hR0 A c)) hKpos.le
      by_cases h1 : κ ≤ (observedCount c (insert a A) : ℤ)
      · rw [if_pos h1]
        by_cases h2 : κ ≤ (observedCount c A : ℤ)
        · rw [if_pos h2]
          split_ifs <;> linarith
        · rw [if_neg h2, zero_add]
          by_cases hT : a ∈ wordAddresses c
          · rw [if_pos hT] at hk
            rw [if_pos (by omega), if_pos hT]
          · rw [if_neg hT] at hk
            omega
      · rw [if_neg h1]
        apply add_nonneg
        · split_ifs
          · exact hf0
          · exact le_refl 0
        · split_ifs <;> first | exact hf0 | exact le_refl 0
    have hcardA : ((Aᶜ).card : ℝ) = K := by
      rw [Finset.card_compl, hA.2, hK]
      rw [Nat.cast_sub (by rw [← hA.2]; exact Finset.card_le_univ A)]
    calc ∑ a ∈ Aᶜ, ∑ c ∈ F (insert a A), W A c * R A c / K
        ≤ ∑ a ∈ Aᶜ, (∑ c ∈ F A, W A c * R A c / K +
            ∑ c ∈ Cr A, (if a ∈ wordAddresses c then W A c * R A c / K else 0)) :=
          Finset.sum_le_sum hpt
      _ = ((Aᶜ).card : ℝ) * ∑ c ∈ F A, W A c * R A c / K +
            ∑ c ∈ Cr A, ∑ a ∈ Aᶜ, (if a ∈ wordAddresses c then W A c * R A c / K else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      _ = ∑ c ∈ F A, W A c * R A c + c0 * ∑ c ∈ Cr A, R A c := by
          congr 1
          · rw [hcardA, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            field_simp
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hck : (observedCount c A : ℤ) = κ - 1 := (Finset.mem_filter.mp hc).2
            have hckR : (observedCount c A : ℝ) = (κ : ℝ) - 1 := by exact_mod_cast hck
            have hfil : (Aᶜ.filter (fun a => a ∈ wordAddresses c)) = wordAddresses c \ A := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff]
              exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
            have hcard1 : (wordAddresses c \ A).card + (wordAddresses c ∩ A).card = n := by
              rw [Finset.card_sdiff_add_card_inter, hcardT]
            have hcard2 : ((wordAddresses c \ A).card : ℝ) = (n : ℝ) - (κ : ℝ) + 1 := by
              have h3 : ((wordAddresses c \ A).card : ℝ) + (wordAddresses c ∩ A).card = n := by
                exact_mod_cast hcard1
              have h4 : ((wordAddresses c ∩ A).card : ℝ) = (κ : ℝ) - 1 := by
                rw [← hckR]; rfl
              linarith
            rw [hfil, hcard2, hc0]
            simp only [hWdef]
            rw [hckR]
            rw [show -((n : ℝ) - ((κ : ℝ) - 1)) = -((n : ℝ) - (κ : ℝ) + 1) by ring]
            field_simp
  -- the crossing mass is controlled by Lemma 16 and Proposition 9
  have hcross : ∀ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
      ∑ c ∈ Cr A, R A c ≤ (L + 1) * streamProbability (fun ω => seen ω.2 t.val = A) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    exact crossing_bound B C ρ ℓ L γ η hC hγ hγ1 hη hη2 hspace t.val t.isLt.le A hA.2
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
  have hL1 : 0 ≤ L + 1 := by
    have hw1 : 1 ≤ w := by
      rcases Nat.eq_zero_or_pos w with h | h
      · subst h; exact B.start.elim0
      · exact h
    have hlogw : 0 ≤ log₂ w := Real.logb_nonneg (by norm_num) (by exact_mod_cast hw1)
    have hlogC : 0 ≤ log₂ C.card := by
      rcases Nat.eq_zero_or_pos C.card with h | h
      · rw [h]; simp [log₂]
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
    have hlogη : 0 < log₂ (1 / η) := by
      unfold log₂
      apply Real.logb_pos (by norm_num)
      rw [lt_one_div (by norm_num) hη]
      linarith
    have hℓ : 0 < ℓ := by
      by_contra hneg
      push Not at hneg
      have : (1 - γ) * ℓ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
      linarith
    have := hC (fun _ => ∅) (by simp; exact hℓ.le)
    have : 0 ≤ L := le_trans (Nat.cast_nonneg _) this
    linarith
  rw [hE, hV]
  have hmain : ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
        ∑ a ∈ Aᶜ, ∑ c ∈ F (insert a A), W A c * R A c / K ≤
      ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
        ∑ c ∈ F A, W A c * R A c + c0 * (L + 1) := by
    calc ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
          ∑ a ∈ Aᶜ, ∑ c ∈ F (insert a A), W A c * R A c / K
        ≤ ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
            (∑ c ∈ F A, W A c * R A c + c0 * ∑ c ∈ Cr A, R A c) := Finset.sum_le_sum hperA
      _ = ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
            ∑ c ∈ F A, W A c * R A c +
          c0 * ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
            ∑ c ∈ Cr A, R A c := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
            ∑ c ∈ F A, W A c * R A c +
          c0 * ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
            ((L + 1) * streamProbability (fun ω => seen ω.2 t.val = A)) := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcross) hc0nn
      _ ≤ ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
            ∑ c ∈ F A, W A c * R A c + c0 * (L + 1) := by
          apply add_le_add le_rfl
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hc0nn
          calc (L + 1) * ∑ A ∈ (Finset.univ : Finset (Address n Alphabet)).powersetCard t.val,
                streamProbability (fun ω => seen ω.2 t.val = A) ≤ (L + 1) * 1 :=
                mul_le_mul_of_nonneg_left hsumPr hL1
            _ = L + 1 := mul_one _
  have htarget : c0 * (L + 1) = (L + 1) * ((n : ℝ) - (κ : ℝ) + 1) *
      (2 : ℝ) ^ (-((n : ℝ) - (κ : ℝ) + 1)) / K := by
    rw [hc0]
    ring
  rw [← htarget]
  linarith
