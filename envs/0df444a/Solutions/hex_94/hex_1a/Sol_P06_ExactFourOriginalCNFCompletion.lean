-- Prove2me | solution 1 for P06_ExactFourOriginalCNFCompletion
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:06:52.325791+00:00
-- url     : https://prove2.me/submissions/a2450224-18d0-4adc-9ddb-719a53c221a7

import Definitions.hex_c9.hex_43.Def_P06_OriginalCNFCompletionModel
import Theorems.hex_eb.hex_7c.Thm_P06_GlobalExactFourMinimumPreservesIPS

noncomputable section

namespace OriginalCNF

private theorem positive_count (cs : SmallFresh.Family) (v : Variable) :
    variableCount (positive cs) v = cs.flatten.count v := by
  induction cs with
  | nil => simp [positive, variableCount]
  | cons c cs ih =>
      simp [positive, variableCount, List.count_append, Function.comp_def] at ih ⊢

private theorem count_append {α : Type} [BEq α]
    (f g : Formula α) (v : α) :
    variableCount (f ++ g) v = variableCount f v + variableCount g v := by
  simp [variableCount, List.count_append]

private theorem embed_fresh_count {n : Nat} (f : Formula (Fin n)) (j : Nat) :
    variableCount (embed f) (Sum.inr j) = 0 := by
  induction f with
  | nil => simp [variableCount, embed]
  | cons c f ih =>
      have hz : (c.map (fun l : Fin n × Bool => (Sum.inl l.1.val : Variable))).count
          (Sum.inr j) = 0 := by
        induction c with
        | nil => simp
        | cons l c ih =>
            simp only [List.map_cons, List.count_cons, ih]
            rfl
      simp [variableCount, embed, List.count_append, Function.comp_def] at ih ⊢
      simpa [hz] using ih

private theorem deficits_at {n : Nat} (f : Formula (Fin n)) (i : Fin n) :
    (deficits f)[i.val]?.getD 0 = 4 - origCount f i := by
  simp [deficits]

private theorem satisfies_embed {n : Nat} (f : Formula (Fin n)) (a : Variable → Bool) :
    Satisfies (embed f) a ↔ Satisfies f (fun i => a (.inl i.val)) := by
  simp [Satisfies, embed]

private theorem satisfies_positive (cs : SmallFresh.Family) (a : Variable → Bool) :
    Satisfies (positive cs) a ↔ SmallFresh.SatisfiesPositive a cs := by
  simp [Satisfies, positive, SmallFresh.SatisfiesPositive]

private theorem satisfies_complete {n : Nat} (f : Formula (Fin n))
    (cs : SmallFresh.Family) (a : Variable → Bool) :
    Satisfies (complete f cs) a ↔ Satisfies (embed f) a ∧ Satisfies (positive cs) a := by
  unfold Satisfies complete
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨hf, hp⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hf c hc
    · exact hp c hc

private theorem same_sat {n : Nat} (f : Formula (Fin n)) (cs : SmallFresh.Family)
    (he : SmallFresh.ExtendsAll cs) :
    (∃ a, Satisfies f a) ↔ ∃ a, Satisfies (complete f cs) a := by
  constructor
  · rintro ⟨a, ha⟩
    let old : Nat → Bool := fun i => if h : i < n then a ⟨i, h⟩ else false
    let all := SmallFresh.extendTrue old
    refine ⟨all, satisfies_complete f cs all |>.mpr ⟨?_, ?_⟩⟩
    · apply (satisfies_embed f all).mpr
      simpa [all, old, SmallFresh.extendTrue] using ha
    · exact (satisfies_positive cs all).mpr (he old).2
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (.inl i.val), ?_⟩
    exact (satisfies_embed f a).mp ((satisfies_complete f cs a).mp ha).1

end OriginalCNF

theorem solution : OriginalCNF.CompletionStatement := by
  intro n f hbound
  obtain ⟨⟨k, cs, hp, hc, he, _, hips⟩, hmin⟩ :=
    P06_GlobalExactFourMinimumPreservesIPS (OriginalCNF.deficits f)
  refine ⟨cs, hp.2.1, hc, ?_, ?_, OriginalCNF.same_sat f cs he, hips, ?_⟩
  · intro i
    have hocc := hp.2.2.2 i.val
    rw [OriginalCNF.deficits_at] at hocc
    rw [OriginalCNF.complete, OriginalCNF.count_append, OriginalCNF.positive_count]
    change OriginalCNF.origCount f i + cs.flatten.count (.inl i.val) = 4
    rw [hocc]
    have hi := hbound i
    omega
  · intro j
    rw [OriginalCNF.complete, OriginalCNF.count_append, OriginalCNF.positive_count,
      OriginalCNF.embed_fresh_count, zero_add, hp.2.2.1]
  · intro h other hcomp
    exact hmin h other.length (OriginalCNF.EraseSigns other) hcomp.1 hcomp.2

#print axioms solution
