-- Prove2me | solution 1 for AMPLowDeg.RankOne.core_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:36.31812+00:00
-- url     : https://prove2.me/submissions/6481fb4c-abb4-435a-a4de-7082c7ffb2c3

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_d9.hex_4c.Thm_AMPLowDeg_RankOne_fcum_recursion
import Theorems.hex_9d.hex_10.Thm_AMPLowDeg_RankOne_fcum_hasDerivAt
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
open MeasureTheory ProbabilityTheory
open Classical
set_option linter.unusedSectionVars false

namespace AMPLD_F66

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

section Gen
variable {T V : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]

def IsPart (U : Finset T) (Q : Finset (Finset T)) : Prop :=
  (∀ A ∈ Q, A.Nonempty) ∧ (∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B) ∧ (∀ A ∈ Q, A ⊆ U) ∧
    (∀ x ∈ U, ∃ A ∈ Q, x ∈ A)

noncomputable def PS (U : Finset T) : Finset (Finset (Finset T)) :=
  U.powerset.powerset.filter (IsPart U)

lemma mem_PS {U : Finset T} {Q : Finset (Finset T)} : Q ∈ PS U ↔ IsPart U Q := by
  unfold PS
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun A hA => Finset.mem_powerset.2 (h.2.2.1 A hA), h⟩

lemma isPart_of_fp {U : Finset T} (P : Finpartition U) : IsPart U P.parts := by
  refine ⟨fun A hA => P.nonempty_of_mem_parts hA, fun A hA B hB hAB => P.disjoint hA hB hAB,
    fun A hA => P.le hA, fun x hx => ?_⟩
  obtain ⟨A, hA, hxA⟩ := P.exists_mem hx
  exact ⟨A, hA, hxA⟩

noncomputable def toFP {U : Finset T} {Q : Finset (Finset T)} (h : IsPart U Q) : Finpartition U where
  parts := Q
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    exact h.2.1 A hA B hB hAB
  sup_parts := by
    apply le_antisymm
    · exact Finset.sup_le (fun A hA => h.2.2.1 A hA)
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := h.2.2.2 x hx
      exact Finset.mem_sup.2 ⟨A, hA, hxA⟩
  bot_notMem := fun hb => by
    have := h.1 ⊥ hb
    simp at this

lemma sum_fp (U : Finset T) (F : Finset (Finset T) → ℝ) :
    ∑ P : Finpartition U, F P.parts = ∑ Q ∈ PS U, F Q := by
  refine Finset.sum_bij' (fun P _ => P.parts) (fun Q hQ => toFP (mem_PS.1 hQ)) ?_ ?_ ?_ ?_ ?_
  · intro P _; exact mem_PS.2 (isPart_of_fp P)
  · intro Q _; exact Finset.mem_univ _
  · intro P _; ext1; rfl
  · intro Q _; rfl
  · intro P _; rfl

lemma PS_empty : PS (∅ : Finset T) = {∅} := by
  ext Q
  rw [mem_PS, Finset.mem_singleton]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨x, hx⟩ := h.1 A hA
    exact Finset.notMem_empty x (h.2.2.1 A hA hx)
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

def adjR (g : T → V) (Q : Finset (Finset T)) (j k : V) : Prop :=
  ∃ A ∈ Q, (∃ t ∈ A, g t = j) ∧ (∃ t ∈ A, g t = k)

lemma adjR_symm (g : T → V) (Q : Finset (Finset T)) (j k : V) (h : adjR g Q j k) : adjR g Q k j := by
  obtain ⟨A, hA, h1, h2⟩ := h
  exact ⟨A, hA, h2, h1⟩

lemma adjR_mono (g : T → V) {Q Q' : Finset (Finset T)} (hQ : Q ⊆ Q') {j k : V}
    (h : Relation.ReflTransGen (adjR g Q) j k) : Relation.ReflTransGen (adjR g Q') j k := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨A, hA, h1, h2⟩ := hbc
    exact Relation.ReflTransGen.tail ih ⟨A, hQ hA, h1, h2⟩

def Conn (g : T → V) (S : Finset V) (Q : Finset (Finset T)) : Prop :=
  ∀ j ∈ S, ∀ k ∈ S, Relation.ReflTransGen (adjR g Q) j k

noncomputable def fib (g : T → V) (S : Finset V) : Finset T := Finset.univ.filter (fun t => g t ∈ S)

lemma mem_fib {g : T → V} {S : Finset V} {t : T} : t ∈ fib g S ↔ g t ∈ S := by
  simp [fib]

lemma fib_id (S : Finset T) : fib id S = S := by
  ext t; simp [fib]

noncomputable def compSet (g : T → V) (a : V) (S : Finset V) (Q : Finset (Finset T)) : Finset V :=
  (insert a S).filter (fun k => Relation.ReflTransGen (adjR g Q) a k)

lemma closure_comp (g : T → V) (a : V) (S : Finset V) (Q : Finset (Finset T))
    (hQ : Q ∈ PS (fib g (insert a S))) {A : Finset T} (hA : A ∈ Q) {t : T} (ht : t ∈ A)
    (htC : g t ∈ compSet g a S Q) {t' : T} (ht' : t' ∈ A) : g t' ∈ compSet g a S Q := by
  have hP := mem_PS.1 hQ
  unfold compSet at htC ⊢
  rw [Finset.mem_filter] at htC ⊢
  refine ⟨mem_fib.1 (hP.2.2.1 A hA ht'), ?_⟩
  exact Relation.ReflTransGen.tail htC.2 ⟨A, hA, ⟨t, ht, rfl⟩, ⟨t', ht', rfl⟩⟩

lemma a_mem_comp (g : T → V) (a : V) (S : Finset V) (Q : Finset (Finset T)) :
    a ∈ compSet g a S Q := by
  unfold compSet
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_insert_self _ _, Relation.ReflTransGen.refl⟩

lemma comp_sub (g : T → V) (a : V) (S : Finset V) (Q : Finset (Finset T)) :
    compSet g a S Q ⊆ insert a S := Finset.filter_subset _ _

theorem gadget (g : T → V) (f : Finset T → ℝ) (a : V) (S : Finset V) (ha : a ∉ S) :
    ∑ Q ∈ PS (fib g (insert a S)), ∏ A ∈ Q, f A =
      ∑ J ∈ S.powerset, (∑ Q ∈ (PS (fib g (insert a J))).filter (Conn g (insert a J)), ∏ A ∈ Q, f A) *
        (∑ Q ∈ PS (fib g (S \ J)), ∏ A ∈ Q, f A) := by
  set U := fib g (insert a S) with hU
  rw [← Finset.sum_fiberwise_of_maps_to (s := PS U) (t := S.powerset)
    (g := fun Q => (compSet g a S Q).erase a)]
  swap
  · intro Q _
    rw [Finset.mem_powerset]
    intro x hx
    have h1 := Finset.ne_of_mem_erase hx
    have h2 := comp_sub g a S Q (Finset.mem_of_mem_erase hx)
    rcases Finset.mem_insert.1 h2 with h | h
    · exact absurd h h1
    · exact h
  refine Finset.sum_congr rfl ?_
  intro J hJ
  rw [Finset.mem_powerset] at hJ
  have haJ : a ∉ J := fun h => ha (hJ h)
  set X := fib g (insert a J) with hX
  have hXU : X ⊆ U := by
    intro t ht
    rw [mem_fib] at ht ⊢
    rcases Finset.mem_insert.1 ht with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hJ h)
  have hYU : fib g (S \ J) ⊆ U := by
    intro t ht
    rw [mem_fib] at ht ⊢
    exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 ht).1
  have hXY : ∀ t, t ∈ X → t ∈ fib g (S \ J) → False := by
    intro t h1 h2
    rw [mem_fib] at h1 h2
    rw [Finset.mem_sdiff] at h2
    rcases Finset.mem_insert.1 h1 with h | h
    · rw [h] at h2; exact ha h2.1
    · exact h2.2 h
  -- key facts for Q in the fibre
  have compEq : ∀ Q ∈ PS U, (compSet g a S Q).erase a = J → compSet g a S Q = insert a J := by
    intro Q _ hk
    rw [← hk, Finset.insert_erase (a_mem_comp g a S Q)]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2)
    (fun Q => (Q.filter (fun A => A ⊆ X), Q.filter (fun A => ¬ A ⊆ X))) ?_ ?_ ?_ ?_ ?_
  · -- union lands in fibre
    rintro ⟨Q1, Q2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter] at hp
    obtain ⟨⟨hQ1, hC⟩, hQ2⟩ := hp
    have P1 := mem_PS.1 hQ1
    have P2 := mem_PS.1 hQ2
    simp only [Finset.mem_filter]
    have hPS : Q1 ∪ Q2 ∈ PS U := by
      rw [mem_PS]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        rcases Finset.mem_union.1 hA with h | h
        · exact P1.1 A h
        · exact P2.1 A h
      · intro A hA B hB hAB
        rcases Finset.mem_union.1 hA with h | h <;> rcases Finset.mem_union.1 hB with h' | h'
        · exact P1.2.1 A h B h' hAB
        · rw [Finset.disjoint_left]
          intro t htA htB
          exact hXY t (P1.2.2.1 A h htA) (P2.2.2.1 B h' htB)
        · rw [Finset.disjoint_left]
          intro t htA htB
          exact hXY t (P1.2.2.1 B h' htB) (P2.2.2.1 A h htA)
        · exact P2.2.1 A h B h' hAB
      · intro A hA
        rcases Finset.mem_union.1 hA with h | h
        · exact (P1.2.2.1 A h).trans hXU
        · exact (P2.2.2.1 A h).trans hYU
      · intro x hx
        rw [hU, mem_fib] at hx
        by_cases hxJ : g x ∈ insert a J
        · obtain ⟨A, hA, hxA⟩ := P1.2.2.2 x (mem_fib.2 hxJ)
          exact ⟨A, Finset.mem_union_left _ hA, hxA⟩
        · have : g x ∈ S \ J := by
            rw [Finset.mem_sdiff]
            rcases Finset.mem_insert.1 hx with h | h
            · exact absurd (h ▸ Finset.mem_insert_self a J) hxJ
            · exact ⟨h, fun h' => hxJ (Finset.mem_insert_of_mem h')⟩
          obtain ⟨A, hA, hxA⟩ := P2.2.2.2 x (mem_fib.2 this)
          exact ⟨A, Finset.mem_union_right _ hA, hxA⟩
    refine ⟨hPS, ?_⟩
    have : compSet g a S (Q1 ∪ Q2) = insert a J := by
      apply le_antisymm
      · intro k hk
        unfold compSet at hk
        rw [Finset.mem_filter] at hk
        obtain ⟨hk1, hk2⟩ := hk
        clear hk1
        induction hk2 with
        | refl => exact Finset.mem_insert_self _ _
        | tail _ hbc ih =>
          obtain ⟨A, hA, ⟨t1, ht1, rfl⟩, ⟨t2, ht2, rfl⟩⟩ := hbc
          rcases Finset.mem_union.1 hA with h | h
          · exact mem_fib.1 (P1.2.2.1 A h ht2)
          · exact absurd (P2.2.2.1 A h ht1) (fun h' => hXY t1 (mem_fib.2 ih) h')
      · intro k hk
        unfold compSet
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rcases Finset.mem_insert.1 hk with h | h
          · rw [h]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hJ h)
        · exact adjR_mono g Finset.subset_union_left (hC a (Finset.mem_insert_self _ _) k hk)
    rw [this, Finset.erase_insert haJ]
  · -- splitting lands in product
    intro Q hQ
    simp only [Finset.mem_filter] at hQ
    obtain ⟨hQU, hk⟩ := hQ
    have hP := mem_PS.1 hQU
    have hc := compEq Q hQU hk
    have clo : ∀ A ∈ Q, ∀ t ∈ A, t ∈ X → A ⊆ X := by
      intro A hA t ht htX s hs
      rw [hX, mem_fib, ← hc] at htX ⊢
      exact closure_comp g a S Q hQU hA ht htX hs
    simp only [Finset.mem_product, Finset.mem_filter]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_PS]
      refine ⟨fun A hA => hP.1 A (Finset.mem_filter.1 hA).1,
        fun A hA B hB hAB => hP.2.1 A (Finset.mem_filter.1 hA).1 B (Finset.mem_filter.1 hB).1 hAB,
        fun A hA => (Finset.mem_filter.1 hA).2, ?_⟩
      intro x hx
      obtain ⟨A, hA, hxA⟩ := hP.2.2.2 x (hXU hx)
      exact ⟨A, Finset.mem_filter.2 ⟨hA, clo A hA x hxA hx⟩, hxA⟩
    · -- connected
      have lift : ∀ k, Relation.ReflTransGen (adjR g Q) a k →
          Relation.ReflTransGen (adjR g (Q.filter (fun A => A ⊆ X))) a k := by
        intro k hk
        induction hk with
        | refl => exact Relation.ReflTransGen.refl
        | @tail j k hj hjk ih =>
          obtain ⟨A, hA, ⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩ := hjk
          have hjC : j ∈ compSet g a S Q := by
            unfold compSet
            rw [Finset.mem_filter]
            exact ⟨h1 ▸ mem_fib.1 (hP.2.2.1 A hA ht1), hj⟩
          have hAX : A ⊆ X := by
            apply clo A hA t1 ht1
            rw [hX, mem_fib, ← hc, h1]; exact hjC
          exact Relation.ReflTransGen.tail ih ⟨A, Finset.mem_filter.2 ⟨hA, hAX⟩, ⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩
      have reach : ∀ k ∈ insert a J,
          Relation.ReflTransGen (adjR g (Q.filter (fun A => A ⊆ X))) a k := by
        intro k hk
        rw [← hc] at hk
        unfold compSet at hk
        exact lift k (Finset.mem_filter.1 hk).2
      intro j hj k hk
      exact (rtg_symm (adjR_symm g _) (reach j hj)).trans (reach k hk)
    · rw [mem_PS]
      refine ⟨fun A hA => hP.1 A (Finset.mem_filter.1 hA).1,
        fun A hA B hB hAB => hP.2.1 A (Finset.mem_filter.1 hA).1 B (Finset.mem_filter.1 hB).1 hAB,
        ?_, ?_⟩
      · intro A hA t ht
        rw [Finset.mem_filter] at hA
        have htU := hP.2.2.1 A hA.1 ht
        rw [hU, mem_fib] at htU
        rw [mem_fib, Finset.mem_sdiff]
        have htX : t ∉ X := fun h => hA.2 (clo A hA.1 t ht h)
        rw [hX, mem_fib] at htX
        rcases Finset.mem_insert.1 htU with h | h
        · exact absurd (h ▸ Finset.mem_insert_self a J) htX
        · exact ⟨h, fun h' => htX (Finset.mem_insert_of_mem h')⟩
      · intro x hx
        obtain ⟨A, hA, hxA⟩ := hP.2.2.2 x (hYU hx)
        refine ⟨A, Finset.mem_filter.2 ⟨hA, fun hAX => hXY x (hAX hxA) hx⟩, hxA⟩
  · -- left inverse on product
    rintro ⟨Q1, Q2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter] at hp
    obtain ⟨⟨hQ1, _⟩, hQ2⟩ := hp
    have P1 := mem_PS.1 hQ1
    have P2 := mem_PS.1 hQ2
    have h2X : ∀ A ∈ Q2, ¬ A ⊆ X := by
      intro A hA hAX
      obtain ⟨t, ht⟩ := P2.1 A hA
      exact hXY t (hAX ht) (P2.2.2.1 A hA ht)
    simp only [Prod.mk.injEq]
    constructor
    · ext A
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hAX⟩
        · exact h
        · exact absurd hAX (h2X A h)
      · intro h; exact ⟨Or.inl h, P1.2.2.1 A h⟩
    · ext A
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hAX⟩
        · exact absurd (P1.2.2.1 A h) hAX
        · exact h
      · intro h; exact ⟨Or.inr h, h2X A h⟩
  · intro Q _
    exact Finset.filter_union_filter_not_eq _ _
  · rintro ⟨Q1, Q2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter] at hp
    obtain ⟨⟨hQ1, _⟩, hQ2⟩ := hp
    have P1 := mem_PS.1 hQ1
    have P2 := mem_PS.1 hQ2
    refine (Finset.prod_union ?_).symm
    rw [Finset.disjoint_left]
    intro A h1 h2
    obtain ⟨t, ht⟩ := P1.1 A h1
    exact hXY t (P1.2.2.1 A h1 ht) (P2.2.2.1 A h2 ht)


lemma cps_id (B : Finset T) (hB : B.Nonempty) :
    (PS B).filter (Conn id B) = {{B}} := by
  ext Q
  rw [Finset.mem_filter, Finset.mem_singleton, mem_PS]
  constructor
  · rintro ⟨hP, hC⟩
    obtain ⟨x, hx⟩ := hB
    obtain ⟨A, hA, hxA⟩ := hP.2.2.2 x hx
    have hBA : B ⊆ A := by
      intro y hy
      have hxy := hC x hx y hy
      clear hy
      induction hxy with
      | refl => exact hxA
      | tail _ hbc ih =>
        obtain ⟨A', hA', ⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩ := hbc
        simp only [id] at h1 h2
        subst h1
        subst h2
        have hAA : A' = A := by
          by_contra hAA
          exact Finset.disjoint_left.1 (hP.2.1 A' hA' A hA hAA) ht1 ih
        exact hAA ▸ ht2
    have hAB : A = B := le_antisymm (hP.2.2.1 A hA) hBA
    apply Finset.eq_singleton_iff_unique_mem.2
    refine ⟨hAB ▸ hA, ?_⟩
    intro A'' hA''
    obtain ⟨z, hz⟩ := hP.1 A'' hA''
    have hzA : z ∈ A := hBA (hP.2.2.1 A'' hA'' hz)
    by_contra hne
    rw [← hAB] at hne
    exact Finset.disjoint_left.1 (hP.2.1 A'' hA'' A hA hne) hz hzA
  · rintro rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro A hA; rw [Finset.mem_singleton] at hA; rw [hA]; exact hB
    · intro A hA C hC hne; rw [Finset.mem_singleton] at hA hC; exact absurd (hA.trans hC.symm) hne
    · intro A hA; rw [Finset.mem_singleton] at hA; rw [hA]
    · intro x hx; exact ⟨B, Finset.mem_singleton_self _, hx⟩
    · intro j hj k hk
      exact Relation.ReflTransGen.single ⟨B, Finset.mem_singleton_self _, ⟨j, hj, rfl⟩, ⟨k, hk, rfl⟩⟩

end Gen

open AMPLowDeg.RankOne

theorem uniq {ι : Type*} [DecidableEq ι] (m L : Finset ι → ℝ) (hm : m ∅ = 1)
    (hrec : ∀ a S, a ∉ S → m (insert a S) = ∑ J ∈ S.powerset, L (insert a J) * m (S \ J))
    (a : ι) (S : Finset ι) (ha : a ∉ S) : fcum m (insert a S) = L (insert a S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have h1 := fcum_recursion m hm a S ha
    rw [hrec a S ha] at h1
    have e1 := Finset.add_sum_erase S.powerset (fun J => fcum m (insert a J) * m (S \ J))
      (Finset.mem_powerset_self S)
    have e2 := Finset.add_sum_erase S.powerset (fun J => L (insert a J) * m (S \ J))
      (Finset.mem_powerset_self S)
    have hsame : ∑ J ∈ S.powerset.erase S, L (insert a J) * m (S \ J) =
        ∑ J ∈ S.powerset.erase S, fcum m (insert a J) * m (S \ J) := by
      refine Finset.sum_congr rfl ?_
      intro J hJ
      have hJS : J ⊂ S := Finset.ssubset_iff_subset_ne.2
        ⟨Finset.mem_powerset.1 (Finset.mem_of_mem_erase hJ), Finset.ne_of_mem_erase hJ⟩
      rw [ih J hJS (fun h => ha (hJS.subset h))]
    simp only [Finset.sdiff_self, hm, mul_one] at e1 e2
    linarith

theorem single_cum (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s)
    {ι : Type*} [DecidableEq ι] (n : ℕ) : ∀ (B : Finset ι), B.card = n + 1 → ∀ t,
      fcum (fun A => muPost π s A.card t) B = iteratedDeriv n (eta π s) t := by
  obtain ⟨hP, -, hD, -, hEta, -⟩ := post_regular π s hs
  have h0 : ∀ t, muPost π s 0 t = 1 := by
    intro t; have := hP t; simp [muPost]
  induction n with
  | zero =>
    intro B hB t
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hB
    have h := fcum_recursion (fun A => muPost π s A.card t) (by simp [h0]) a ∅
      (Finset.notMem_empty a)
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty,
      h0, mul_one] at h
    simp only [LawfulSingleton.insert_empty_eq] at h
    rw [← h, iteratedDeriv_zero, hEta, Finset.card_singleton]
  | succ n ih =>
    intro B hB t
    have hne : B.Nonempty := by rw [← Finset.card_pos, hB]; omega
    obtain ⟨a, haB⟩ := hne
    set S := B.erase a with hS
    have haS : a ∉ S := Finset.notMem_erase a B
    have hSc : S.card = n + 1 := by rw [hS, Finset.card_erase_of_mem haB, hB]; rfl
    have hSne : S.Nonempty := by rw [← Finset.card_pos, hSc]; omega
    have hder := fcum_hasDerivAt (fun t A => muPost π s A.card t) t a S haS hSne (by
      intro A hA
      have haA : a ∉ A := fun h => haS (hA h)
      simp only [Finset.card_insert_of_notMem haA, Finset.card_singleton]
      exact hD A.card t)
    have hfun : (fun t => fcum (fun A => muPost π s A.card t) S) = iteratedDeriv n (eta π s) := by
      funext t'; exact ih S hSc t'
    rw [hfun, Finset.insert_erase haB] at hder
    rw [iteratedDeriv_succ, hder.deriv]

section Spec
variable (π : Measure ℝ) (s : ℝ) {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (h : Fin n → ℝ)

noncomputable def kap (A : Finset (Tag γ)) : ℝ :=
  ∑ i : Fin n, if A.Nonempty ∧ A ⊆ tagSet r γ i then iteratedDeriv (A.card - 1) (eta π s) (h i) else 0

noncomputable def mom (U : Finset (Tag γ)) : ℝ :=
  ∏ i : Fin n, muPost π s (U.filter (fun o => tagVertex r o = i)).card (h i)

lemma mem_tagSet {i : Fin n} {o : Tag γ} : o ∈ tagSet r γ i ↔ tagVertex r o = i := by
  simp [tagSet]

lemma kap_insert (a : Tag γ) (J : Finset (Tag γ)) (haJ : a ∉ J) :
    kap π s r γ h (insert a J) = if J ⊆ tagSet r γ (tagVertex r a) then
      iteratedDeriv J.card (eta π s) (h (tagVertex r a)) else 0 := by
  unfold kap
  rw [Finset.sum_eq_single (tagVertex r a)]
  · rw [Finset.card_insert_of_notMem haJ, Nat.add_sub_cancel]
    by_cases hJ : J ⊆ tagSet r γ (tagVertex r a)
    · rw [if_pos ⟨Finset.insert_nonempty _ _,
        Finset.insert_subset ((mem_tagSet r γ).2 rfl) hJ⟩, if_pos hJ]
    · rw [if_neg (fun h' => hJ ((Finset.insert_subset_iff.1 h'.2).2)), if_neg hJ]
  · intro i _ hi
    rw [if_neg]
    intro h'
    have := (mem_tagSet r γ).1 (Finset.insert_subset_iff.1 h'.2).1
    exact hi this.symm
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem M_eq [IsProbabilityMeasure π] (hs : 0 < s) (U : Finset (Tag γ)) :
    ∑ Q ∈ PS U, ∏ A ∈ Q, kap π s r γ h A = mom π s r γ h U := by
  obtain ⟨hP, -, -, -, -, -⟩ := post_regular π s hs
  have h0 : ∀ t, muPost π s 0 t = 1 := by
    intro t; have := hP t; simp [muPost]
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with hU | ⟨a, haU⟩
    · subst hU
      rw [PS_empty, Finset.sum_singleton, Finset.prod_empty]
      unfold mom
      simp [h0]
    · set U' := U.erase a with hU'
      have haU' : a ∉ U' := Finset.notMem_erase a U
      have hUe : U = insert a U' := (Finset.insert_erase haU).symm
      have hrec := gadget (id : Tag γ → Tag γ) (kap π s r γ h) a U' haU'
      simp only [fib_id] at hrec
      have step : ∀ J ∈ U'.powerset,
          (∑ Q ∈ (PS (insert a J)).filter (Conn id (insert a J)), ∏ A ∈ Q, kap π s r γ h A) *
            (∑ Q ∈ PS (U' \ J), ∏ A ∈ Q, kap π s r γ h A) =
          kap π s r γ h (insert a J) * mom π s r γ h (U' \ J) := by
        intro J _
        rw [cps_id _ (Finset.insert_nonempty _ _), Finset.sum_singleton (fun Q => ∏ A ∈ Q, kap π s r γ h A),
          Finset.prod_singleton (fun A => kap π s r γ h A),
          ih (U' \ J) (Finset.ssubset_of_subset_of_ssubset Finset.sdiff_subset
            (Finset.erase_ssubset haU))]
      rw [hUe, hrec, Finset.sum_congr rfl step]
      -- the scalar computation
      set v := tagVertex r a with hv
      set W := U'.filter (fun o => tagVertex r o = v) with hW
      have hWU : W ⊆ U' := Finset.filter_subset _ _
      have haW : a ∉ W := fun h' => haU' (hWU h')
      set R := ∏ i ∈ Finset.univ.erase v, muPost π s (U'.filter (fun o => tagVertex r o = i)).card (h i)
        with hR
      have s1 : ∑ J ∈ U'.powerset, kap π s r γ h (insert a J) * mom π s r γ h (U' \ J) =
          ∑ J ∈ W.powerset, iteratedDeriv J.card (eta π s) (h v) * mom π s r γ h (U' \ J) := by
        have : ∀ J ∈ U'.powerset, kap π s r γ h (insert a J) * mom π s r γ h (U' \ J) =
            if J ⊆ tagSet r γ v then iteratedDeriv J.card (eta π s) (h v) * mom π s r γ h (U' \ J)
            else 0 := by
          intro J hJ
          rw [kap_insert π s r γ h a J (fun h' => haU' (Finset.mem_powerset.1 hJ h')), ← hv]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
        apply Finset.sum_congr
        · ext J
          simp only [Finset.mem_filter, Finset.mem_powerset, hW, Finset.subset_iff, mem_tagSet]
          constructor
          · rintro ⟨h1, h2⟩ x hx; exact ⟨h1 hx, h2 hx⟩
          · intro h1; exact ⟨fun x hx => (h1 hx).1, fun x hx => (h1 hx).2⟩
        · intro _ _; rfl
      have s2 : ∀ J ∈ W.powerset, mom π s r γ h (U' \ J) =
          muPost π s (W \ J).card (h v) * R := by
        intro J hJ
        rw [Finset.mem_powerset] at hJ
        unfold mom
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        congr 1
        · congr 2
          ext o
          simp only [Finset.mem_filter, Finset.mem_sdiff, hW]
          tauto
        · refine Finset.prod_congr rfl ?_
          intro i hi
          have hiv : i ≠ v := Finset.ne_of_mem_erase hi
          congr 2
          ext o
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            refine ⟨⟨h1, fun hoJ => ?_⟩, h3⟩
            have := (Finset.mem_filter.1 (hJ hoJ)).2
            exact hiv (h3.symm.trans this)
      have s3 : mom π s r γ h (insert a U') = muPost π s (insert a W).card (h v) * R := by
        unfold mom
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        congr 1
        · congr 2
          rw [Finset.filter_insert, if_pos hv.symm]
        · refine Finset.prod_congr rfl ?_
          intro i hi
          have hiv : i ≠ v := Finset.ne_of_mem_erase hi
          congr 2
          rw [Finset.filter_insert, if_neg (fun h' => hiv (h'.symm.trans hv.symm))]
      have s4 := fcum_recursion (fun A => muPost π s A.card (h v)) (by simp [h0]) a W haW
      have s5 : ∀ J ∈ W.powerset, fcum (fun A => muPost π s A.card (h v)) (insert a J) =
          iteratedDeriv J.card (eta π s) (h v) := by
        intro J hJ
        have haJ : a ∉ J := fun h' => haW (Finset.mem_powerset.1 hJ h')
        exact single_cum π s hs J.card (insert a J) (Finset.card_insert_of_notMem haJ) (h v)
      rw [s1, s3, Finset.sum_congr rfl (fun J hJ => by rw [s2 J hJ]), s4, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro J hJ
      rw [s5 J hJ]
      ring

end Spec
end AMPLD_F66

namespace AMPLD_F66
open AMPLowDeg.RankOne

section Spec2
variable (π : Measure ℝ) (s : ℝ) {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (h : Fin n → ℝ)

noncomputable def Mom (S : Finset (CumIdx γ)) : ℝ :=
  ∫ w, ∏ j ∈ S, cumVars r γ j w ∂(Measure.pi fun i : Fin n => post π s (h i))

noncomputable def Lc (S : Finset (CumIdx γ)) : ℝ :=
  ∑ Q ∈ (PS (fib (tagCopy (γ := γ)) S)).filter (Conn (tagCopy (γ := γ)) S), ∏ A ∈ Q, kap π s r γ h A

lemma cumVars_eq (j : CumIdx γ) (θ : Fin n → ℝ) :
    cumVars r γ j θ = ∏ t ∈ Finset.univ.filter (fun t : Tag γ => tagCopy t = j), θ (tagVertex r t) := by
  rcases j with _ | ⟨e, k⟩
  · have : Finset.univ.filter (fun t : Tag γ => tagCopy t = none) = {none} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases t with _ | ⟨e', k', b⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · exact ⟨fun hh => absurd hh (by simp [tagCopy]), fun hh => absurd hh (by simp)⟩
    rw [this, Finset.prod_singleton]
    rfl
  · have : Finset.univ.filter (fun t : Tag γ => tagCopy t = some ⟨e, k⟩) =
        {some ⟨e, k, false⟩, some ⟨e, k, true⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases t with _ | ⟨e', k', b⟩
      · refine ⟨fun hh => absurd hh (by simp [tagCopy]), fun hh => ?_⟩
        rcases hh with hh | hh <;> simp at hh
      · constructor
        · intro hh
          have hh' : (⟨e', k'⟩ : Σ e : Edge n, Fin (γ e)) = ⟨e, k⟩ := Option.some.inj hh
          cases hh'
          cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (hh | hh) <;> cases hh <;> rfl
    rw [this, Finset.prod_pair (by simp)]
    rfl

lemma prod_vars (S : Finset (CumIdx γ)) (θ : Fin n → ℝ) :
    ∏ j ∈ S, cumVars r γ j θ = ∏ t ∈ fib (tagCopy (γ := γ)) S, θ (tagVertex r t) := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := fib (tagCopy (γ := γ)) S) (t := S)
    (g := tagCopy (γ := γ)) (fun t ht => mem_fib.1 ht)]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [cumVars_eq]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fib]
  constructor
  · intro hh; exact ⟨hh ▸ hj, hh⟩
  · exact fun hh => hh.2

lemma prod_vertex (X : Finset (Tag γ)) (θ : Fin n → ℝ) :
    ∏ t ∈ X, θ (tagVertex r t) = ∏ i, θ i ^ (X.filter (fun o => tagVertex r o = i)).card := by
  rw [← Finset.prod_fiberwise X (tagVertex r) (fun t => θ (tagVertex r t))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Finset.prod_congr rfl (fun t ht => congrArg θ (Finset.mem_filter.1 ht).2), Finset.prod_const]

theorem Mom_eq [IsProbabilityMeasure π] (hs : 0 < s) (S : Finset (CumIdx γ)) :
    Mom π s r γ h S = mom π s r γ h (fib (tagCopy (γ := γ)) S) := by
  obtain ⟨-, -, -, -, -, hM⟩ := post_regular π s hs
  unfold Mom mom
  simp_rw [prod_vars, prod_vertex]
  exact hM n _ h

lemma tagCopy_surj (j : CumIdx γ) : ∃ o : Tag γ, tagCopy o = j := by
  rcases j with _ | ⟨e, k⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨e, k, false⟩, rfl⟩

def IsPCQ (Q : Finset (Finset (Tag γ))) : Prop :=
  ∀ o : Tag γ, Relation.ReflTransGen
    (fun a b => (∃ A ∈ Q, a ∈ A ∧ b ∈ A) ∨
      (∃ c : Σ e : Edge n, Fin (γ e), tagCopy a = some c ∧ tagCopy b = some c)) none o

def homogQ (Q : Finset (Finset (Tag γ))) : Prop :=
  ∀ A ∈ Q, ∀ o ∈ A, ∀ o' ∈ A, tagVertex r o = tagVertex r o'

lemma conn_iff (Q : Finset (Finset (Tag γ))) :
    IsPCQ γ Q ↔ Conn (tagCopy (γ := γ)) Finset.univ Q := by
  set R := (fun a b : Tag γ => (∃ A ∈ Q, a ∈ A ∧ b ∈ A) ∨
      (∃ c : Σ e : Edge n, Fin (γ e), tagCopy a = some c ∧ tagCopy b = some c)) with hR
  have same : ∀ x y : Tag γ, tagCopy x = tagCopy y → Relation.ReflTransGen R x y := by
    intro x y hxy
    rcases hx : tagCopy x with _ | c
    · have hx0 : x = none := by
        rcases x with _ | ⟨e, k, b⟩
        · rfl
        · simp [tagCopy] at hx
      have hy0 : y = none := by
        rcases y with _ | ⟨e, k, b⟩
        · rfl
        · rw [hx] at hxy; simp [tagCopy] at hxy
      rw [hx0, hy0]
    · exact Relation.ReflTransGen.single (Or.inr ⟨c, hx, hxy ▸ hx⟩)
  constructor
  · intro hPC
    have toV : ∀ x y, Relation.ReflTransGen R x y →
        Relation.ReflTransGen (adjR (tagCopy (γ := γ)) Q) (tagCopy x) (tagCopy y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨A, hA, h1, h2⟩ | ⟨c', h1, h2⟩
        · exact ih.tail ⟨A, hA, ⟨b, h1, rfl⟩, ⟨c, h2, rfl⟩⟩
        · rw [h1, ← h2] at ih
          exact ih
    have hroot : ∀ j, Relation.ReflTransGen (adjR (tagCopy (γ := γ)) Q) none j := by
      intro j
      obtain ⟨o, rfl⟩ := tagCopy_surj γ j
      exact toV none o (hPC o)
    intro j _ k _
    exact (rtg_symm (adjR_symm _ _) (hroot j)).trans (hroot k)
  · intro hC o
    have key : ∀ j k, Relation.ReflTransGen (adjR (tagCopy (γ := γ)) Q) j k →
        ∀ x, tagCopy x = j → ∀ y, tagCopy y = k → Relation.ReflTransGen R x y := by
      intro j k hjk
      induction hjk with
      | refl => intro x hx y hy; exact same x y (hx.trans hy.symm)
      | tail _ hbc ih =>
        intro x hx y hy
        obtain ⟨A, hA, ⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩ := hbc
        exact ((ih x hx t1 h1).tail (Or.inl ⟨A, hA, ht1, ht2⟩)).trans (same t2 y (h2.trans hy.symm))
    exact key _ _ (hC none (Finset.mem_univ _) (tagCopy o) (Finset.mem_univ _)) none rfl o rfl

lemma prod_target (Q : Finset (Finset (Tag γ))) (hQ : Q ∈ PS Finset.univ) (hH : homogQ r γ Q) :
    ∏ i : Fin n, ∏ A ∈ Q.filter (fun A => A ⊆ tagSet r γ i),
        iteratedDeriv (A.card - 1) (eta π s) (h i) = ∏ A ∈ Q, kap π s r γ h A := by
  have hP := mem_PS.1 hQ
  have hk : ∀ A ∈ Q, kap π s r γ h A = ∏ i : Fin n,
      if A ⊆ tagSet r γ i then iteratedDeriv (A.card - 1) (eta π s) (h i) else 1 := by
    intro A hA
    obtain ⟨o, ho⟩ := hP.1 A hA
    have hiff : ∀ i, A ⊆ tagSet r γ i ↔ i = tagVertex r o := by
      intro i
      constructor
      · intro hs'; exact ((mem_tagSet r γ).1 (hs' ho)).symm
      · rintro rfl o' ho'; exact (mem_tagSet r γ).2 (hH A hA o' ho' o ho)
    have hiff2 : ∀ i, (A.Nonempty ∧ A ⊆ tagSet r γ i) ↔ i = tagVertex r o := by
      intro i; rw [← hiff i]; exact ⟨fun hh => hh.2, fun hh => ⟨⟨o, ho⟩, hh⟩⟩
    have e1 : (∑ i : Fin n, if A.Nonempty ∧ A ⊆ tagSet r γ i then
        iteratedDeriv (A.card - 1) (eta π s) (h i) else 0) =
        iteratedDeriv (A.card - 1) (eta π s) (h (tagVertex r o)) := by
      rw [Finset.sum_eq_single (tagVertex r o) (fun i _ hi => if_neg (fun hh => hi ((hiff2 i).1 hh)))
        (fun hh => absurd (Finset.mem_univ _) hh), if_pos ((hiff2 _).2 rfl)]
    have e2 : (∏ i : Fin n, if A ⊆ tagSet r γ i then
        iteratedDeriv (A.card - 1) (eta π s) (h i) else 1) =
        iteratedDeriv (A.card - 1) (eta π s) (h (tagVertex r o)) := by
      rw [Finset.prod_eq_single (tagVertex r o) (fun i _ hi => if_neg (fun hh => hi ((hiff i).1 hh)))
        (fun hh => absurd (Finset.mem_univ _) hh), if_pos ((hiff _).2 rfl)]
    unfold kap
    rw [e1, e2]
  rw [Finset.prod_congr rfl hk, Finset.prod_comm]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Finset.prod_filter]

lemma prod_kap_zero (Q : Finset (Finset (Tag γ))) (hH : ¬ homogQ r γ Q) :
    ∏ A ∈ Q, kap π s r γ h A = 0 := by
  unfold homogQ at hH
  push_neg at hH
  obtain ⟨A, hA, o, ho, o', ho', hne⟩ := hH
  apply Finset.prod_eq_zero hA
  unfold kap
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  rintro ⟨_, hs'⟩
  exact hne (((mem_tagSet r γ).1 (hs' ho)).trans ((mem_tagSet r γ).1 (hs' ho')).symm)

end Spec2

lemma ccum_fcum (π : Measure ℝ) (s : ℝ) {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (h : Fin n → ℝ) :
    Ccum π s r γ h = fcum (Mom π s r γ h) Finset.univ := by
  unfold Ccum cum fcum Mom
  congr 1

lemma mom0 (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) {n : ℕ} (r : Fin n)
    (γ : Edge n → ℕ) (h : Fin n → ℝ) : Mom π s r γ h ∅ = 1 := by
  obtain ⟨hP, -, -, -, -, -⟩ := post_regular π s hs
  have h0 : ∀ t, muPost π s 0 t = 1 := by
    intro t; have := hP t; simp [muPost]
  rw [Mom_eq π s r γ h hs]
  unfold mom
  simp [fib, h0]

lemma mom_rec (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) {n : ℕ} (r : Fin n)
    (γ : Edge n → ℕ) (h : Fin n → ℝ) (a : CumIdx γ) (S : Finset (CumIdx γ)) (ha : a ∉ S) :
    Mom π s r γ h (insert a S) =
      ∑ J ∈ S.powerset, Lc π s r γ h (insert a J) * Mom π s r γ h (S \ J) := by
  rw [Mom_eq π s r γ h hs, ← M_eq π s r γ h hs, gadget _ _ a S ha]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [Mom_eq π s r γ h hs, ← M_eq π s r γ h hs]
  rfl

lemma fcum_L (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) {n : ℕ} (r : Fin n)
    (γ : Edge n → ℕ) (h : Fin n → ℝ) :
    fcum (Mom π s r γ h) Finset.univ = Lc π s r γ h Finset.univ := by
  have := uniq (Mom π s r γ h) (Lc π s r γ h) (mom0 π s hs r γ h) (mom_rec π s hs r γ h) none
    (Finset.univ.erase none) (Finset.notMem_erase _ _)
  rwa [Finset.insert_erase (Finset.mem_univ _)] at this

lemma target_PS (π : Measure ℝ) (s : ℝ) {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (h : Fin n → ℝ) :
    ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
          (fun P => IsVertexHomog r P ∧ IsPartConnected P),
        ∏ i : Fin n, ∏ A ∈ P.parts.filter (fun A => A ⊆ tagSet r γ i),
          iteratedDeriv (A.card - 1) (eta π s) (h i) =
    ∑ Q ∈ PS Finset.univ, (if homogQ r γ Q ∧ IsPCQ γ Q then ∏ i : Fin n,
          ∏ A ∈ Q.filter (fun A => A ⊆ tagSet r γ i),
          iteratedDeriv (A.card - 1) (eta π s) (h i) else 0) := by
  rw [Finset.sum_filter, ← sum_fp]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  by_cases hc : homogQ r γ P.parts ∧ IsPCQ γ P.parts
  · rw [if_pos hc, if_pos (show IsVertexHomog r P ∧ IsPartConnected P from hc)]
  · rw [if_neg hc, if_neg (show ¬ (IsVertexHomog r P ∧ IsPartConnected P) from hc)]

lemma L_PS (π : Measure ℝ) (s : ℝ) {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (h : Fin n → ℝ) :
    Lc π s r γ h Finset.univ = ∑ Q ∈ PS Finset.univ, (if homogQ r γ Q ∧ IsPCQ γ Q then ∏ i : Fin n,
          ∏ A ∈ Q.filter (fun A => A ⊆ tagSet r γ i),
          iteratedDeriv (A.card - 1) (eta π s) (h i) else 0) := by
  unfold Lc
  have hfu : fib (tagCopy (γ := γ)) Finset.univ = Finset.univ := by ext t; simp [fib]
  rw [hfu, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun Q hQ => ?_)
  by_cases hH : homogQ r γ Q
  · rw [prod_target π s r γ h Q hQ hH]
    by_cases hc : IsPCQ γ Q
    · rw [if_pos ((conn_iff γ Q).1 hc), if_pos (show homogQ r γ Q ∧ IsPCQ γ Q from ⟨hH, hc⟩)]
    · rw [if_neg (fun hh => hc ((conn_iff γ Q).2 hh)),
        if_neg (show ¬ (homogQ r γ Q ∧ IsPCQ γ Q) from fun hh => hc hh.2)]
  · rw [if_neg (show ¬ (homogQ r γ Q ∧ IsPCQ γ Q) from fun hh => hH hh.1),
      prod_kap_zero π s r γ h Q hH]
    simp

theorem main (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (r : Fin n) (s : ℝ)
    (hs : 0 < s) (γ : Edge n → ℕ) (h : Fin n → ℝ) :
    Ccum π s r γ h =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
          (fun P => IsVertexHomog r P ∧ IsPartConnected P),
        ∏ i : Fin n, ∏ A ∈ P.parts.filter (fun A => A ⊆ tagSet r γ i),
          iteratedDeriv (A.card - 1) (eta π s) (h i) := by
  rw [ccum_fcum, fcum_L π s hs, L_PS, target_PS]

end AMPLD_F66

open AMPLowDeg.RankOne AMPLD_F66

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (r : Fin n) (s : ℝ)
    (hs : 0 < s) (γ : Edge n → ℕ) (h : Fin n → ℝ) :
    Ccum π s r γ h =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
          (fun P => IsVertexHomog r P ∧ IsPartConnected P),
        ∏ i : Fin n, ∏ A ∈ P.parts.filter (fun A => A ⊆ tagSet r γ i),
          iteratedDeriv (A.card - 1) (eta π s) (h i) :=
  main π n r s hs γ h
