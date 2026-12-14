-- Prove2me | solution 1 for CoupledLayerCodes.coupled_layer_surviving
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:54:04.398291+00:00
-- url     : https://prove2.me/submissions/cf01d03e-593f-4f8c-a7ee-b79675254f30

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

open CoupledLayerCodes

namespace P2M_7a23adff

lemma sym1_add_left (a b c : Pauli1) : sym1 (a + b) c = sym1 a c + sym1 b c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_add_right (a b c : Pauli1) : sym1 a (b + c) = sym1 a b + sym1 a c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_zero_left (c : Pauli1) : sym1 0 c = 0 := by simp [sym1]

lemma sym1_zero_right (c : Pauli1) : sym1 c 0 = 0 := by simp [sym1]

lemma symp_zero_left {Ω : Type*} (R : Pauli Ω) : symp 0 R = 0 := by
  simp [symp]

lemma symp_add_left {Ω : Type*} (P P' R : Pauli Ω) :
    symp (P + P') R = symp P R + symp P' R := by
  unfold symp
  rw [Finsupp.sum_add_index']
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

lemma symp_sum_left {Ω ι : Type*} (s : Finset ι) (P : ι → Pauli Ω) (R : Pauli Ω) :
    symp (∑ i ∈ s, P i) R = ∑ i ∈ s, symp (P i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_left, ih]

lemma symp_add_right {Ω : Type*} (P R R' : Pauli Ω) :
    symp P (R + R') = symp P R + symp P R' := by
  unfold symp
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro q _
  rw [Finsupp.add_apply, sym1_add_right]

lemma symp_zero_right {Ω : Type*} (P : Pauli Ω) : symp P 0 = 0 := by
  unfold symp
  simp [sym1_zero_right]

lemma symp_sum_right {Ω ι : Type*} (s : Finset ι) (P : Pauli Ω) (R : ι → Pauli Ω) :
    symp P (∑ i ∈ s, R i) = ∑ i ∈ s, symp P (R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_right, ih]

lemma symp_relabel_left {X Y : Type*} (σ : X → Y) (P : Pauli X) (R : Pauli Y) :
    symp (relabel σ P) R = P.sum (fun x a => sym1 a (R (σ x))) := by
  unfold symp relabel
  rw [Finsupp.sum_mapDomain_index]
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

variable {Q1 Q2 T S : Type}

lemma aux_aux_same (D : CLData Q1 Q2 T S) (s : S) (P P' : Pauli (D.Qa s)) :
    symp (D.aux s P) (D.aux s P') = symp P P' := by
  unfold CLData.aux
  rw [symp_relabel_left]
  unfold symp relabel
  apply Finsupp.sum_congr
  intro x _
  rw [Finsupp.mapDomain_apply]
  intro y z hyz
  simpa using hyz

lemma aux_aux_ne (D : CLData Q1 Q2 T S) {s s' : S} (h : s ≠ s') (P : Pauli (D.Qa s))
    (P' : Pauli (D.Qa s')) :
    symp (D.aux s P) (D.aux s' P') = 0 := by
  unfold CLData.aux
  rw [symp_relabel_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x _
  unfold relabel
  beta_reduce
  rw [Finsupp.mapDomain_of_notMem_range, sym1_zero_right]
  rintro ⟨y, hy⟩
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at hy
  exact h hy.1.symm

lemma aux_lay (D : CLData Q1 Q2 T S) (s : S) (P : Pauli (D.Qa s)) (q : Q2) (P' : Pauli Q1) :
    symp (D.aux s P) (D.lay q P') = 0 := by
  unfold CLData.aux
  rw [symp_relabel_left]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x _
  unfold CLData.lay relabel
  beta_reduce
  rw [Finsupp.mapDomain_of_notMem_range, sym1_zero_right]
  rintro ⟨y, hy⟩
  simp at hy

end P2M_7a23adff

open P2M_7a23adff

theorem solution {Q1 Q2 T S : Type} (D : CLData Q1 Q2 T S) (hD : D.IsValid) :
    (∀ (s : S) (Tf : Finset T), (∀ i, symp (∑ t ∈ Tf, D.h t) (D.e s i) = 0) →
      ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched) ∧
    (∀ Tf : Finset T, ∑ t ∈ Tf, D.h t = 0 →
      ∀ s, ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched) := by
  have key : ∀ (s : S) (Tf : Finset T), (∀ i, symp (∑ t ∈ Tf, D.h t) (D.e s i) = 0) →
      ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched := by
    intro s Tf hT
    apply Submodule.subset_span
    refine Or.inr ⟨?_, ?_⟩
    · apply Submodule.sum_mem
      intro t _
      apply Submodule.subset_span
      exact Or.inr ⟨(s, t), rfl⟩
    · rintro m ⟨s', i, rfl⟩
      rw [symp_sum_left]
      unfold CLData.hSwitch
      by_cases hss : s = s'
      · subst hss
        have hcomm : ∀ t, symp (D.aux s (D.Γ s (Sum.inl t)))
            (D.aux s (D.Γ s (Sum.inr i)) + ∑ q ∈ (D.f s).support, D.lay q (D.e s i)) =
            symp (D.h t) (D.e s i) := by
          intro t
          rw [symp_add_right, symp_sum_right, aux_aux_same,
            Finset.sum_eq_zero (fun q _ => aux_lay _ _ _ _ _), add_zero]
          have := hD.2.2.2.2.1 s (Sum.inl t) (Sum.inr i)
          simpa using this
        rw [Finset.sum_congr rfl (fun t _ => hcomm t), ← symp_sum_left]
        exact hT i
      · apply Finset.sum_eq_zero
        intro t _
        rw [symp_add_right, symp_sum_right, aux_aux_ne _ hss,
          Finset.sum_eq_zero (fun q _ => aux_lay _ _ _ _ _), add_zero]
  refine ⟨key, ?_⟩
  intro Tf h0 s
  apply key
  intro i
  rw [h0, symp_zero_left]
