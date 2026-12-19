-- Prove2me | solution 1 for AutobidInapprox.equilibrium_optima_attained
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:36:32.241082+00:00
-- url     : https://prove2.me/submissions/b67c002e-f4fc-459e-9ea5-103af8484c0e

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_20.hex_9e.Thm_AutobidInapprox_proposition_2_4_existence

noncomputable section
open Classical
open AutobidInapprox Filter Topology

namespace P24O

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

abbrev E (N S : Type) := (N → ℝ) × (N → S → ℝ)

theorem continuous_fold_max (j : S) (s : Finset N) :
    Continuous (fun m : N → ℝ => s.fold max 0 (fun i' => m i' * I.val i' j)) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact ((continuous_apply a).mul continuous_const).max ih

theorem continuous_price (i : N) (j : S) : Continuous (fun m : N → ℝ => I.price m i j) := by
  unfold Instance.price Instance.highestOther Instance.bid
  exact continuous_const.max (continuous_fold_max I j _)

theorem cont_price_E (i : N) (j : S) : Continuous fun z : E N S => I.price z.1 i j :=
  (continuous_price I i j).comp continuous_fst

theorem continuous_revenue : Continuous fun z : E N S => I.revenue z.1 z.2 := by
  unfold Instance.revenue
  have := cont_price_E I
  fun_prop

theorem continuous_welfare : Continuous fun z : E N S => I.welfare z.2 := by
  unfold Instance.welfare
  fun_prop

theorem isClosed_imp_pos {f : E N S → ℝ} (hf : Continuous f) {P : E N S → Prop}
    (hP : IsClosed {z | P z}) : IsClosed {z | 0 < f z → P z} := by
  have : {z | 0 < f z → P z} = {z | f z ≤ 0} ∪ {z | P z} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h; by_cases h0 : 0 < f z
      · exact Or.inr (h h0)
      · exact Or.inl (not_lt.1 h0)
    · rintro (h | h) h0
      · linarith
      · exact h
  rw [this]; exact (isClosed_le hf continuous_const).union hP

theorem isClosed_imp_ne {f : E N S → ℝ} (hf : Continuous f) (c : ℝ) {P : E N S → Prop}
    (hP : IsClosed {z | P z}) : IsClosed {z | f z ≠ c → P z} := by
  have : {z | f z ≠ c → P z} = {z | f z = c} ∪ {z | P z} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h; by_cases h0 : f z = c
      · exact Or.inl h0
      · exact Or.inr (h h0)
    · rintro (h | h) h0
      · exact absurd h h0
      · exact h
  rw [this]; exact (isClosed_eq hf continuous_const).union hP

/-- The equilibrium conditions for an instance without reserve prices and with autobidders. -/
def Qset : Set (E N S) :=
  {z | (∀ i, 1 ≤ z.1 i ∧ z.1 i ≤ I.M) ∧ (∀ i j, 0 ≤ z.2 i j ∧ z.2 i j ≤ 1) ∧
    (∀ i j, 0 < z.2 i j → (∀ i', z.1 i' * I.val i' j ≤ z.1 i * I.val i j) ∧
      0 ≤ z.1 i * I.val i j) ∧
    (∀ j, ∑ i, z.2 i j = 1) ∧
    (∀ i, ∑ j, z.2 i j * I.price z.1 i j ≤ ∑ j, z.2 i j * I.val i j) ∧
    (∀ i, z.1 i ≠ I.M → ∑ j, z.2 i j * I.val i j = ∑ j, z.2 i j * I.price z.1 i j)}

theorem mem_Qset_iff [Nonempty N] (hNR : I.NoReserve) (z : E N S) :
    z ∈ Qset I ↔ I.IsEquilibrium z.1 z.2 := by
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j, max_self]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, fun i j hp => ⟨(h3 i j hp).1, ?_⟩, fun j => ⟨(h4 j).le, fun h => ?_⟩, h5, h6⟩
    · rw [heff]; exact (h3 i j hp).2
    · rw [h4 j] at h; exact absurd h (lt_irrefl 1)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, fun i j hp => ⟨(h3 i j hp).1, ?_⟩, fun j => ?_, h5, h6⟩
    · have := (h3 i j hp).2; rwa [heff] at this
    · rcases (h4 j).1.lt_or_eq with h | h
      · exfalso
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid z.1 i j)
          Finset.univ_nonempty
        have := ((h4 j).2 h i (fun i' => hi i' (Finset.mem_univ _))).1
        rw [heff] at this; exact lt_irrefl 0 this
      · exact h

theorem isClosed_Qset : IsClosed (Qset I) := by
  have cm : ∀ i, Continuous fun z : E N S => z.1 i := fun i => by fun_prop
  have cx : ∀ i j, Continuous fun z : E N S => z.2 i j := fun i j => by fun_prop
  have cp := cont_price_E I
  unfold Qset
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (IsClosed.inter
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_) (IsClosed.inter
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_) (IsClosed.inter
    (isClosed_iInter fun j => ?_) (IsClosed.inter (isClosed_iInter fun i => ?_)
    (isClosed_iInter fun i => ?_)))))
  · exact (isClosed_le continuous_const (cm i)).inter (isClosed_le (cm i) continuous_const)
  · exact (isClosed_le continuous_const (cx i j)).inter (isClosed_le (cx i j) continuous_const)
  · apply isClosed_imp_pos (cx i j)
    simp only [Set.setOf_and, Set.setOf_forall]
    exact (isClosed_iInter fun i' => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_imp_ne (cm i) I.M (isClosed_eq (by fun_prop) (by fun_prop))

theorem isCompact_Qset : IsCompact (Qset I) := by
  have hc : IsCompact ((Set.univ.pi fun _ : N => Set.Icc (1 : ℝ) I.M) ×ˢ
      (Set.univ.pi fun _ : N => Set.univ.pi fun _ : S => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset (isClosed_Qset I) ?_
  rintro ⟨m, x⟩ ⟨hm, hx, _⟩
  exact ⟨fun i _ => hm i, fun i _ j _ => hx i j⟩

end P24O

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) :
    (∃ m x, I.IsEquilibrium m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → I.revenue m' x' ≤ I.revenue m x) ∧
    (∃ m x, I.IsEquilibrium m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → I.revenue m x ≤ I.revenue m' x') ∧
    (∃ m x, I.IsEquilibrium m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → I.welfare x' ≤ I.welfare x) ∧
    (∃ m x, I.IsEquilibrium m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → I.welfare x ≤ I.welfare x') := by
  obtain ⟨m0, x0, h0⟩ := proposition_2_4_existence I hV hNR
  rcases isEmpty_or_nonempty N with hN | hN
  · have hr : ∀ m x, I.revenue m x = 0 := fun m x => by simp [Instance.revenue]
    have hw : ∀ x, I.welfare x = 0 := fun x => by simp [Instance.welfare]
    refine ⟨⟨m0, x0, h0, fun m' x' _ => by rw [hr, hr]⟩, ⟨m0, x0, h0, fun m' x' _ => by rw [hr, hr]⟩,
      ⟨m0, x0, h0, fun m' x' _ => by rw [hw, hw]⟩, ⟨m0, x0, h0, fun m' x' _ => by rw [hw, hw]⟩⟩
  · have hQne : (P24O.Qset I).Nonempty := ⟨(m0, x0), (P24O.mem_Qset_iff I hNR _).2 h0⟩
    have hK := P24O.isCompact_Qset I
    have hiff := P24O.mem_Qset_iff I hNR
    obtain ⟨⟨m1, x1⟩, hz1, hmax1⟩ :=
      hK.exists_isMaxOn hQne (P24O.continuous_revenue I).continuousOn
    obtain ⟨⟨m2, x2⟩, hz2, hmin2⟩ :=
      hK.exists_isMinOn hQne (P24O.continuous_revenue I).continuousOn
    obtain ⟨⟨m3, x3⟩, hz3, hmax3⟩ :=
      hK.exists_isMaxOn hQne (P24O.continuous_welfare I).continuousOn
    obtain ⟨⟨m4, x4⟩, hz4, hmin4⟩ :=
      hK.exists_isMinOn hQne (P24O.continuous_welfare I).continuousOn
    refine ⟨⟨m1, x1, (hiff _).1 hz1, fun m' x' h' => ?_⟩, ⟨m2, x2, (hiff _).1 hz2, fun m' x' h' => ?_⟩,
      ⟨m3, x3, (hiff _).1 hz3, fun m' x' h' => ?_⟩, ⟨m4, x4, (hiff _).1 hz4, fun m' x' h' => ?_⟩⟩
    · exact isMaxOn_iff.1 hmax1 (m', x') ((hiff (m', x')).2 h')
    · exact isMinOn_iff.1 hmin2 (m', x') ((hiff (m', x')).2 h')
    · exact isMaxOn_iff.1 hmax3 (m', x') ((hiff (m', x')).2 h')
    · exact isMinOn_iff.1 hmin4 (m', x') ((hiff (m', x')).2 h')
