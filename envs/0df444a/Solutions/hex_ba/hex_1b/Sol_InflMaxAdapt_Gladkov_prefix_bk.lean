-- Prove2me | solution 1 for InflMaxAdapt.Gladkov.prefix_bk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:54.80646+00:00
-- url     : https://prove2.me/submissions/b9f9d94a-1ecf-4d94-9397-c92607d616ff

import Mathlib
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern

namespace InflMaxAdapt
namespace Gladkov
namespace PBK

open FinBern

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ite_eq_ind {p : Prop} [Decidable p] : (if p then (1 : ℝ) else 0) = ind p := by
  by_cases hp : p <;> simp [ind, hp]

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem ind_add_le {a b c d : Prop} (h1 : a → c ∨ d) (h2 : b → c ∧ d) :
    ind a + ind b ≤ ind c + ind d := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [ind]

/-- The event at shared set `T`. -/
def Ev (P Q : Finset ι → Prop) (T C₁ C₂ : Finset ι) : Prop :=
  ∃ I J : Finset ι, I ⊆ C₁ ∧ J ⊆ splice T C₁ C₂ ∧ I ∩ J ∩ T = ∅ ∧ P I ∧ Q J

theorem disj_mono {I J T T' : Finset ι} (hT : T ⊆ T') (h : I ∩ J ∩ T' = ∅) : I ∩ J ∩ T = ∅ := by
  rw [← Finset.subset_empty, ← h]
  exact Finset.inter_subset_inter subset_rfl hT

theorem ev_same {P Q : Finset ι → Prop} {T : Finset ι} {e : ι} {C₁ C₂ : Finset ι}
    (h12 : e ∈ C₁ ↔ e ∈ C₂) (h : Ev P Q (insert e T) C₁ C₂) : Ev P Q T C₁ C₂ := by
  obtain ⟨I, J, hI, hJ, hd, hPI, hQJ⟩ := h
  refine ⟨I, J, hI, ?_, disj_mono (Finset.subset_insert _ _) hd, hPI, hQJ⟩
  intro x hx
  have := hJ hx
  simp only [splice, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
    at this ⊢
  by_cases hxe : x = e
  · subst hxe; tauto
  · tauto

theorem ten {P Q : Finset ι → Prop} {T : Finset ι} {e : ι} (he : e ∉ T) {C₁ C₂ : Finset ι}
    (h1 : e ∈ C₁) (h2 : e ∉ C₂) :
    (Ev P Q (insert e T) C₁ C₂ → Ev P Q T C₁ C₂ ∨ Ev P Q T (C₁.erase e) (insert e C₂)) ∧
    (Ev P Q (insert e T) (C₁.erase e) (insert e C₂) →
      Ev P Q T C₁ C₂ ∧ Ev P Q T (C₁.erase e) (insert e C₂)) := by
  constructor
  · rintro ⟨I, J, hI, hJ, hd, hPI, hQJ⟩
    have hd' := disj_mono (Finset.subset_insert e T) hd
    by_cases heJ : e ∈ J
    · have heI : e ∉ I := by
        intro heI
        have : e ∈ I ∩ J ∩ insert e T := by simp [heI, heJ]
        rw [hd] at this; simp at this
      right
      refine ⟨I, J, ?_, ?_, hd', hPI, hQJ⟩
      · intro x hx
        simp only [Finset.mem_erase]
        exact ⟨fun hxe => heI (hxe ▸ hx), hI hx⟩
      · intro x hx
        have := hJ hx
        simp only [splice, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_erase] at this ⊢
        by_cases hxe : x = e
        · subst hxe; tauto
        · tauto
    · left
      refine ⟨I, J, hI, ?_, hd', hPI, hQJ⟩
      intro x hx
      have := hJ hx
      simp only [splice, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_insert] at this ⊢
      by_cases hxe : x = e
      · subst hxe; tauto
      · tauto
  · rintro ⟨I, J, hI, hJ, hd, hPI, hQJ⟩
    have hd' := disj_mono (Finset.subset_insert e T) hd
    refine ⟨⟨I, J, hI.trans (Finset.erase_subset _ _), ?_, hd', hPI, hQJ⟩,
      ⟨I, J, hI, ?_, hd', hPI, hQJ⟩⟩
    · intro x hx
      have := hJ hx
      simp only [splice, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_erase] at this ⊢
      by_cases hxe : x = e
      · subst hxe; tauto
      · tauto
    · intro x hx
      have := hJ hx
      simp only [splice, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_erase] at this ⊢
      by_cases hxe : x = e
      · subst hxe; tauto
      · tauto

theorem step {P Q : Finset ι → Prop} (T : Finset ι) (e : ι) (he : e ∉ T) (C₁ C₂ : Finset ι) :
    ind (Ev P Q (insert e T) C₁ C₂) +
        ind (Ev P Q (insert e T) (splice {e} C₂ C₁) (splice {e} C₁ C₂)) ≤
      ind (Ev P Q T C₁ C₂) + ind (Ev P Q T (splice {e} C₂ C₁) (splice {e} C₁ C₂)) := by
  by_cases h1 : e ∈ C₁ <;> by_cases h2 : e ∈ C₂
  · have e1 : splice {e} C₂ C₁ = C₁ := by
      ext x; by_cases hx : x = e <;> simp_all [splice]
    have e2 : splice {e} C₁ C₂ = C₂ := by
      ext x; by_cases hx : x = e <;> simp_all [splice]
    rw [e1, e2]
    exact ind_add_le (fun h => Or.inl (ev_same (by tauto) h))
      (fun h => ⟨ev_same (by tauto) h, ev_same (by tauto) h⟩)
  · have e1 : splice {e} C₂ C₁ = C₁.erase e := by
      ext x; by_cases hx : x = e <;> simp_all [splice]
    have e2 : splice {e} C₁ C₂ = insert e C₂ := by
      ext x; by_cases hx : x = e <;> simp_all [splice]
    rw [e1, e2]
    exact ind_add_le (ten he h1 h2).1 (ten he h1 h2).2
  · have e1 : splice {e} C₂ C₁ = insert e C₁ := by
      ext x; by_cases hx : x = e <;> simp_all [splice]
    have e2 : splice {e} C₁ C₂ = C₂.erase e := by
      ext x; by_cases hx : x = e <;> simp_all [splice]
    rw [e1, e2]
    have H := ten (P := P) (Q := Q) he (Finset.mem_insert_self e C₁)
      (Finset.notMem_erase e C₂)
    rw [Finset.erase_insert h1, Finset.insert_erase h2] at H
    rw [add_comm, add_comm (ind (Ev P Q T C₁ C₂))]
    exact ind_add_le H.1 H.2
  · have e1 : splice {e} C₂ C₁ = C₁ := by
      ext x; by_cases hx : x = e <;> simp_all [splice]
    have e2 : splice {e} C₁ C₂ = C₂ := by
      ext x; by_cases hx : x = e <;> simp_all [splice]
    rw [e1, e2]
    exact ind_add_le (fun h => Or.inl (ev_same (by tauto) h))
      (fun h => ⟨ev_same (by tauto) h, ev_same (by tauto) h⟩)

theorem sum_le_of_invol {α : Type} [Fintype α] (σ : α → α) (hinv : Function.Involutive σ)
    (w g h : α → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w (σ x) = w x)
    (hpt : ∀ x, g x + g (σ x) ≤ h x + h (σ x)) :
    ∑ x, w x * g x ≤ ∑ x, w x * h x := by
  have hs : ∀ F : α → ℝ, ∑ x, F (σ x) = ∑ x, F x := fun F =>
    Equiv.sum_comp (Function.Involutive.toPerm σ hinv) F
  have Bg : ∑ x, w x * g x = ∑ x, w x * g (σ x) := by
    rw [← hs (fun x => w x * g x)]
    exact Finset.sum_congr rfl fun x _ => by rw [hw]
  have Bh : ∑ x, w x * h x = ∑ x, w x * h (σ x) := by
    rw [← hs (fun x => w x * h x)]
    exact Finset.sum_congr rfl fun x _ => by rw [hw]
  have key : ∑ x, w x * (g x + g (σ x)) ≤ ∑ x, w x * (h x + h (σ x)) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw0 x)
  simp only [mul_add, Finset.sum_add_distrib] at key
  linarith

theorem sq_eq (Sq : ℕ → Finset ι → Finset ι) (h0 : ∀ C, Sq 0 C = ∅)
    (hmono : ∀ t C, Sq t C ⊆ Sq (t + 1) C)
    (hstop : ∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq (t + 1) C' = Sq (t + 1) C) :
    ∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq t C' = Sq t C
  | 0 => fun C C' _ => by rw [h0, h0]
  | t + 1 => fun C C' h => hstop t C C' (by
      have hs := hmono t C
      calc C ∩ Sq t C = (C ∩ Sq (t + 1) C) ∩ Sq t C := by
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hs]
        _ = (C' ∩ Sq (t + 1) C) ∩ Sq t C := by rw [h]
        _ = C' ∩ Sq t C := by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hs])

theorem sum_step (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (Sq : ℕ → Finset ι → Finset ι)
    (h0 : ∀ C, Sq 0 C = ∅) (hmono : ∀ t C, Sq t C ⊆ Sq (t + 1) C)
    (hone : ∀ t C, (Sq (t + 1) C \ Sq t C).card ≤ 1)
    (hstop : ∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq (t + 1) C' = Sq (t + 1) C)
    (P Q : Finset ι → Prop) (m : ℕ) :
    ∑ C₁ : Finset ι, ∑ C₂ : Finset ι, pw r C₁ * pw r C₂ * ind (Ev P Q (Sq (m + 1) C₁) C₁ C₂) ≤
      ∑ C₁ : Finset ι, ∑ C₂ : Finset ι, pw r C₁ * pw r C₂ * ind (Ev P Q (Sq m C₁) C₁ C₂) := by
  let D : Finset ι → Finset ι := fun C => Sq (m + 1) C \ Sq m C
  let σ : Finset ι × Finset ι → Finset ι × Finset ι := fun x =>
    (splice (D x.1) x.2 x.1, splice (D x.1) x.1 x.2)
  have hk1 : ∀ x : Finset ι × Finset ι,
      Sq m (σ x).1 = Sq m x.1 ∧ Sq (m + 1) (σ x).1 = Sq (m + 1) x.1 := by
    intro x
    have hint : x.1 ∩ Sq m x.1 = (σ x).1 ∩ Sq m x.1 := by
      ext y
      simp only [σ, D, splice, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    exact ⟨sq_eq Sq h0 hmono hstop m _ _ hint, hstop m _ _ hint⟩
  have hD1 : ∀ x, D (σ x).1 = D x.1 := fun x => by
    show Sq (m + 1) (σ x).1 \ Sq m (σ x).1 = _
    rw [(hk1 x).1, (hk1 x).2]
  have hinv : Function.Involutive σ := by
    intro x
    have h := hD1 x
    show (splice (D (σ x).1) (σ x).2 (σ x).1, splice (D (σ x).1) (σ x).1 (σ x).2) = x
    rw [h]
    refine Prod.ext ?_ ?_
    · ext y
      simp only [σ, splice, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    · ext y
      simp only [σ, splice, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine sum_le_of_invol σ hinv (fun x => pw r x.1 * pw r x.2)
    (fun x => ind (Ev P Q (Sq (m + 1) x.1) x.1 x.2)) (fun x => ind (Ev P Q (Sq m x.1) x.1 x.2))
    (fun x => mul_nonneg (pw_nonneg hr _) (pw_nonneg hr _)) ?_ ?_
  · intro x
    show pw r (splice (D x.1) x.2 x.1) * pw r (splice (D x.1) x.1 x.2) = _
    rw [pw_splice, mul_comm]
  · intro x
    show _ + ind (Ev P Q (Sq (m + 1) (σ x).1) (σ x).1 (σ x).2) ≤
      _ + ind (Ev P Q (Sq m (σ x).1) (σ x).1 (σ x).2)
    rw [(hk1 x).1, (hk1 x).2]
    obtain ⟨C₁, C₂⟩ := x
    rcases Finset.eq_empty_or_nonempty (Sq (m + 1) C₁ \ Sq m C₁) with hE | ⟨e, he⟩
    · have hS : Sq (m + 1) C₁ = Sq m C₁ :=
        Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hE) (hmono m C₁)
      have hσ : σ (C₁, C₂) = (C₁, C₂) := by
        show (splice (Sq (m + 1) C₁ \ Sq m C₁) C₂ C₁, splice (Sq (m + 1) C₁ \ Sq m C₁) C₁ C₂) = _
        rw [hE]; simp [splice]
      rw [hσ]
      simp only [hS]
      exact le_refl _
    · have hE : Sq (m + 1) C₁ \ Sq m C₁ = {e} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨he, fun b hb => Finset.card_le_one.mp (hone m C₁) b hb e he⟩
      have hS : Sq (m + 1) C₁ = insert e (Sq m C₁) := by
        ext y
        have h1 := hmono m C₁
        have h2 : y ∈ Sq (m + 1) C₁ \ Sq m C₁ ↔ y = e := by rw [hE]; simp
        simp only [Finset.mem_sdiff] at h2
        simp only [Finset.mem_insert]
        constructor
        · intro hy; by_cases hy' : y ∈ Sq m C₁
          · exact Or.inr hy'
          · exact Or.inl (h2.mp ⟨hy, hy'⟩)
        · rintro (hy | hy)
          · exact (h2.mpr hy).1
          · exact h1 hy
      have heT : e ∉ Sq m C₁ := by
        have : e ∈ Sq (m + 1) C₁ \ Sq m C₁ := by rw [hE]; simp
        exact (Finset.mem_sdiff.mp this).2
      have hσ : σ (C₁, C₂) = (splice {e} C₂ C₁, splice {e} C₁ C₂) := by
        show (splice (Sq (m + 1) C₁ \ Sq m C₁) C₂ C₁, splice (Sq (m + 1) C₁ \ Sq m C₁) C₁ C₂) = _
        rw [hE]
      rw [hσ]
      simp only [hS]
      exact step (Sq m C₁) e heT C₁ C₂

theorem ev_empty {P Q : Finset ι → Prop} (hP : ∀ X Y, X ⊆ Y → P X → P Y)
    (hQ : ∀ X Y, X ⊆ Y → Q X → Q Y) (C₁ C₂ : Finset ι) : Ev P Q ∅ C₁ C₂ ↔ P C₁ ∧ Q C₂ := by
  have hs : splice ∅ C₁ C₂ = C₂ := by simp [splice]
  constructor
  · rintro ⟨I, J, hI, hJ, -, hPI, hQJ⟩
    rw [hs] at hJ
    exact ⟨hP _ _ hI hPI, hQ _ _ hJ hQJ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨C₁, C₂, subset_rfl, by rw [hs], by simp, h1, h2⟩

theorem main (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (Sq : ℕ → Finset ι → Finset ι)
    (h0 : ∀ C, Sq 0 C = ∅) (hmono : ∀ t C, Sq t C ⊆ Sq (t + 1) C)
    (hone : ∀ t C, (Sq (t + 1) C \ Sq t C).card ≤ 1)
    (hstop : ∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq (t + 1) C' = Sq (t + 1) C)
    (P Q : Finset ι → Prop) (hP : ∀ X Y, X ⊆ Y → P X → P Y) (hQ : ∀ X Y, X ⊆ Y → Q X → Q Y) :
    ∀ n : ℕ, ∑ C₁ : Finset ι, ∑ C₂ : Finset ι, pw r C₁ * pw r C₂ * ind (Ev P Q (Sq n C₁) C₁ C₂) ≤
      (∑ C : Finset ι, pw r C * ind (P C)) * ∑ C : Finset ι, pw r C * ind (Q C)
  | 0 => by
    simp only [h0]
    rw [Finset.sum_mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun C₁ _ => Finset.sum_congr rfl fun C₂ _ => ?_
    rw [(propext (ev_empty hP hQ C₁ C₂) : Ev P Q ∅ C₁ C₂ = (P C₁ ∧ Q C₂)), ind_and]
    ring
  | n + 1 => (sum_step r hr Sq h0 hmono hone hstop P Q n).trans
      (main r hr Sq h0 hmono hone hstop P Q hP hQ n)

end PBK
end Gladkov
end InflMaxAdapt

open InflMaxAdapt.FinBern in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (Sq : ℕ → Finset ι → Finset ι)
    (h0 : ∀ C, Sq 0 C = ∅)
    (hmono : ∀ t C, Sq t C ⊆ Sq (t + 1) C)
    (hone : ∀ t C, (Sq (t + 1) C \ Sq t C).card ≤ 1)
    (hstop : ∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq (t + 1) C' = Sq (t + 1) C)
    (P Q : Finset ι → Prop) (hP : ∀ X Y, X ⊆ Y → P X → P Y) (hQ : ∀ X Y, X ⊆ Y → Q X → Q Y)
    [DecidablePred P] [DecidablePred Q] (n : ℕ) :
    ∑ C₁ : Finset ι, ∑ C₂ : Finset ι, pw r C₁ * pw r C₂ *
      (if ∃ I J : Finset ι, I ⊆ C₁ ∧ J ⊆ splice (Sq n C₁) C₁ C₂ ∧ I ∩ J ∩ Sq n C₁ = ∅ ∧
          P I ∧ Q J then (1 : ℝ) else 0) ≤
      (∑ C : Finset ι, pw r C * (if P C then (1 : ℝ) else 0)) *
        ∑ C : Finset ι, pw r C * (if Q C then (1 : ℝ) else 0) := by
  simp only [InflMaxAdapt.Gladkov.PBK.ite_eq_ind]
  exact InflMaxAdapt.Gladkov.PBK.main r hr Sq h0 hmono hone hstop P Q hP hQ n
