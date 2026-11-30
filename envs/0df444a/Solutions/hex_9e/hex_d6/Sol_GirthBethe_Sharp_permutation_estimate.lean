-- Prove2me | solution 1 for GirthBethe.Sharp.permutation_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:32:29.037145+00:00
-- url     : https://prove2.me/submissions/9a483560-b34a-4b08-b28c-2fc398d60e4b

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw
import Theorems.hex_92.hex_28.Thm_GirthBethe_Sharp_gamma_deletion_identity
import Theorems.hex_20.hex_3a.Thm_GirthBethe_Sharp_gamma_concave
import Theorems.hex_4a.hex_a5.Thm_GirthBethe_Sharp_localFun_embedding_invariant
import Theorems.hex_42.hex_1a.Thm_GirthBethe_Sharp_inverse_information_identity

open Finset

namespace GBx_PERM
open Finset GirthBethe.Sharp

variable {Ω α β : Type*} [Fintype Ω]

theorem law_apply (P : Ω → ℝ) (U : Ω → α) (a : α) :
    law P U a = ∑ ω, (by classical exact if U ω = a then P ω else 0) := by
  classical
  unfold law
  rw [Finset.sum_filter]

theorem law_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (a : α) : 0 ≤ law P U a := by
  classical
  unfold law
  exact Finset.sum_nonneg (fun ω _ => hP ω)

theorem law_total [Fintype α] (P : Ω → ℝ) (U : Ω → α) : ∑ a, law P U a = ∑ ω, P ω := by
  classical
  simp only [law_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp

theorem law_pair_sum_left [Fintype α] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (y : β) :
    ∑ u, law P (fun ω => (U ω, Y ω)) (u, y) = law P Y y := by
  classical
  simp only [law_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : Y ω = y
  · simp [h]
  · simp [h]

theorem law_pair_sum_right [Fintype β] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (u : α) :
    ∑ y, law P (fun ω => (U ω, Y ω)) (u, y) = law P U u := by
  classical
  simp only [law_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : U ω = u
  · simp [h]
  · simp [h]

theorem law_pair_le {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (Y : Ω → β) (u : α) (y : β) :
    law P (fun ω => (U ω, Y ω)) (u, y) ≤ law P Y y := by
  classical
  simp only [law_apply]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases h : Y ω = y
  · by_cases h' : U ω = u
    · simp [h, h']
    · simp [h, h', hP ω]
  · simp [h]

theorem condLaw_num (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (u : α) (y : β) :
    (by classical exact ∑ ω with U ω = u ∧ Y ω = y, P ω) = law P (fun ω => (U ω, Y ω)) (u, y) := by
  classical
  unfold law
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω; simp

theorem condLaw_of_ne (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (y : β) (h : law P Y y ≠ 0) (u : α) :
    condLaw P U Y y u = law P (fun ω => (U ω, Y ω)) (u, y) / law P Y y := by
  classical
  unfold condLaw
  rw [if_neg h]
  congr 1
  exact condLaw_num P U Y u y

theorem condLaw_of_eq (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (y : β) (h : law P Y y = 0) :
    condLaw P U Y y = law P U := by
  classical
  unfold condLaw
  rw [if_pos h]

theorem mul_condLaw {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (Y : Ω → β) (y : β) (u : α) :
    law P Y y * condLaw P U Y y u = law P (fun ω => (U ω, Y ω)) (u, y) := by
  by_cases h : law P Y y = 0
  · rw [h, zero_mul]
    have := law_pair_le hP U Y u y
    have := law_nonneg hP (fun ω => (U ω, Y ω)) (u, y)
    linarith
  · rw [condLaw_of_ne P U Y y h]
    field_simp

theorem law_mem [Fintype α] {P : Ω → ℝ} (hP : P ∈ stdSimplex ℝ Ω) (U : Ω → α) :
    law P U ∈ stdSimplex ℝ α :=
  ⟨fun a => law_nonneg hP.1 U a, by rw [law_total]; exact hP.2⟩

theorem condLaw_mem [Fintype α] [Fintype β] {P : Ω → ℝ} (hP : P ∈ stdSimplex ℝ Ω)
    (U : Ω → α) (Y : Ω → β) (y : β) : condLaw P U Y y ∈ stdSimplex ℝ α := by
  by_cases h : law P Y y = 0
  · rw [condLaw_of_eq P U Y y h]; exact law_mem hP U
  · have hpos : 0 < law P Y y := lt_of_le_of_ne (law_nonneg hP.1 Y y) (Ne.symm h)
    refine ⟨fun a => ?_, ?_⟩
    · rw [condLaw_of_ne P U Y y h]
      exact div_nonneg (law_nonneg hP.1 _ _) hpos.le
    · simp only [condLaw_of_ne P U Y y h]
      rw [← Finset.sum_div, law_pair_sum_left]
      field_simp

/-- `L(U) = ∑_y P(Y=y) L(U|Y=y)`. -/
theorem law_eq_sum_condLaw [Fintype β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (Y : Ω → β) :
    law P U = ∑ y, law P Y y • condLaw P U Y y := by
  funext u
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_condLaw hP]
  rw [law_pair_sum_right]

end GBx_PERM

namespace GBx_PERM
open Finset GirthBethe.Sharp

section transfer
variable {B : Type*} [Fintype B] [DecidableEq B]

theorem gamma_equiv {C : Type*} [Fintype C] [DecidableEq C] (e : C ≃ B) (q : B → ℝ) :
    gammaFun (q ∘ e) = gammaFun q :=
  (localFun_embedding_invariant e.toEmbedding q
    (fun x hx => absurd ⟨e.symm x, by simp⟩ hx)).2.2.2.2

theorem localBethe_equiv {C : Type*} [Fintype C] [DecidableEq C] (e : C ≃ B) (q : B → ℝ) :
    localBethe (q ∘ e) = localBethe q :=
  (localFun_embedding_invariant e.toEmbedding q
    (fun x hx => absurd ⟨e.symm x, by simp⟩ hx)).2.2.1

theorem simplex_comp {C : Type*} [Fintype C] (e : C ≃ B) {x : B → ℝ}
    (hx : x ∈ stdSimplex ℝ B) : x ∘ e ∈ stdSimplex ℝ C :=
  ⟨fun c => hx.1 (e c), by rw [← hx.2]; exact Equiv.sum_comp e x⟩

theorem gamma_concave_gen [Nonempty B] : ConcaveOn ℝ (stdSimplex ℝ B) gammaFun := by
  have hn : 1 ≤ Fintype.card B := Fintype.card_pos
  have hc := gamma_concave (Fintype.card B) hn
  refine ⟨convex_stdSimplex ℝ B, ?_⟩
  intro x hx y hy a b ha hb hab
  have := hc.2 (simplex_comp (Fintype.equivFin B).symm hx)
    (simplex_comp (Fintype.equivFin B).symm hy) ha hb hab
  have h1 : (a • (x ∘ (Fintype.equivFin B).symm) + b • (y ∘ (Fintype.equivFin B).symm)) =
      (a • x + b • y) ∘ (Fintype.equivFin B).symm := by
    funext c; simp
  rw [h1, gamma_equiv, gamma_equiv, gamma_equiv] at this
  exact this

theorem wD_equiv {C : Type*} [Fintype C] [DecidableEq C] (e : C ≃ B) (q : B → ℝ) (i : C) :
    weightedDeletion (q ∘ e) i = weightedDeletion q (e i) := by
  unfold weightedDeletion
  simp only [Function.comp_apply]
  split_ifs with h
  · rfl
  · congr 1
    let g : {j : C // j ≠ i} ≃ {k : B // k ≠ e i} :=
      { toFun := fun j => ⟨e j, fun h' => j.2 (e.injective h')⟩
        invFun := fun k => ⟨e.symm k, fun h' => k.2 (by simpa using congrArg e h')⟩
        left_inv := fun j => by ext; simp
        right_inv := fun k => by ext; simp }
    have : deletion (q ∘ e) i = deletion q (e i) ∘ g := by
      funext j; simp [deletion, g]
    rw [this, gamma_equiv]

theorem deletion_identity_gen (q : B → ℝ) (hq : q ∈ stdSimplex ℝ B) :
    (Fintype.card B : ℝ) * gammaFun q = localBethe q + ∑ b, weightedDeletion q b := by
  have h := gamma_deletion_identity (Fintype.card B) (q ∘ (Fintype.equivFin B).symm)
    (simplex_comp _ hq)
  rw [gamma_equiv, localBethe_equiv] at h
  simp only [wD_equiv] at h
  rw [Equiv.sum_comp (Fintype.equivFin B).symm (fun b => weightedDeletion q b)] at h
  exact h

theorem gamma_unit_one : gammaFun (fun _ : Unit => (1:ℝ)) = 0 := by
  have h := deletion_identity_gen (B := Unit) (fun _ => 1) ⟨fun _ => zero_le_one, by simp⟩
  simp [weightedDeletion, localBethe, shannon, compEntropy, FuchsThesis.Types.entropy] at h
  exact h

theorem gamma_delta (b : B) : gammaFun (fun c => if c = b then (1:ℝ) else 0) = 0 := by
  let f : Unit ↪ B := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := (localFun_embedding_invariant f (fun c => if c = b then (1:ℝ) else 0)
    (fun x hx => by
      have : x ≠ b := fun h => hx ⟨(), h.symm⟩
      simp [this])).2.2.2.2
  rw [← h]
  have : ((fun c => if c = b then (1:ℝ) else 0) ∘ f) = fun _ => 1 := by
    funext u; show (if b = b then (1:ℝ) else 0) = 1; simp
  rw [this]; exact gamma_unit_one

end transfer

section bij
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem sum_ite_equiv (e : A ≃ B) (s : Finset A) (b : B) (f : ℝ) {dec : ∀ a, Decidable (e a = b)} :
    ∑ a ∈ s, (if e a = b then f else 0) = if e.symm b ∈ s then f else 0 := by
  by_cases hm : e.symm b ∈ s
  · rw [if_pos hm, Finset.sum_eq_single_of_mem (e.symm b) hm]
    · rw [if_pos (by simp)]
    · intro a _ ha; rw [if_neg]; intro h; apply ha; rw [← h]; simp
  · rw [if_neg hm]; apply Finset.sum_eq_zero; intro a ha; rw [if_neg]; intro h
    apply hm; rw [← h]; simpa using ha

theorem col_sum (P : Ω → ℝ) (X : Ω → A ≃ B) (b : B) :
    ∑ a, law P (fun ω => X ω a) b = ∑ ω, P ω := by
  simp only [law_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_eq_single ((X ω).symm b)]
  · rw [if_pos (by simp)]
  · intro a _ ha; rw [if_neg]; intro h; apply ha; rw [← h]; simp
  · intro h; exact absurd (mem_univ _) h

theorem pair_sum (P : Ω → ℝ) (X : Ω → A ≃ B) (a0 : A) (c b : B) :
    ∑ a ∈ univ.erase a0, law P (fun ω => (X ω a0, X ω a)) (c, b) =
      if c = b then 0 else law P (fun ω => X ω a0) c := by
  simp only [law_apply]
  rw [Finset.sum_comm]
  split_ifs with hcb
  · apply Finset.sum_eq_zero; intro ω _
    apply Finset.sum_eq_zero; intro a ha
    rw [if_neg]; intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : a = a0 := (X ω).injective (by rw [h1, h2, hcb])
    exact (Finset.mem_erase.1 ha).1 this
  · refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases h1 : X ω a0 = c
    · rw [if_pos h1]
      rw [Finset.sum_eq_single_of_mem ((X ω).symm b)]
      · rw [if_pos]; simp [h1]
      · simp only [mem_erase, mem_univ, and_true]
        intro h; apply hcb; rw [← h1, ← h]; simp
      · intro a _ ha; rw [if_neg]; intro h; simp only [Prod.mk.injEq] at h
        apply ha; rw [← h.2]; simp
    · rw [if_neg h1]; apply Finset.sum_eq_zero; intro a _; rw [if_neg]; intro h
      simp only [Prod.mk.injEq] at h; exact h1 h.1

theorem self_term (P : Ω → ℝ) (J : Ω → B) (b : B) :
    law P J b * gammaFun (condLaw P J J b) = 0 := by
  by_cases h : law P J b = 0
  · rw [h, zero_mul]
  · have : condLaw P J J b = fun c => if c = b then 1 else 0 := by
      funext c
      rw [condLaw_of_ne P J J b h]
      by_cases hc : c = b
      · subst hc
        rw [if_pos rfl]
        have : law P (fun ω => (J ω, J ω)) (c, c) = law P J c := by
          simp only [law_apply]
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          by_cases hω : J ω = c
          · simp [hω]
          · simp [hω]
        rw [this, div_self h]
      · rw [if_neg hc]
        have : law P (fun ω => (J ω, J ω)) (c, b) = 0 := by
          simp only [law_apply]
          apply Finset.sum_eq_zero; intro ω _; rw [if_neg]; intro h'
          simp only [Prod.mk.injEq] at h'; exact hc (h'.1.symm.trans h'.2)
        rw [this, zero_div]
    rw [this, gamma_delta, mul_zero]

theorem column_bound (P : Ω → ℝ) (hP : P ∈ stdSimplex ℝ Ω) (X : Ω → A ≃ B) (a0 : A) (b : B) :
    ∑ a ∈ univ.erase a0, law P (fun ω => X ω a) b *
        gammaFun (condLaw P (fun ω => X ω a0) (fun ω => X ω a) b)
      ≤ weightedDeletion (law P (fun ω => X ω a0)) b := by
  have hc0 : ∀ a, 0 ≤ law P (fun ω => X ω a) b := fun a => law_nonneg hP.1 _ b
  have hcsum : ∑ a ∈ univ.erase a0, law P (fun ω => X ω a) b =
      1 - law P (fun ω => X ω a0) b := by
    have h1 := col_sum P X b
    rw [hP.2, ← Finset.add_sum_erase univ _ (mem_univ a0)] at h1
    linarith
  unfold weightedDeletion
  split_ifs with hqb
  · rw [hqb, sub_self] at hcsum
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hc0 a)).1 hcsum
    apply le_of_eq
    apply Finset.sum_eq_zero; intro a ha; rw [hz a ha, zero_mul]
  · have hle : law P (fun ω => X ω a0) b ≤ 1 := by
      have := Finset.sum_nonneg (fun a (_ : a ∈ univ.erase a0) => hc0 a)
      linarith
    have hpos : 0 < 1 - law P (fun ω => X ω a0) b :=
      lt_of_le_of_ne (sub_nonneg.2 hle) (fun h => hqb (by linarith))
    haveI : Nonempty B := ⟨b⟩
    have hJ := (gamma_concave_gen (B := B)).le_map_sum (t := univ.erase a0)
      (w := fun a => law P (fun ω => X ω a) b / (1 - law P (fun ω => X ω a0) b))
      (p := fun a => condLaw P (fun ω => X ω a0) (fun ω => X ω a) b)
      (fun a _ => div_nonneg (hc0 a) hpos.le)
      (by rw [← Finset.sum_div, hcsum, div_self hpos.ne'])
      (fun a _ => condLaw_mem hP _ _ b)
    have hbar : (∑ a ∈ univ.erase a0, (law P (fun ω => X ω a) b /
          (1 - law P (fun ω => X ω a0) b)) • condLaw P (fun ω => X ω a0) (fun ω => X ω a) b)
        = fun c' => if c' = b then 0 else
            law P (fun ω => X ω a0) c' / (1 - law P (fun ω => X ω a0) b) := by
      funext c'
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∀ a, law P (fun ω => X ω a) b / (1 - law P (fun ω => X ω a0) b) *
          condLaw P (fun ω => X ω a0) (fun ω => X ω a) b c' =
          law P (fun ω => (X ω a0, X ω a)) (c', b) / (1 - law P (fun ω => X ω a0) b) := by
        intro a; rw [div_mul_eq_mul_div, mul_condLaw hP.1]
      simp only [this]
      rw [← Finset.sum_div, pair_sum]
      split_ifs <;> simp
    rw [hbar] at hJ
    have hdel : gammaFun (fun c' => if c' = b then (0:ℝ) else
          law P (fun ω => X ω a0) c' / (1 - law P (fun ω => X ω a0) b)) =
        gammaFun (deletion (law P (fun ω => X ω a0)) b) := by
      have := (localFun_embedding_invariant (Function.Embedding.subtype (fun i => i ≠ b))
        (fun c' => if c' = b then (0:ℝ) else
          law P (fun ω => X ω a0) c' / (1 - law P (fun ω => X ω a0) b)) ?_).2.2.2.2
      · rw [← this]; congr 1; funext i; simp [deletion, i.2]
      · intro x hx
        have : x = b := by
          by_contra h; exact hx ⟨⟨x, h⟩, rfl⟩
        simp [this]
    rw [hdel] at hJ
    calc ∑ a ∈ univ.erase a0, law P (fun ω => X ω a) b *
          gammaFun (condLaw P (fun ω => X ω a0) (fun ω => X ω a) b)
        = (1 - law P (fun ω => X ω a0) b) * ∑ a ∈ univ.erase a0,
            (law P (fun ω => X ω a) b / (1 - law P (fun ω => X ω a0) b)) •
              gammaFun (condLaw P (fun ω => X ω a0) (fun ω => X ω a) b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [smul_eq_mul]; field_simp
      _ ≤ (1 - law P (fun ω => X ω a0) b) *
            gammaFun (deletion (law P (fun ω => X ω a0)) b) :=
          mul_le_mul_of_nonneg_left hJ hpos.le

/-- Lemma 5.3 for an arbitrary random bijection `X : Ω → (A ≃ B)`. -/
theorem perm_ineq_gen (P : Ω → ℝ) (hP : P ∈ stdSimplex ℝ Ω) (X : Ω → A ≃ B) (a0 : A) :
    localBethe (law P (fun ω => X ω a0)) ≤
      ∑ a, infoGain gammaFun P (fun ω => X ω a0) (fun ω => X ω a) := by
  rcases isEmpty_or_nonempty Ω with hE | hne
  · exfalso; have := hP.2; rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨ω0⟩ := hne
  have hcard : Fintype.card A = Fintype.card B := Fintype.card_congr (X ω0)
  haveI : Nonempty B := ⟨X ω0 a0⟩
  have hid := deletion_identity_gen (law P (fun ω => X ω a0)) (law_mem hP _)
  unfold infoGain
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [Finset.sum_comm]
  have hb : ∀ b, ∑ a, law P (fun ω => X ω a) b *
      gammaFun (condLaw P (fun ω => X ω a0) (fun ω => X ω a) b) ≤
      weightedDeletion (law P (fun ω => X ω a0)) b := by
    intro b
    rw [← Finset.add_sum_erase univ _ (mem_univ a0)]
    rw [self_term P (fun ω => X ω a0) b, zero_add]
    exact column_bound P hP X a0 b
  have := Finset.sum_le_sum (fun b (_ : b ∈ univ) => hb b)
  linarith

end bij
end GBx_PERM


namespace GBx_PERM
open Finset GirthBethe.Sharp

section recode
variable {Ω : Type*} [Fintype Ω]

theorem law_recode {α α' : Type*} (g : α → α') (hg : Function.Injective g) (P : Ω → ℝ)
    (U : Ω → α) (a : α) : law P (fun ω => g (U ω)) (g a) = law P U a := by
  simp only [law_apply]
  refine sum_congr rfl (fun ω _ => ?_)
  by_cases h : U ω = a
  · simp [h]
  · rw [if_neg h, if_neg (fun h' => h (hg h'))]

theorem law_recode_off {α α' : Type*} (g : α → α') (P : Ω → ℝ) (U : Ω → α) (x : α')
    (hx : x ∉ Set.range g) : law P (fun ω => g (U ω)) x = 0 := by
  simp only [law_apply]
  apply sum_eq_zero; intro ω _
  rw [if_neg]; intro h; exact hx ⟨U ω, h⟩

theorem condLaw_recode {α α' β : Type*} (g : α → α') (hg : Function.Injective g) (P : Ω → ℝ)
    (U : Ω → α) (Y : Ω → β) (y : β) (a : α) :
    condLaw P (fun ω => g (U ω)) Y y (g a) = condLaw P U Y y a := by
  by_cases hy : law P Y y = 0
  · rw [condLaw_of_eq _ _ _ _ hy, condLaw_of_eq _ _ _ _ hy, law_recode g hg]
  · rw [condLaw_of_ne _ _ _ _ hy, condLaw_of_ne _ _ _ _ hy]
    have hinj : Function.Injective (fun p : α × β => (g p.1, p.2)) := by
      intro p p' h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hg h.1) h.2
    have := law_recode (fun p : α × β => (g p.1, p.2)) hinj P (fun ω => (U ω, Y ω)) (a, y)
    rw [← this]

theorem condLaw_recode_off {α α' β : Type*} (g : α → α') (P : Ω → ℝ)
    (U : Ω → α) (Y : Ω → β) (y : β) (x : α') (hx : x ∉ Set.range g) :
    condLaw P (fun ω => g (U ω)) Y y x = 0 := by
  by_cases hy : law P Y y = 0
  · rw [condLaw_of_eq _ _ _ _ hy, law_recode_off g P U x hx]
  · rw [condLaw_of_ne _ _ _ _ hy]
    have := law_recode_off (fun p : α × β => (g p.1, p.2)) P (fun ω => (U ω, Y ω)) (x, y)
      (by rintro ⟨p, hp⟩; simp only [Prod.mk.injEq] at hp; exact hx ⟨p.1, hp.1⟩)
    rw [show law P (fun ω => (g (U ω), Y ω)) (x, y) = 0 from this, zero_div]

theorem infoGain_recode {α α' β : Type*} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α'] [Fintype β] (P : Ω → ℝ) (g : α ↪ α') (U : Ω → α) (Y : Ω → β) :
    infoGain gammaFun P U Y = infoGain gammaFun P (fun ω => g (U ω)) Y := by
  unfold infoGain
  have h1 : law P U = law P (fun ω => g (U ω)) ∘ g := by
    funext a; exact (law_recode g g.injective P U a).symm
  have h2 : ∀ y, condLaw P U Y y = condLaw P (fun ω => g (U ω)) Y y ∘ g := by
    intro y; funext a; exact (condLaw_recode g g.injective P U Y y a).symm
  rw [h1, (localFun_embedding_invariant g _ (fun x hx => law_recode_off g P U x hx)).2.2.2.2]
  congr 1
  refine sum_congr rfl (fun y _ => ?_)
  rw [h2 y, (localFun_embedding_invariant g _
    (fun x hx => condLaw_recode_off g P U Y y x hx)).2.2.2.2]

end recode

section matchsec
variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {E : Finset (L × R)}

theorem gL_inj (u : L) : Function.Injective (fun e : IncEdge E (Sum.inl u) => e.1.1.2) := by
  intro e e' h
  have h1 : e.1.1.1 = u := e.2
  have h2 : e'.1.1.1 = u := e'.2
  exact Subtype.ext (Subtype.ext (Prod.ext (h1.trans h2.symm) h))

theorem gR_inj (w : R) : Function.Injective (fun e : IncEdge E (Sum.inr w) => e.1.1.1) := by
  intro e e' h
  have h1 : e.1.1.2 = w := e.2
  have h2 : e'.1.1.2 = w := e'.2
  exact Subtype.ext (Subtype.ext (Prod.ext h (h1.trans h2.symm)))

theorem infoGain_Z_inl (μ : PerfMatching E → ℝ) (v u : L) :
    infoGain gammaFun μ (matchZ (Sum.inl v)) (matchX u) =
      infoGain gammaFun μ (matchX v) (matchX u) :=
  infoGain_recode μ ⟨_, gL_inj v⟩ (matchZ (Sum.inl v)) (matchX u)

theorem infoGain_Z_inr (μ : PerfMatching E → ℝ) (w : R) (u : L) :
    infoGain gammaFun μ (matchZ (Sum.inr w)) (matchX u) =
      infoGain gammaFun μ (matchXinv w) (matchX u) :=
  infoGain_recode μ ⟨_, gR_inj w⟩ (matchZ (Sum.inr w)) (matchX u)

theorem edgeMarg_eq (μ : PerfMatching E → ℝ) (e : Edge E) :
    edgeMarg μ e = law μ (fun σ : PerfMatching E => σ.1 e.1.1) e.1.2 := by
  unfold edgeMarg
  simp only [law_apply]
  refine sum_congr rfl (fun σ _ => ?_)
  simp [edgeInd]

theorem edgeMarg_eq' (μ : PerfMatching E → ℝ) (e : Edge E) :
    edgeMarg μ e = law μ (fun σ : PerfMatching E => σ.1.symm e.1.2) e.1.1 := by
  unfold edgeMarg
  simp only [law_apply]
  refine sum_congr rfl (fun σ _ => ?_)
  have : σ.1.symm e.1.2 = e.1.1 ↔ σ.1 e.1.1 = e.1.2 := by
    rw [Equiv.symm_apply_eq]; exact eq_comm
  simp [edgeInd, this]

theorem localVec_inl (μ : PerfMatching E → ℝ) (u : L) :
    localBethe (localVec (edgeMarg μ) (Sum.inl u)) = localBethe (law μ (matchX u)) := by
  have h : localVec (edgeMarg μ) (Sum.inl u) =
      law μ (matchX u) ∘ (⟨_, gL_inj u⟩ : IncEdge E (Sum.inl u) ↪ R) := by
    funext e
    have he : e.1.1.1 = u := e.2
    simp only [localVec, Function.comp_apply]
    rw [edgeMarg_eq, he]
    rfl
  rw [h]
  refine (localFun_embedding_invariant _ _ (fun x hx => ?_)).2.2.1
  simp only [law_apply]
  apply sum_eq_zero; intro σ _
  rw [if_neg]; intro h'
  apply hx
  refine ⟨⟨⟨(u, x), ?_⟩, rfl⟩, rfl⟩
  have := σ.2 u
  rw [show σ.1 u = x from h'] at this
  exact this

theorem localVec_inr (μ : PerfMatching E → ℝ) (w : R) :
    localBethe (localVec (edgeMarg μ) (Sum.inr w)) = localBethe (law μ (matchXinv w)) := by
  have h : localVec (edgeMarg μ) (Sum.inr w) =
      law μ (matchXinv w) ∘ (⟨_, gR_inj w⟩ : IncEdge E (Sum.inr w) ↪ L) := by
    funext e
    have he : e.1.1.2 = w := e.2
    simp only [localVec, Function.comp_apply]
    rw [edgeMarg_eq', he]
    rfl
  rw [h]
  refine (localFun_embedding_invariant _ _ (fun x hx => ?_)).2.2.1
  simp only [law_apply]
  apply sum_eq_zero; intro σ _
  rw [if_neg]; intro h'
  apply hx
  refine ⟨⟨⟨(x, w), ?_⟩, rfl⟩, rfl⟩
  have := σ.2 x
  have hx' : σ.1 x = w := by
    have h'' : σ.1.symm w = x := h'
    rw [← h'']; simp
  rw [hx'] at this
  exact this

theorem localBethe_eq_sum {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    localBethe q = ∑ i, (Real.negMulLog (q i) + (1 - q i) * Real.log (1 - q i)) := by
  unfold localBethe shannon compEntropy FuchsThesis.Types.entropy
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  ring

theorem sum_inl_regroup (F : Edge E → ℝ) :
    ∑ u : L, ∑ e : IncEdge E (Sum.inl u), F e.1 = ∑ e : Edge E, F e := by
  have : ∀ u, ∑ e : IncEdge E (Sum.inl u), F e.1 =
      ∑ e : Edge E, if e.1.1 = u then F e else 0 := by
    intro u
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun e => by simp [Inc]) F).symm
  simp only [this]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun e _ => ?_)
  simp

theorem sum_inr_regroup (F : Edge E → ℝ) :
    ∑ w : R, ∑ e : IncEdge E (Sum.inr w), F e.1 = ∑ e : Edge E, F e := by
  have : ∀ w, ∑ e : IncEdge E (Sum.inr w), F e.1 =
      ∑ e : Edge E, if e.1.2 = w then F e else 0 := by
    intro w
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun e => by simp [Inc]) F).symm
  simp only [this]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun e _ => ?_)
  simp

theorem sum_S_LR (p : Edge E → ℝ) :
    ∑ u : L, localBethe (localVec p (Sum.inl u)) = ∑ w : R, localBethe (localVec p (Sum.inr w)) := by
  simp only [localBethe_eq_sum, localVec]
  rw [sum_inl_regroup (fun e => Real.negMulLog (p e) + (1 - p e) * Real.log (1 - p e)),
    sum_inr_regroup (fun e => Real.negMulLog (p e) + (1 - p e) * Real.log (1 - p e))]

end matchsec
end GBx_PERM

open GBx_PERM GirthBethe.Sharp in
theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R))
    (μ : PerfMatching E → ℝ) (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) :
    2 * ∑ u : L, localBethe (localVec (edgeMarg μ) (Sum.inl u)) ≤
      ∑ u : L, ∑ v : L ⊕ R, infoGain gammaFun μ (matchZ v) (matchX u) := by
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, infoGain_Z_inl, infoGain_Z_inr]
  have hA : ∑ u : L, ∑ v : L, infoGain gammaFun μ (matchX v) (matchX u) =
      ∑ v : L, ∑ u : L, infoGain gammaFun μ (matchX v) (matchX u) := Finset.sum_comm
  have hB : ∑ u : L, ∑ w : R, infoGain gammaFun μ (matchXinv w) (matchX u) =
      ∑ w : R, ∑ y : R, infoGain gammaFun μ (matchXinv w) (matchXinv y) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun w _ => inverse_information_identity E μ hμ w)
  have h1 : ∀ v : L, localBethe (law μ (matchX v)) ≤
      ∑ u, infoGain gammaFun μ (matchX v) (matchX u) :=
    fun v => perm_ineq_gen μ hμ (fun σ => σ.1) v
  have h2 : ∀ w : R, localBethe (law μ (matchXinv w)) ≤
      ∑ y, infoGain gammaFun μ (matchXinv w) (matchXinv y) :=
    fun w => perm_ineq_gen μ hμ (fun σ => σ.1.symm) w
  have hS := sum_S_LR (edgeMarg μ)
  simp only [localVec_inl μ, localVec_inr μ] at hS ⊢
  have s1 := Finset.sum_le_sum (fun v (_ : v ∈ univ) => h1 v)
  have s2 := Finset.sum_le_sum (fun w (_ : w ∈ univ) => h2 w)
  linarith
