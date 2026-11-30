-- Prove2me | solution 1 for DetStreamClique.MaxClique.Counting.core_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:19:55.429139+00:00
-- url     : https://prove2.me/submissions/b6c191cb-d77d-4d0c-a9f2-5d5e5e4317bb

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DetStreamClique_MaxClique_HardInstance

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Aux_F4

lemma choose_step (N j : ℕ) (h : 2 * (j + 1) ≤ N + 1) :
    N.choose j * 2 ≤ (N + 1).choose (j + 1) := by
  have h1 : (N + 1) * N.choose j = (N + 1).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq N j
  have h2 : N.choose j * 2 * (j + 1) ≤ (N + 1).choose (j + 1) * (j + 1) := by
    rw [← h1]
    calc N.choose j * 2 * (j + 1) = N.choose j * (2 * (j + 1)) := by ring
      _ ≤ N.choose j * (N + 1) := Nat.mul_le_mul_left _ h
      _ = (N + 1) * N.choose j := by ring
  exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)

lemma choose_pow (k : ℕ) : ∀ c, c ≤ k → (2 * k - c).choose (k - c) * 2 ^ c ≤ (2 * k).choose k := by
  intro c
  induction c with
  | zero => intro _; simp
  | succ c ih =>
    intro hc
    have h0 := ih (by omega)
    have hs := choose_step (2 * k - (c + 1)) (k - (c + 1)) (by omega)
    have e1 : 2 * k - (c + 1) + 1 = 2 * k - c := by omega
    have e2 : k - (c + 1) + 1 = k - c := by omega
    rw [e1, e2] at hs
    calc (2 * k - (c + 1)).choose (k - (c + 1)) * 2 ^ (c + 1)
        = ((2 * k - (c + 1)).choose (k - (c + 1)) * 2) * 2 ^ c := by ring
      _ ≤ (2 * k - c).choose (k - c) * 2 ^ c := Nat.mul_le_mul_right _ hs
      _ ≤ _ := h0

lemma card_mul_pow_le {n k : ℕ} (Bl : Finset (Fin n)) (hB : Bl.card = 2 * k)
    (P : Finset (Finset (Fin n))) (core : Finset (Fin n))
    (hP : ∀ a ∈ P, a ⊆ Bl ∧ a.card = k) (hcore : ∀ a ∈ P, core ⊆ a) (hne : P.Nonempty) :
    P.card * 2 ^ core.card ≤ (2 * k).choose k := by
  obtain ⟨a0, ha0⟩ := hne
  have hcB : core ⊆ Bl := (hcore a0 ha0).trans (hP a0 ha0).1
  have hck : core.card ≤ k := by
    have := Finset.card_le_card (hcore a0 ha0); rw [(hP a0 ha0).2] at this; exact this
  have hPc : P.card ≤ (Finset.powersetCard (k - core.card) (Bl \ core)).card := by
    apply Finset.card_le_card_of_injOn (fun a => a \ core)
    · intro a ha
      simp only [Finset.mem_coe] at ha ⊢
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (hP a ha).1 le_rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset (hcore a ha), (hP a ha).2]
    · intro a ha b hb hab
      simp only at hab
      have ea := Finset.sdiff_union_of_subset (hcore a ha)
      have eb := Finset.sdiff_union_of_subset (hcore b hb)
      rw [← ea, ← eb, hab]
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hcB, hB] at hPc
  calc P.card * 2 ^ core.card ≤ (2 * k - core.card).choose (k - core.card) * 2 ^ core.card :=
        Nat.mul_le_mul_right _ hPc
    _ ≤ _ := choose_pow k _ hck

lemma card_choice {n : ℕ} (Bl : Finset (Fin n)) (k : ℕ) (hB : Bl.card = 2 * k) :
    Fintype.card (Choice Bl k) = (2 * k).choose k := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun s : Finset (Fin n) => s ⊆ Bl ∧ s.card = k)) =
      Finset.powersetCard k Bl := by
    ext s; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, hB]

lemma card_tuple {n ℓ k : ℕ} (B : BlockSystem n ℓ k) :
    Fintype.card (Tuple B) = ∏ _i : Fin ℓ, (2 * k).choose k := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl (fun i _ => card_choice _ k (B.card_block i))

lemma fiber_bound {n ℓ k : ℕ} (B : BlockSystem n ℓ k) {M : Type} [Fintype M]
    (π : OneWayProtocol (Graph n) (Graph n) M (Finset (Fin n))) (G : Graph n) (m : M)
    (hne : (fiber B π G m).Nonempty) :
    (fiber B π G m).card * 2 ^ (∑ i, (commonCore B π G m i).card) ≤ Fintype.card (Tuple B) := by
  have h1 : (fiber B π G m).card ≤
      (Fintype.piFinset (fun i => projectedFiber B π G m i)).card := by
    apply Finset.card_le_card_of_injOn (fun A => fun i => (A i).val)
    · intro A hA
      simp only [Finset.mem_coe, Fintype.mem_piFinset] at hA ⊢
      intro i
      exact Finset.mem_image_of_mem _ hA
    · intro A _ A' _ h
      funext i
      exact Subtype.ext (congrFun h i)
  rw [Fintype.card_piFinset] at h1
  rw [card_tuple, ← Finset.prod_pow_eq_pow_sum]
  calc (fiber B π G m).card * ∏ i, 2 ^ (commonCore B π G m i).card
      ≤ (∏ i, (projectedFiber B π G m i).card) * ∏ i, 2 ^ (commonCore B π G m i).card :=
        Nat.mul_le_mul_right _ h1
    _ = ∏ i, ((projectedFiber B π G m i).card * 2 ^ (commonCore B π G m i).card) :=
        (Finset.prod_mul_distrib).symm
    _ ≤ ∏ _i : Fin ℓ, (2 * k).choose k := by
        apply Finset.prod_le_prod'
        intro i _
        apply card_mul_pow_le (B.block i) (B.card_block i)
        · intro a ha
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (A i).property
        · intro a ha v hv
          exact (Finset.mem_filter.mp hv).2 a ha
        · exact hne.image _

end DetStreamClique.MaxClique.Aux_F4

open DetStreamClique.MaxClique DetStreamClique.MaxClique.Aux_F4 in
theorem solution {n ℓ k : ℕ} (B : BlockSystem n ℓ k) {M : Type} [Fintype M]
    (π : OneWayProtocol (Graph n) (Graph n) M (Finset (Fin n))) (G : Graph n) (s : ℕ)
    (hM : Fintype.card M ≤ 2 ^ s) :
    ∃ A : Tuple B, ∑ i, (commonCore B π G (π.send (aliceGraph G A)) i).card ≤ s := by
  by_contra h
  push Not at h
  set T := Fintype.card (Tuple B) with hT
  have hTpos : 0 < T := Fintype.card_pos
  have hsum : T = ∑ m : M, (fiber B π G m).card := by
    rw [hT, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := fun A => π.send (aliceGraph G A))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have hm : ∀ m : M, (fiber B π G m).card * 2 ^ (s + 1) ≤ T := by
    intro m
    rcases (fiber B π G m).eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · obtain ⟨A, hA⟩ := hne
      have hAm : π.send (aliceGraph G A) = m := (Finset.mem_filter.mp hA).2
      have hlt := h A
      rw [hAm] at hlt
      calc (fiber B π G m).card * 2 ^ (s + 1)
          ≤ (fiber B π G m).card * 2 ^ (∑ i, (commonCore B π G m i).card) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hlt)
        _ ≤ T := fiber_bound B π G m ⟨A, hA⟩
  have key : T * 2 ^ (s + 1) ≤ Fintype.card M * T := by
    calc T * 2 ^ (s + 1) = ∑ m : M, (fiber B π G m).card * 2 ^ (s + 1) := by
          rw [hsum, Finset.sum_mul]
      _ ≤ ∑ _m : M, T := Finset.sum_le_sum (fun m _ => hm m)
      _ = Fintype.card M * T := by simp
  have k2 : Fintype.card M * T ≤ 2 ^ s * T := Nat.mul_le_mul_right _ hM
  have hp : 0 < 2 ^ s * T := Nat.mul_pos ((Nat.two_pow_pos s)) hTpos
  rw [pow_succ] at key
  nlinarith
