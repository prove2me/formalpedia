-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.backward_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:46:21.107386+00:00
-- url     : https://prove2.me/submissions/b01b9ff7-ce55-4add-a747-9c5875a53440

import Mathlib
import Definitions.hex_4a.hex_bf.Def_OnlineCarpoolingLei_Oblivious_Model
import Definitions.hex_53.hex_50.Def_OnlineCarpoolingLei_Oblivious_Threshold
open OnlineCarpoolingLei.Oblivious
namespace A4Aux
theorem Athr_succ (D k : ℕ) : Athr D (k + 1) = Athr D k + D - 30 * k := by
  unfold Athr; push_cast; ring
theorem core {n : ℕ} (D : ℕ) (d0 d1 : Fin n → ℤ) (a b : Fin n) (hab : a ≠ b)
    (hd : ∀ i, d1 i = d0 i + (if i = a then 1 else 0) - (if i = b then 1 else 0))
    (hgap : d1 a - d1 b ≤ 29) (S : Finset (Fin n)) (hcross : Xor (a ∈ S) (b ∈ S)) :
    ∃ S' ∈ ({S, S ∪ {a, b}, S \ {a, b}} : Finset (Finset (Fin n))),
      setSum d1 S - Athr D S.card + 1 ≤ setSum d0 S' - Athr D S'.card := by
  have hsum : ∀ T : Finset (Fin n), setSum d1 T =
      setSum d0 T + (if a ∈ T then 1 else 0) - (if b ∈ T then 1 else 0) := by
    intro T
    unfold setSum
    rw [Finset.sum_congr rfl (fun i _ => hd i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
  rcases hcross with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · 
    have hplus : S ∪ {a, b} = insert b S := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inr h
        · exact Or.inr (h ▸ ha)
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
    have hminus : S \ {a, b} = S.erase a := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (Or.inl h), h1⟩
      · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩
        rintro (h | h)
        · exact h1 h
        · exact hb (h ▸ h2)
    have hcardP : (insert b S).card = S.card + 1 := Finset.card_insert_of_notMem hb
    have hcardM : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
    have hP : setSum d0 (insert b S) = setSum d0 S + d0 b := by
      unfold setSum; rw [Finset.sum_insert hb, add_comm]
    have hM : setSum d0 (S.erase a) + d0 a = setSum d0 S := by
      unfold setSum; exact Finset.sum_erase_add _ _ ha
    have h1S := hsum S
    simp only [ha, hb, if_true, if_false] at h1S
    have hda := hd a
    have hdb := hd b
    simp only [if_true, hab, hab.symm, if_false] at hda hdb
    have hAP := Athr_succ D S.card
    have hAM := Athr_succ D (S.erase a).card
    rw [hcardM] at hAM
    by_cases hc : 1 ≤ d1 b - D + 30 * (S.card : ℤ)
    · refine ⟨S ∪ {a, b}, by simp, ?_⟩
      rw [hplus, hcardP, hP, hAP]
      linarith
    · refine ⟨S \ {a, b}, by simp, ?_⟩
      rw [hminus]
      have hk : ((S.erase a).card : ℤ) + 1 = S.card := by exact_mod_cast hcardM
      have : setSum d0 (S.erase a) = setSum d0 S - d0 a := by linarith
      rw [this]
      nlinarith
  · 
    refine ⟨S, by simp, ?_⟩
    have h1S := hsum S
    simp only [ha, hb, if_true, if_false] at h1S
    linarith
end A4Aux
theorem solution {n : ℕ} (E : ℕ → Edge n) (T D : ℕ) (hD : 300 ≤ D) (ε : ℕ → ℤ)
    (hε : IsSignSeq ε) (hgap : GapAtMost E ε T 29) (t : ℕ) (ht : 1 ≤ t) (htT : t ≤ T)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hcross : (E (t - 1)).Crosses S) :
    ∃ S' ∈ ({S, splus (E (t - 1)) S, sminus (E (t - 1)) S} : Finset (Finset (Fin n))),
      slack D (traj E ε) t S + 1 ≤ slack D (traj E ε) (t - 1) S' ∧
        (0 ≤ slack D (traj E ε) t S → S'.Nonempty) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcross ⊢
  set e := E s with he
  have hs : s < T := by omega
  have hg := hgap s hs
  have hfirst : ∃ S' ∈ ({S, splus e S, sminus e S} : Finset (Finset (Fin n))),
      slack D (traj E ε) (s + 1) S + 1 ≤ slack D (traj E ε) s S' := by
    unfold slack splus sminus
    rcases hε s with h1 | h1
    · have hd : ∀ i, traj E ε (s + 1) i =
          traj E ε s i + (if i = e.u then 1 else 0) - (if i = e.v then 1 else 0) := by
        intro i; simp only [traj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, one_mul,
          Edge.vecZ, ← he]; ring
      have hg' : traj E ε (s + 1) e.u - traj E ε (s + 1) e.v ≤ 29 := by
        simpa [receiver, sender, h1, ← he] using hg
      exact A4Aux.core D _ _ e.u e.v e.ne hd hg' S hcross
    · have hd : ∀ i, traj E ε (s + 1) i =
          traj E ε s i + (if i = e.v then 1 else 0) - (if i = e.u then 1 else 0) := by
        intro i; simp only [traj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1,
          Edge.vecZ, ← he]; ring
      have hg' : traj E ε (s + 1) e.v - traj E ε (s + 1) e.u ≤ 29 := by
        simpa [receiver, sender, h1, ← he] using hg
      have hcross' : Xor (e.v ∈ S) (e.u ∈ S) := by
        unfold Edge.Crosses at hcross; unfold Xor at hcross ⊢; tauto
      obtain ⟨S', hS', hle⟩ := A4Aux.core D _ _ e.v e.u e.ne.symm hd hg' S hcross'
      refine ⟨S', ?_, hle⟩
      rw [Finset.pair_comm e.v e.u] at hS'
      exact hS'
  obtain ⟨S', hS', hle⟩ := hfirst
  refine ⟨S', hS', hle, fun h0 => ?_⟩
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have : slack D (traj E ε) s ∅ = 0 := by simp [slack, setSum, Athr]
  linarith
