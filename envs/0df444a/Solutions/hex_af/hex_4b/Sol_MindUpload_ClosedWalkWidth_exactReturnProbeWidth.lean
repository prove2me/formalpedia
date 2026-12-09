-- Prove2me | solution 1 for MindUpload.ClosedWalkWidth.exactReturnProbeWidth
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T18:22:36.220416+00:00
-- url     : https://prove2.me/submissions/10895328-a2d5-4b23-9d2b-f2af62def772

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

def ProbeAuxMind9 (p q width : ℕ) (g : ℕ → ℕ) : Prop :=
  g (p+q) = g 0 ∧
  (∀ i, i ≤ p+q → g i ≤ width) ∧
  (∀ i, i < p+q → g (i+1) = g i + p ∨ g (i+1) + q = g i)

theorem solution (p q width : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hc : Nat.Coprime p q) :
    (∃ g : ℕ → ℕ, ProbeAuxMind9 p q width g) ↔ p+q-1 ≤ width := by
  constructor
  · -- Forward: the values g 0, ..., g (p+q-1) are pairwise distinct.
    rintro ⟨g, hg⟩
    have hg2 : g (p+q) = g 0 ∧
        (∀ i, i ≤ p+q → g i ≤ width) ∧
        (∀ i, i < p+q → g (i+1) = g i + p ∨ g (i+1) + q = g i) := hg
    obtain ⟨hret, hbound, hstep⟩ := hg2
    -- Each step is congruent to `+p` modulo `p+q`, since `-q ≡ p`.
    have hcong : ∀ i, i ≤ p+q → g i ≡ g 0 + i * p [MOD p+q] := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [zero_mul, add_zero]
        exact Nat.ModEq.refl _
      | succ i ih =>
        intro hi
        have ih' := ih (by omega)
        have heq2 : g 0 + (i+1) * p = (g 0 + i * p) + p := by ring
        rcases hstep i (by omega) with hup | hdown
        · rw [hup, heq2]
          exact Nat.ModEq.add_right p ih'
        · have key : g (i+1) ≡ g i + p [MOD p+q] := by
            have hN : g (i+1) + (p+q) ≡ g (i+1) [MOD p+q] := by
              show (g (i+1) + (p+q)) % (p+q) = g (i+1) % (p+q)
              exact Nat.add_mod_right _ _
            have heq : g i + p = g (i+1) + (p+q) := by omega
            rw [heq]
            exact hN.symm
          rw [heq2]
          exact key.trans (Nat.ModEq.add_right p ih')
    -- Coprimality of `p` with the modulus `p+q` gives distinctness.
    have hcopN : Nat.Coprime p (p+q) := Nat.coprime_self_add_right.mpr hc
    have hgcd : Nat.gcd (p+q) p = 1 := Nat.coprime_comm.mp hcopN
    have hdistinct : ∀ i j : ℕ, i < p+q → j < p+q → g i = g j → i = j := by
      intro i j hi hj hij
      have h1 : g 0 + i * p ≡ g 0 + j * p [MOD p+q] :=
        (hcong i hi.le).symm.trans (by rw [hij]; exact hcong j hj.le)
      have h2 : i * p ≡ j * p [MOD p+q] := Nat.ModEq.add_left_cancel' _ h1
      have h3 : p * i ≡ p * j [MOD p+q] := by
        rwa [Nat.mul_comm i p, Nat.mul_comm j p] at h2
      have h4 : i ≡ j [MOD p+q] := Nat.ModEq.cancel_left_of_coprime hgcd h3
      have h5 : i % (p+q) = j % (p+q) := h4
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h5
    -- Count the distinct values: `p+q` naturals bounded by `width`.
    have hinj : Function.Injective (fun i : Fin (p+q) => g i.val) := by
      intro a b hab
      apply Fin.ext
      exact hdistinct a.val b.val a.isLt b.isLt hab
    have hcard : (Finset.univ.image (fun i : Fin (p+q) => g i.val)).card = p+q := by
      rw [Finset.card_image_of_injective _ hinj]
      simp
    have hsub : Finset.univ.image (fun i : Fin (p+q) => g i.val)
        ⊆ Finset.range (width+1) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [Finset.mem_range]
      have hle := hbound i.val i.isLt.le
      omega
    have hle2 : p+q ≤ width+1 := by
      have h := Finset.card_le_card hsub
      rw [hcard, Finset.card_range] at h
      exact h
    omega
  · -- Backward: take `g i = (i * p) % (p+q)`.
    intro hwidth
    refine ⟨fun i => (i * p) % (p+q), ?_, ?_, ?_⟩
    · show ((p+q) * p) % (p+q) = (0 * p) % (p+q)
      have h0 : ((p+q) * p) % (p+q) = 0 := Nat.mul_mod_right _ _
      rw [h0]
      simp
    · intro i _
      show (i * p) % (p+q) ≤ width
      have hlt : (i * p) % (p+q) < p+q := Nat.mod_lt _ (by omega)
      omega
    · intro i _
      show ((i+1) * p) % (p+q) = (i * p) % (p+q) + p
        ∨ ((i+1) * p) % (p+q) + q = (i * p) % (p+q)
      have hpN : p % (p+q) = p := Nat.mod_eq_of_lt (by omega)
      have hstepmod : ((i+1) * p) % (p+q) = ((i * p) % (p+q) + p) % (p+q) := by
        have e1 : (i+1) * p = i * p + p := by ring
        rw [e1, Nat.add_mod, hpN]
      by_cases hcase : (i * p) % (p+q) + p < p+q
      · left
        rw [hstepmod, Nat.mod_eq_of_lt hcase]
      · right
        have hlt : (i * p) % (p+q) < p+q := Nat.mod_lt _ (by omega)
        have hge : p+q ≤ (i * p) % (p+q) + p := by omega
        have hmod : ((i * p) % (p+q) + p) % (p+q)
            = (i * p) % (p+q) + p - (p+q) := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hstepmod, hmod]
        omega
