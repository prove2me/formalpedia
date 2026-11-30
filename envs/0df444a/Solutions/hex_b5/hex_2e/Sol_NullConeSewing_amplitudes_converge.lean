-- Prove2me | solution 1 for NullConeSewing.amplitudes_converge
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:24:32.432057+00:00
-- url     : https://prove2.me/submissions/fc7fd46a-f730-4e69-8db5-95adb60888a9

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Group.Continuity
open Filter
open scoped Topology



namespace NullConeSewing
open Filter
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def full (U : ℕ → E ≃ₗᵢ[ℂ] E) (x : E) : ℕ → E
  | 0 => x
  | n + 1 => U n (full U x n)

def cut (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →L[ℂ] E) (x : E) : ℕ → E
  | 0 => x
  | n + 1 => P n (U n (cut U P x n))

theorem state_error (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →L[ℂ] E)
    (hP : ∀ j z, ‖P j z‖ ≤ ‖z‖) (x : E) (n : ℕ) :
    ‖full U x n - cut U P x n‖ ≤
      ∑ j ∈ Finset.range n, ‖full U x (j+1) - P j (full U x (j+1))‖ := by
  induction n with
  | zero => simp [full, cut]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    let a := full U x (n+1)
    let b := U n (cut U P x n)
    have tri : ‖a - P n b‖ ≤ ‖a - P n a‖ + ‖P n a - P n b‖ := by
      simpa only [dist_eq_norm] using dist_triangle a (P n a) (P n b)
    have small : ‖P n a - P n b‖ ≤ ‖full U x n - cut U P x n‖ := by
      rw [← (P n).map_sub]
      apply (hP n _).trans
      change ‖U n (full U x n) - U n (cut U P x n)‖ ≤ _
      rw [← (U n).map_sub, (U n).norm_map]
    calc
      _ ≤ ‖a - P n a‖ + ‖P n a - P n b‖ := tri
      _ ≤ ‖a - P n a‖ + ∑ j ∈ Finset.range n, ‖full U x (j+1) - P j (full U x (j+1))‖ :=
        add_le_add le_rfl (small.trans ih)
      _ = _ := add_comm _ _

theorem cut_states_converge {α : Type*} {F : Filter α}
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : α → ℕ → E →L[ℂ] E)
    (hP : ∀ a j z, ‖P a j z‖ ≤ ‖z‖) (x : E) (n : ℕ)
    (restore : ∀ j < n, Tendsto (fun a => P a j (full U x (j+1))) F (𝓝 (full U x (j+1)))) :
    Tendsto (fun a => cut U (P a) x n) F (𝓝 (full U x n)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have bound a : ‖cut U (P a) x n - full U x n‖ ≤
      ∑ j ∈ Finset.range n, ‖full U x (j+1) - P a j (full U x (j+1))‖ := by
    rw [norm_sub_rev]
    exact state_error U (P a) (hP a) x n
  have per j (hj : j ∈ Finset.range n) :
      Tendsto (fun a => ‖full U x (j+1) - P a j (full U x (j+1))‖) F (𝓝 0) := by
    have hc : Tendsto (fun _ : α => full U x (j+1)) F (𝓝 (full U x (j+1))) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hc.sub (restore j (Finset.mem_range.mp hj))).norm
  have hs : Tendsto (fun a => ∑ j ∈ Finset.range n, ‖full U x (j+1) -
      P a j (full U x (j+1))‖) F (𝓝 0) := by simpa using tendsto_finsetSum (Finset.range n) per
  exact squeeze_zero (fun _ => norm_nonneg _) bound hs

theorem checked_amplitudes_converge {α : Type*} {F : Filter α} (U : ℕ → E ≃ₗᵢ[ℂ] E)
    (P : α → ℕ → E →L[ℂ] E) (hP : ∀ a j z, ‖P a j z‖ ≤ ‖z‖)
    (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ)
    (restore : ∀ j < n, Tendsto (fun a => P a j (full U ψ (j+1))) F (𝓝 (full U ψ (j+1)))) :
    Tendsto (fun a => inner ℂ φ (last (cut U (P a) ψ n))) F (𝓝 (inner ℂ φ (last (full U ψ n)))) :=
  tendsto_const_nhds.inner ((last.continuous.tendsto _).comp (cut_states_converge U P hP ψ n restore))

end
end NullConeSewing


theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]  {α : Type*} {F : Filter α} (U : ℕ → E ≃ₗᵢ[ℂ] E)
    (P : α → ℕ → E →L[ℂ] E) (hP : ∀ a j z, ‖P a j z‖ ≤ ‖z‖)
    (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ)
    (restore :
      let u : ℕ → E := Nat.rec ψ (fun j v => U j v)
       ∀ j < n, Tendsto (fun a => P a j (u (j+1))) F (𝓝 (u (j+1)))) :
    let u : E := Nat.rec ψ (fun j v => U j v) n
    let c : α → E := fun a => Nat.rec ψ (fun j v => P a j (U j v)) n
    Tendsto (fun a => inner ℂ φ (last (c a))) F (𝓝 (inner ℂ φ (last u))) := by
  have hfull (k : ℕ) :
      NullConeSewing.full U ψ k = Nat.rec ψ (fun j v => U j v) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [NullConeSewing.full]
      change U k (NullConeSewing.full U ψ k) = U k (Nat.rec ψ (fun j v => U j v) k)
      rw [ih]
  have hcut (a : α) (k : ℕ) :
      NullConeSewing.cut U (P a) ψ k = Nat.rec ψ (fun j v => P a j (U j v)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [NullConeSewing.cut]
      change P a k (U k (NullConeSewing.cut U (P a) ψ k)) =
        P a k (U k (Nat.rec ψ (fun j v => P a j (U j v)) k))
      rw [ih]
  have hrestore j (hj : j < n) :
      Tendsto (fun a => P a j (NullConeSewing.full U ψ (j + 1))) F
        (𝓝 (NullConeSewing.full U ψ (j + 1))) := by
    simpa only [hfull] using restore j hj
  simpa only [hfull, hcut] using
    (NullConeSewing.checked_amplitudes_converge U P hP last φ ψ n hrestore)
