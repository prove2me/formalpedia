-- Prove2me | solution 1 for IdentifyControl.VCG.vc_pigeonhole
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:26:33.556388+00:00
-- url     : https://prove2.me/submissions/c492c1a0-753d-4e65-a8db-356203d11c02

import Mathlib
import Definitions.hex_63.hex_15.Def_IdentifyControl_VCGadget

set_option autoImplicit false
set_option synthInstance.maxSize 1024

/-! # The pigeonhole step of the proof of Theorem 4.4 -/

namespace IdentifyControl.VCG

open Finset

/-- The pigeonhole step of the proof of Theorem 4.4 (arXiv:2602.16311v1, p. 11): if `S'` has at most
`(2 − ε)(|Ē| + ℓ k)` arcs, `ℓ ≥ 4|Ē|/ε` and every `U_i` is a vertex cover, then some `U_i` is a
vertex cover with `|U_i| < (2 − ε/2) k`. -/
theorem vc_pigeonhole {p q l : ℕ} (ends : Fin q → Fin p × Fin p) (ε : ℝ) (hε : 0 < ε)
    (hε2 : ε < 2) (k : ℕ) (hk : 1 ≤ k) (hl0 : 1 ≤ l) (hl : 4 * (q : ℝ) / ε ≤ l)
    (S' : Finset (Arc p q l)) (hcard : (S'.card : ℝ) ≤ (2 - ε) * (q + l * k))
    (hvc : ∀ i : Fin l, ∀ e : Fin q, aC (ends e).1 i ∈ S' ∨ aC (ends e).2 i ∈ S') :
    ∃ i : Fin l, (∀ e : Fin q, (ends e).1 ∈ univ.filter (fun v => (aC v i : Arc p q l) ∈ S') ∨
        (ends e).2 ∈ univ.filter (fun v => (aC v i : Arc p q l) ∈ S')) ∧
      (((univ.filter (fun v => (aC v i : Arc p q l) ∈ S')).card : ℕ) : ℝ) < (2 - ε / 2) * k := by
  set U : Fin l → Finset (Fin p) := fun i => univ.filter (fun v => (aC v i : Arc p q l) ∈ S')
  -- `∑ |U_i| ≤ |S'|`
  have hsum : ∑ i, (U i).card ≤ S'.card := by
    have h1 : ∑ i, (U i).card = (univ.filter (fun vi : Fin p × Fin l =>
        (aC vi.1 vi.2 : Arc p q l) ∈ S')).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ)
        (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.card_bij (fun v _ => (v, i)) ?_ ?_ ?_
      · intro v hv
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [hv]
      · intro a _ b _ h; simpa using h
      · intro vi hvi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi
        refine ⟨vi.1, ?_, ?_⟩
        · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hvi.2]; exact hvi.1
        · exact Prod.ext rfl hvi.2.symm
    rw [h1]
    apply Finset.card_le_card_of_injOn (fun vi => (aC vi.1 vi.2 : Arc p q l))
    · intro vi hvi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hvi
      exact hvi
    · intro a _ b _ h
      simp only [aC, Sum.inr.injEq] at h
      exact h
  -- a smallest `U_i`
  have hne : (univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl0⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image univ (fun i => (U i).card) hne
  refine ⟨i0, fun e => ?_, ?_⟩
  · rcases hvc i0 e with h | h
    · left; simp [h]
    · right; simp [h]
  have hpig : l * (U i0).card ≤ S'.card := by
    have := Finset.card_nsmul_le_sum univ (fun i => (U i).card) (U i0).card
      (fun i _ => hmin i (Finset.mem_univ _))
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hpig' : (l : ℝ) * (U i0).card ≤ (2 - ε) * (q + l * k) := by
    have : ((l * (U i0).card : ℕ) : ℝ) ≤ S'.card := by exact_mod_cast hpig
    push_cast at this
    linarith
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl0
  have hq : (q : ℝ) ≤ l * ε / 4 := by
    rw [div_le_iff₀ hε] at hl
    linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- `l |U_i0| ≤ (2 - ε) l (ε/4 + k)`
  have h2 : (l : ℝ) * (U i0).card ≤ l * ((2 - ε) * (ε / 4 + k)) := by
    have : (2 - ε) * (q + l * k) ≤ (2 - ε) * (l * ε / 4 + l * k) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    nlinarith
  have h3 : ((U i0).card : ℝ) ≤ (2 - ε) * (ε / 4 + k) := le_of_mul_le_mul_left h2 hlpos
  show ((U i0).card : ℝ) < (2 - ε / 2) * k
  nlinarith

end IdentifyControl.VCG

open IdentifyControl.VCG Finset

theorem solution {p q l : ℕ} (ends : Fin q → Fin p × Fin p) (ε : ℝ) (hε : 0 < ε)
    (hε2 : ε < 2) (k : ℕ) (hk : 1 ≤ k) (hl0 : 1 ≤ l) (hl : 4 * (q : ℝ) / ε ≤ l)
    (S' : Finset (Arc p q l)) (hcard : (S'.card : ℝ) ≤ (2 - ε) * (q + l * k))
    (hvc : ∀ i : Fin l, ∀ e : Fin q, aC (ends e).1 i ∈ S' ∨ aC (ends e).2 i ∈ S') :
    ∃ i : Fin l, (∀ e : Fin q, (ends e).1 ∈ univ.filter (fun v => (aC v i : Arc p q l) ∈ S') ∨
        (ends e).2 ∈ univ.filter (fun v => (aC v i : Arc p q l) ∈ S')) ∧
      (((univ.filter (fun v => (aC v i : Arc p q l) ∈ S')).card : ℕ) : ℝ) < (2 - ε / 2) * k :=
  IdentifyControl.VCG.vc_pigeonhole ends ε hε hε2 k hk hl0 hl S' hcard hvc
