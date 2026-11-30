-- Prove2me | solution 1 for CombOpt.ChvatalRank.closure_eq_derived_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:01:01.976703+00:00
-- url     : https://prove2.me/submissions/82f3fbec-ec17-49eb-836a-63f6a95718f7

import Mathlib
import Definitions.hex_97.hex_3c.Def_RobustToDynamics_polyhedron
import Definitions.hex_92.hex_ad.Def_CombOpt_ChvatalRank_chvatalClosure
import Definitions.hex_26.hex_25.Def_CombOpt_ChvatalRank_IsDerivedCut
import Theorems.hex_45.hex_4f.Thm_LinearOptimization_farkas_inequality_form

open Matrix

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    CombOpt.ChvatalRank.chvatalClosure (RobustToDynamics.polyhedron A b) =
      {x | x ∈ RobustToDynamics.polyhedron A b ∧
        ∀ (y : Fin m → ℝ) (c : Fin n → ℝ) (t : ℝ),
          CombOpt.ChvatalRank.IsDerivedCut (fun i => A i) b y c t → c ⬝ᵥ x ≤ t} := by
  have key : ∀ (y : Fin m → ℝ) (z : Fin n → ℝ),
      (∑ i, y i • A i) ⬝ᵥ z = y ⬝ᵥ (A *ᵥ z) := by
    intro y z
    simp only [dotProduct, mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ext x
  constructor
  · rintro ⟨hx, hcuts⟩
    refine ⟨hx, fun y c t ⟨hy, hc, hci, ht⟩ => hcuts c t ⟨hci, ∑ i, y i * b i, fun z hz => ?_, ht⟩⟩
    have hz' : A *ᵥ z ≤ b := hz
    rw [hc, key]
    show ∑ i, y i * (A *ᵥ z) i ≤ ∑ i, y i * b i
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz' i) (hy i)
  · rintro ⟨hx, hder⟩
    refine ⟨hx, fun c t ⟨hci, d, hd, ht⟩ => ?_⟩
    have hfeas : ∃ z : Fin n → ℝ, A.mulVec z ≤ b := ⟨x, hx⟩
    obtain ⟨p, hp, hpc, hpb⟩ :=
      (LinearOptimization.farkas_inequality_form A b c d hfeas).mp (fun z hz => hd z hz)
    have hc : c = ∑ i, p i • A i := by
      rw [← hpc]
      funext j
      simp [mulVec, dotProduct, Finset.sum_apply, transpose_apply, mul_comm]
    have h1 := hder p c (⌊∑ i, p i * b i⌋ : ℤ) ⟨fun i => hp i, hc, hci, rfl⟩
    rw [ht]
    refine h1.trans ?_
    have : ∑ i, p i * b i ≤ d := hpb
    exact_mod_cast Int.floor_mono this
