-- Prove2me | solution 1 for Erdos910.Rudin.Chains.J_eq_of_inter
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:33:17.518668+00:00
-- url     : https://prove2.me/submissions/20ecda58-79e2-44a4-8e28-73ca35f8f769

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_06.hex_5c.Thm_Erdos910_Rudin_Chains_J_child_subset

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

end Nat

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

namespace Piece

end Piece

open Piece

variable {S₀}

namespace Piece

theorem hgt_lane1 (N u : ℕ) (pc : Piece) (y : ℝ) :
    (lane1 N u pc).hgt y = pc.hgt ((1 + y) / N) := by
  simp only [hgt, lane1]; ring

theorem hgt_lane2 (N u k : ℕ) (pc : Piece) (y : ℝ) :
    (lane2 N u k pc).hgt y = pc.hgt ((5 - y) / N) := by
  simp only [hgt, lane2]; ring

theorem hgt_injective {pc : Piece} (hσ : pc.σ ≠ 0) (hP : pc.P ≠ 0) : Function.Injective pc.hgt := by
  intro y y' h
  have : pc.σ * (y - y') / pc.P = 0 := by simp only [hgt] at h; linear_combination h
  rcases div_eq_zero_iff.1 this with h' | h'
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' hσ
    · linarith
  · exact absurd h' hP

theorem disjoint_J_lanes {N : ℕ} (hN : 1 ≤ N) (u k : ℕ) {pc : Piece} (hσ : pc.σ ≠ 0)
    (hP : pc.P ≠ 0) : Disjoint (lane1 N u pc).J (lane2 N u k pc).J := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  rw [hgt_lane1, hgt_lane2] at he
  have := hgt_injective hσ hP he
  rw [div_left_inj' hN'.ne'] at this
  linarith [hy.2, hy'.2]

end Piece

theorem IsPiece.sigma_ne {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) : pc.σ ≠ 0 := by
  rcases h.sign with h | h <;> rw [h] <;> norm_num

end Chains

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] {S₀ : Stage E}
theorem solution {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, ∀ pc' ∈ pieces S₀ s a b d,
      (pc.J ∩ pc'.J).Nonempty → pc = pc' := by
  intro d
  induction d with
  | zero =>
    intro pc hpc pc' hpc' _
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hpc hpc'
    rw [hpc, hpc']
  | succ d ih =>
    intro pc hpc pc' hpc' hne
    obtain ⟨p, hp, hch⟩ := List.mem_flatMap.1 hpc
    obtain ⟨p', hp', hch'⟩ := List.mem_flatMap.1 hpc'
    have hpp : p = p' := ih p hp p' hp' (hne.mono (inter_subset_inter
      (J_child_subset _ hch) (J_child_subset _ hch')))
    subst hpp
    have hpi := isPiece_of_mem hab d p hp
    have hN := (nums_spec S₀ (s + d)).1.six_le
    have hd := Piece.disjoint_J_lanes (N := numN S₀ (s + d)) (by omega) (numU S₀ (s + d))
      (numK S₀ (s + d)) hpi.sigma_ne hpi.P_pos.ne'
    unfold children at hch hch'
    split_ifs at hch hch'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch hch'
      rcases hch with rfl | rfl <;> rcases hch' with rfl | rfl
      · rfl
      · exact absurd hne (Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 hd))
      · rw [inter_comm] at hne
        exact absurd hne (Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 hd))
      · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch hch'
      rw [hch, hch']
