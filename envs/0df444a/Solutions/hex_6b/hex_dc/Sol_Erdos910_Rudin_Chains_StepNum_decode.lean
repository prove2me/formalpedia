-- Prove2me | solution 1 for Erdos910.Rudin.Chains.StepNum.decode
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:09.392286+00:00
-- url     : https://prove2.me/submissions/4ebada24-3320-4a2c-a7f5-3a9e3d9e712f

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

theorem Good.bounds {L m : ℕ} {x : ℝ} (hmL : m + 2 ≤ L) (h : Good L m x) :
    1 ≤ x ∧ x ≤ (L : ℝ) - 1 := by
  have : (m : ℝ) + 2 ≤ L := by exact_mod_cast hmL
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn
theorem solution {x y : ℝ} (hx : Good L m x) {p : ℝ × ℝ} (hp : p ∈ rect L')
    (hMp : stepMap N u k p = (x, y)) :
    ((m : ℝ) + 1 ≤ x ∧ p = (x * N - u, N * y - 1) ∧ y ≤ 2 / N) ∨
    (p = (u + 2 * k + 1 - x * N, 5 - N * y) ∧ 4 / N ≤ y) := by
  have hN0 := hn.N_pos
  have hNn : 0 < N := by have := hn.six_le; omega
  have hu := hn.hu
  have hk := hn.hk
  have hxL := (hx.bounds hn.hmL).2
  obtain ⟨p1, p2⟩ := p
  obtain ⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩⟩ := hp
  simp only at hp1 hp1' hp2 hp2'
  rcases le_or_gt p1 k with h | h
  · rw [stepMap_of_le h, Prod.mk.injEq] at hMp
    obtain ⟨h1, h2⟩ := hMp
    have e1 : x * N = u + p1 := by rw [← h1]; field_simp
    have e2 : y * N = 1 + p2 := by rw [← h2]; field_simp
    have hxm : (m : ℝ) + 1 ≤ x := by
      rcases hx with ⟨-, h⟩ | ⟨h, -⟩
      · have := mul_le_mul_of_nonneg_right h hN0.le
        exfalso; linarith
      · exact h
    left
    refine ⟨hxm, Prod.ext (by simp only; linarith) (by simp only; linarith), ?_⟩
    rw [le_div_iff₀ hN0]; linarith
  rcases le_or_gt ((k : ℝ) + 1) p1 with h' | h'
  · rw [stepMap_of_ge h', Prod.mk.injEq] at hMp
    obtain ⟨h1, h2⟩ := hMp
    have e1 : x * N = u + 2 * k + 1 - p1 := by rw [← h1]; field_simp
    have e2 : y * N = 5 - p2 := by rw [← h2]; field_simp
    right
    refine ⟨Prod.ext (by simp only; linarith) (by simp only; linarith), ?_⟩
    rw [div_le_iff₀ hN0]; linarith
  · exfalso
    have hmem : ((p1, p2) : ℝ × ℝ) ∈ slink k := ⟨⟨h.le, h'.le⟩, hp2, hp2'⟩
    have := image_fold (u₀ := u) hNn (mem_image_of_mem _ hmem)
    rw [hMp] at this
    obtain ⟨⟨hx', -⟩, -⟩ := this
    rw [div_le_iff₀ hN0] at hx'
    have := mul_le_mul_of_nonneg_right hxL hN0.le
    linarith
