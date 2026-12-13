-- Prove2me | solution 1 for Erdos910.Rudin.Chains.StepNum.run2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:55.212732+00:00
-- url     : https://prove2.me/submissions/af8c9a4d-9b91-4f77-8385-e3344c70be5b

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
theorem solution {x : ℝ} (hx : Good L m x) :
    u + 2 * k + 1 - x * N ∈ Icc ((m' : ℝ) + 1) ((L' : ℝ) - 1) := by
  have hN0 := hn.N_pos
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
  have hu := hn.hu
  have hk := hn.hk
  obtain ⟨h1, h2⟩ := hx.bounds hn.hmL
  rw [hn.hm', hn.hL']
  push_cast
  have a := mul_le_mul_of_nonneg_right h1 hN0.le
  have b := mul_le_mul_of_nonneg_right h2 hN0.le
  constructor <;> linarith
