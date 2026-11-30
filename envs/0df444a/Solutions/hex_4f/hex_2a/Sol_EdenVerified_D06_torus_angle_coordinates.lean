-- Prove2me | solution 1 for EdenVerified.D06_torus_angle_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:03:03.549212+00:00
-- url     : https://prove2.me/submissions/9fa90f54-8050-4139-8392-c06f6ee4d037

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
import Theorems.hex_77.hex_ed.Thm_Eden_exists_torusPoint_of_mem
import Theorems.hex_fd.hex_ff.Thm_Eden_torusPoint_add_two_pi_first
import Theorems.hex_86.hex_34.Thm_Eden_torusPoint_add_two_pi_second
import Theorems.hex_37.hex_60.Thm_Eden_torusPoint_mem


set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified
namespace EdenVerified
theorem _root_.solution :
    (∀ θ₁ θ₂ : ℝ, torusPoint θ₁ θ₂ ∈ torus) ∧
    (∀ p ∈ torus, ∃ θ₁ θ₂ : ℝ, torusPoint θ₁ θ₂ = p) ∧
    (∀ θ₁ θ₂ : ℝ, torusPoint (θ₁ + 2 * Real.pi) θ₂ = torusPoint θ₁ θ₂) ∧
    (∀ θ₁ θ₂ : ℝ, torusPoint θ₁ (θ₂ + 2 * Real.pi) = torusPoint θ₁ θ₂) :=
  ⟨torusPoint_mem, fun _ hp => exists_torusPoint_of_mem hp,
    torusPoint_add_two_pi_first, torusPoint_add_two_pi_second⟩
end EdenVerified
