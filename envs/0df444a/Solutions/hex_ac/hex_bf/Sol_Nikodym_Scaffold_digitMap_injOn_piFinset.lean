-- Prove2me | solution 1 for Nikodym.Scaffold.digitMap_injOn_piFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:20:01.770017+00:00
-- url     : https://prove2.me/submissions/1121b9f4-eb79-4a74-b1e7-f72ddb2761e8

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_f4.hex_2d.Thm_Nikodym_Scaffold_digitMap_injOn
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
attribute [local simp] Nikodym.Scaffold.mem_boxFinset



set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) :
    Set.InjOn (fun w : Fin k → R ↦ ∑ i, (D Q i : R) * w i)
      ↑(Fintype.piFinset fun i ↦ h.boxFinset (ρ * Q i)) := by
  refine (h.digitMap_injOn hρ Q hQ).mono fun w hw ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset] at hw
  intro i
  exact (h.mem_boxFinset).mp (hw i)
end Nikodym.Scaffold
