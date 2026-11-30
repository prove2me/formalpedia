-- Prove2me | solution 1 for GlobalTheory.VacuumLine.span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:45:08.973918+00:00
-- url     : https://prove2.me/submissions/bdf4b8f3-a75b-4e98-8112-2d0b70b3c719

import Mathlib
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableExpMulOfAnnihilatedStatement
import Definitions.hex_61.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatBilinForm
import Definitions.hex_c1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.VacuumLine
namespace GlobalTheory.VacuumLine
theorem _root_.solution {U : Type} [AddCommGroup U] [Module ℝ U]
    {V : Type} [AddCommGroup V] (p : V →+ U) (hsp : Submodule.span ℝ (Set.range p) = ⊤)
    (L : AddSubgroup V) (hN : ∀ x : V, ∃ N : ℕ, 0 < N ∧ N • x ∈ L) :
    Submodule.span ℝ (p '' (L : Set V)) = ⊤ := by
  rw [eq_top_iff, ← hsp, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨N, hN0, hx⟩ := hN x
  have h0 : (N : ℝ) ≠ 0 := by positivity
  have : p x = (N : ℝ)⁻¹ • p (N • x) := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ h0]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hx, rfl⟩)
end GlobalTheory.VacuumLine
