-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GapOpMain.zx_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T12:49:50.26266+00:00
-- url     : https://prove2.me/submissions/58cce0b0-2a0e-4841-964c-14a94d3ab383

import Definitions.hex_6f.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_c2.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardAffineHyperplaneStatement
import Definitions.hex_91.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardTwoAffineHyperplanesStatement
import Definitions.hex_f6.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCountFromHyperplanesStatement
import Definitions.hex_60.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFunctionalsVanishingSubspaceStatement
import Mathlib
import Definitions.hex_f9.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumHyperplanesComplementFlags
import Theorems.hex_65.hex_83.Thm_GlobalTheory_CompanionTheory_GapOpMain_zx_map
import Theorems.hex_a7.hex_9e.Thm_GlobalTheory_CompanionTheory_GapOpMain_zx_smul
import Theorems.hex_da.hex_5a.Thm_GlobalTheory_CompanionTheory_GLFirstBasisOrbit_exists_scalar_stabilizer_line
import Theorems.hex_17.hex_82.Thm_GlobalTheory_CompanionTheory_GLFirstBasisOrbit_mem_stabV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Classical PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.GLFirstBasisOrbit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GapOpMain
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {V Γ : Type} [AddCommGroup V] [Module ℂ V] [Group Γ]
  {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {red : Γ →* GL (Fin (n + 1)) k} {ρ : Γ →* Module.End ℂ V} {t : Module.End ℂ V}
  {v : Submodule k (Fin (n + 1) → k) → V}
namespace GlobalTheory.CompanionTheory.GapOpMain
theorem _root_.solution (hD : LatData k n B red ρ t v) (j : ℕ) : zx v (e0 k n) j ∈ stabV red ρ := by
  rw [mem_stabV]
  intro γ h
  obtain ⟨s, hs, hse⟩ := exists_scalar_stabilizer_line (red γ) h
  rw [zx_map hD, hse, zx_smul v _ _ hs]
end GlobalTheory.CompanionTheory.GapOpMain
