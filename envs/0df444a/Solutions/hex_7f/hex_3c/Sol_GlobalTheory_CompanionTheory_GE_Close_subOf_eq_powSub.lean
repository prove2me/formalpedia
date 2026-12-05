-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Close.subOf_eq_powSub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:32:30.154403+00:00
-- url     : https://prove2.me/submissions/520efc93-34c6-46b1-95ab-9fad2caf69c9

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement
import Theorems.hex_a5.hex_70.Thm_GlobalTheory_CompanionTheory_GE_Close_mem_secs_subOf
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_CompanionTheory_GE_le_iff_secs_subset
import Theorems.hex_eb.hex_0f.Thm_GlobalTheory_CompanionTheory_GE_secs_powSub
import Theorems.hex_cc.hex_23.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}
variable {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [X.Over (Spec (.of R))]
theorem solution (Q : X.IdealSheafData) (n : ℕ)
    (hQ : ∀ U : X.affineOpens, Q.ideal U = Ideal.map (toFunctions (A := R) U.1) (I ^ n)) :
    subOf Q = powSub I (𝟙_ X.Modules) n := by
  have hE : (𝟙_ X.Modules).IsQuasicoherent := (isCoherent_unit X).1
  have key : ∀ (U : X.affineOpens) (x : Γ(𝟙_ X.Modules, U.1)),
      x ∈ secs (powSub I (𝟙_ X.Modules) n) U.1 ↔ fn U.1 x ∈ Q.ideal U := by
    intro U x
    rw [secs_powSub I _ hE n U.1 U.2, hQ U, SetLike.mem_coe]
    have e : Submodule.map (fn U.1).toLinearMap (Ideal.map (toFunctions (A := R) U.1) (I ^ n) • ⊤ :
        Submodule Γ(X, U.1) Γ(𝟙_ X.Modules, U.1)) = Ideal.map (toFunctions (A := R) U.1) (I ^ n) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
      simp
    constructor
    · intro h
      rw [← e]
      exact ⟨x, h, rfl⟩
    · intro h
      rw [← e] at h
      obtain ⟨y, hy, hyx⟩ := h
      have hxy : y = x := (fn U.1).injective hyx
      exact hxy ▸ hy
  apply le_antisymm
  · rw [le_iff_secs_subset]
    intro U x hx
    exact (key U x).2 ((mem_secs_subOf Q U x).1 hx)
  · rw [le_iff_secs_subset]
    intro U x hx
    exact (mem_secs_subOf Q U x).2 ((key U x).1 hx)
