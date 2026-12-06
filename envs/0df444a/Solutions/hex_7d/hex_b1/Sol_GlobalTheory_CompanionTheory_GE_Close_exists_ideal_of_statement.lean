-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Close.exists_ideal_of_statement
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:07:36.299623+00:00
-- url     : https://prove2.me/submissions/d2819dfc-cd79-4fcf-9ebd-faa331ce062f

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
import Theorems.hex_68.hex_2e.Thm_GlobalTheory_CompanionTheory_GE_Close_eq_subOf_of_qcoh
import Theorems.hex_74.hex_4e.Thm_GlobalTheory_CompanionTheory_GE_Close_isProper_of_support_subset
import Theorems.hex_39.hex_88.Thm_GlobalTheory_CompanionTheory_GE_Close_subOf_le_iff
import Theorems.hex_e0.hex_5f.Thm_GlobalTheory_CompanionTheory_GE_Close_subOf_qcoh
import Theorems.hex_97.hex_63.Thm_GlobalTheory_CompanionTheory_GE_Close_subOf_sup
import Theorems.hex_a0.hex_91.Thm_GlobalTheory_CompanionTheory_GE_Close_support_subset_of_supportedIn
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_CompanionTheory_GE_Close_supportedIn_subOf
import Theorems.hex_cc.hex_23.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_unit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
theorem solution [IsSeparated (X ↘ Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))]
    (hS : Statement I (⊥ : X.IdealSheafData)) (J Q : ℕ → X.IdealSheafData)
    (hQ : ∀ e, subOf (Q e) = powSub I (𝟙_ X.Modules) (e + 1)) (hJQ : ∀ e, Q e ≤ J e)
    (hsucc : ∀ e, J e = J (e + 1) ⊔ Q e)
    (hprop : IsProper ((J 0).subschemeι ≫ (X ↘ Spec (.of R)))) :
    ∃ JB : X.IdealSheafData, IsProper (JB.subschemeι ≫ (X ↘ Spec (.of R))) ∧
      ∀ e, JB ⊔ Q e = J e := by
  have hcs : ClosedSys I (𝟙_ X.Modules) (fun e => subOf (J e)) :=
    { qcoh := fun e => subOf_qcoh (J e)
      pow_le := fun e => by
        rw [← hQ]
        exact subOf_le_iff.2 (hJQ e)
      succ := fun e => by
        rw [← hQ, ← subOf_sup, ← hsucc] }
  have hk : ∀ e, Killed (⊥ : X.IdealSheafData) (subOf (J e)) := by
    intro e U a ha x
    have ha0 : a = 0 := by simpa using ha
    rw [ha0, zero_smul]
    exact ⟨0, map_zero _⟩
  obtain ⟨B, hBq, ⟨T, hT, hsup⟩, hB⟩ := hS (𝟙_ X.Modules) (isCoherent_unit X) _ hcs hk
    ⟨J 0, hprop, supportedIn_subOf (J 0)⟩
  obtain ⟨JB, rfl⟩ := eq_subOf_of_qcoh B hBq
  refine ⟨JB, isProper_of_support_subset _ JB T hT
    (support_subset_of_supportedIn JB T.support.isClosed hsup), fun e => ?_⟩
  have h1 : subOf (JB ⊔ Q e) = subOf (J e) := by
    rw [subOf_sup, hQ]
    exact hB e
  exact le_antisymm (subOf_le_iff.1 h1.le) (subOf_le_iff.1 h1.ge)
