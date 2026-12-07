-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhNe.isOpen_unitSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:19.858406+00:00
-- url     : https://prove2.me/submissions/8d0c3b6c-b57d-495c-b7cd-5bc6b7421448

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Theorems.hex_da.hex_ea.Thm_GroundTheory_LocalField_isOpen_unitFiltrationUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WhNe
theorem _root_.solution (n : ℕ) : IsOpen (unitSet F n) := by
  obtain ⟨t, ht, hU⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.mp
    (isOpen_unitFiltrationUnits (K := F) n)
  have : unitSet F n = t ∩ {0}ᶜ := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, u.ne_zero⟩
      have : u ∈ Units.val ⁻¹' t := by rw [hU]; exact hu
      exact this
    · rintro ⟨hy, hy0⟩
      refine ⟨Units.mk0 y hy0, ?_, rfl⟩
      rw [← hU]
      exact hy
  rw [this]
  exact ht.inter isOpen_compl_singleton
end GlobalTheory.CompanionTheory.WhNe
