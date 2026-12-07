-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.support_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:05:14.055225+00:00
-- url     : https://prove2.me/submissions/13347d2c-15b9-47b5-ab69-67d7f5bbb693

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_47.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntries
import Theorems.hex_8b.hex_c4.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Cpt_isCompact_bounded
import Theorems.hex_a8.hex_c8.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Cpt_inv_entries_le
import Theorems.hex_1b.hex_1b.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Cpt_ratio_bound
import Theorems.hex_75.hex_40.Thm_GlobalTheory_CompanionTheory_GIntIw_iwasawa_decomposition_gl_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ (ν : Fˣ →* ℂˣ) (V' : Submodule ℂ (GL (Fin 2) F → ℂ)), WhittakerModelGL2 ψ ν ν⁻¹ V' → ∀ W₀ ∈ V', ∀ R : ℝ, ∃ C : Set (GL (Fin 2) F), IsCompact C ∧ ∀ z : GL (Fin 2) F, W₀ z ≠ 0 → (∀ i j, (modulus (z.val i j) : ℝ) ≤ R) → (∀ i, (modulus (((z⁻¹ : GL (Fin 2) F).val *ᵥ e1) i) : ℝ) ≤ R) → z ∈ C := by
  intro F _ _ _ _ _ _ ψ _ ν V' H W₀ hW R
  obtain ⟨C₀, B, hB⟩ := H.bound W₀ hW 1 one_pos
  refine ⟨_, isCompact_bounded R (max (max R (B * R)) (R * (B * R) * R)), fun z hz h1 h2 => ⟨h1, ?_⟩⟩
  obtain ⟨x, m, n, κ, hκ, rfl⟩ := GlobalTheory.CompanionTheory.GIntIw.iwasawa_decomposition_gl_two F z
  exact inv_entries_le x _ _ κ hκ R B (ratio_bound H hW hB x _ _ κ hκ hz) h1 h2
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt
