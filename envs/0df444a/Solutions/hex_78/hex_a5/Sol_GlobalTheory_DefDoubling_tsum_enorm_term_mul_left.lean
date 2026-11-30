-- Prove2me | solution 1 for GlobalTheory.DefDoubling.tsum_enorm_term_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:05:32.534129+00:00
-- url     : https://prove2.me/submissions/b6ad55c1-b779-4ad8-9644-ec64b59223e6

import Mathlib
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_00.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateEqSumOfIsKFinite
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumEnormTermMulLeft
import Theorems.hex_87.hex_08.Thm_GlobalTheory_Eis_term_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
variable {G G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  {i : G × G →* G₂} {P Γ₂ K₂ : Subgroup G₂} {Γ K : Subgroup G} [Countable Γ] {r : Γ → Γ₂}
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {𝓕 : Set G} {A : Finset G}
  {ι : Type} [Fintype ι] {kk : ι → G₂} {cc : ι → G₂ → ℂ}
namespace GlobalTheory.DefDoubling
theorem _root_.solution {Φ : G₂ → ℂ} (hΦ : LeftInv (P ⊓ Γ₂) Φ) {γ : G₂} (hγ : γ ∈ Γ₂) (g : G₂) :
    ∑' q, ‖term P Γ₂ Φ (γ * g) q‖ₑ = ∑' q, ‖term P Γ₂ Φ g q‖ₑ :=
  (tsum_congr fun q => by rw [term_mul_left hΦ ⟨γ, hγ⟩ g q]).trans ((rmulEquiv P Γ₂ ⟨γ, hγ⟩).tsum_eq fun q => ‖term P Γ₂ Φ g q‖ₑ)
end GlobalTheory.DefDoubling
