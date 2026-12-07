-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt.isCompact_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:44:36.114948+00:00
-- url     : https://prove2.me/submissions/84f0b208-a241-4af4-80d3-0a511992e5cb

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_47.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportCompactBoundedEntries
import Theorems.hex_04.hex_b4.Thm_GlobalTheory_CompanionTheory_LFDual_ZRho_isCompact_modulus_le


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
theorem _root_.solution (R M : ℝ) :
    IsCompact {g : GL (Fin 2) F | (∀ i j, (modulus (g.val i j) : ℝ) ≤ R) ∧
      ∀ i j, (modulus ((g⁻¹ : GL (Fin 2) F).val i j) : ℝ) ≤ M} := by
  haveI : T2Space F := inferInstance
  have hM : ∀ S : ℝ, IsCompact {A : Matrix (Fin 2) (Fin 2) F | ∀ i j, (modulus (A i j) : ℝ) ≤ S} := by
    intro S
    have hO : IsCompact {x : F | (modulus x : ℝ) ≤ S} := GlobalTheory.CompanionTheory.LFDual.ZRho.isCompact_modulus_le S
    have h := isCompact_univ_pi fun _ : Fin 2 => isCompact_univ_pi fun _ : Fin 2 => hO
    have e : {A : Matrix (Fin 2) (Fin 2) F | ∀ i j, (modulus (A i j) : ℝ) ≤ S} =
        Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => {x : F | (modulus x : ℝ) ≤ S} :=
      Set.ext fun A => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
    exact e ▸ h
  have h := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin 2) (Fin 2) F)).isCompact_preimage
    ((hM R).prod ((hM M).image MulOpposite.continuous_op))
  convert h using 1
  ext g
  exact ⟨fun h => ⟨h.1, _, h.2, rfl⟩, fun ⟨h1, A, hA, e⟩ => ⟨h1, fun i j => by
    have : A = ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := MulOpposite.op_injective e
    exact this ▸ hA i j⟩⟩
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Cpt
