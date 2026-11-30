-- Prove2me | solution 1 for GlobalTheory.T.deg_iSup_map_rankOne_lattice_of_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:24.766275+00:00
-- url     : https://prove2.me/submissions/2ae7a159-c618-4560-ac6b-ccaa6de37da6

import Mathlib
import Definitions.hex_2e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegISupMapRankOneLatticeOfGram
import Mathlib
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_51.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexISupMapEqPowStatement
import Definitions.hex_0f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegISupMapRankOneLatticeOfGramStatement
import Theorems.hex_03.hex_89.Thm_GlobalTheory_deg_iSup_map_of_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (W V : Type) [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  (hW : HermFam K W) (hV : HermFam K V) (p : ℕ) (M : Fin p → (W →ₗ[K] V)) (ℓ : Submodule (𝓞 K) W)
  (y : Matrix (Fin p) (Fin p) K), ℓ.FG → latRank K ℓ = 1 → (∀ a, Function.Injective (M a)) →
  iSupIndep (fun a => Submodule.span K ((ℓ.map ((M a).restrictScalars (𝓞 K)) : Submodule (𝓞 K) V) : Set V)) →
  (∀ (s : K →+* ℂ) a b, ∀ c ∈ ℓ, hV.form s (M b c) (M a c) = s (y a b) * hW.form s c c) →
  y.det ≠ 0 ∧ deg hV (⨆ a, ℓ.map ((M a).restrictScalars (𝓞 K))) =
    p * deg hW ℓ - (∑ s : K →+* ℂ, Real.log ‖s y.det‖) / (2 * Module.finrank ℚ K) := by
  first | exact @GlobalTheory.deg_iSup_map_of_gram | exact GlobalTheory.deg_iSup_map_of_gram | (intros; apply GlobalTheory.deg_iSup_map_of_gram <;> assumption)
end _root_.GlobalTheory.T
