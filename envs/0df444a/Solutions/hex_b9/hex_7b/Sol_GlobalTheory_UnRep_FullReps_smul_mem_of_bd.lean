-- Prove2me | solution 1 for GlobalTheory.UnRep.FullReps.smul_mem_of_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:03.364812+00:00
-- url     : https://prove2.me/submissions/0c5800ec-e6ff-4776-95c6-1a7f315fb6e5

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryClassNumberDecomposition
import Definitions.hex_ba.hex_85.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupportStatement
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_AdLat_Translate_fv_mem_hat
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.FullReps
open GlobalTheory.AdLat.Translate GlobalTheory.UnRep.SmallMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable [NumberField E]
namespace GlobalTheory.UnRep.FullReps
theorem _root_.solution {L Λ : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) {h : GL (Fin n) (RA F E)}
    (hΛ : (Λ : Set (Fin n → E)) = latOf F h.1 L) {a : 𝓞 E} (h1 : Bd L a h.1) (h2 : Bd L a (h⁻¹).1) :
    (∀ v ∈ Λ, a • v ∈ L) ∧ ∀ v ∈ L, a • v ∈ Λ := by
  constructor
  · intro v hv
    obtain ⟨z, hz, e⟩ : v ∈ latOf F h.1 L := hΛ ▸ hv
    rw [← (hat_rational_points_and_approx F E n L hL hsp).1]
    have : a • v = (a : E) • v := rfl
    rw [this, fv_smul, ← e]
    exact h1 z hz
  · intro v hv
    have : a • v ∈ latOf F h.1 L := by
      refine ⟨_, h2 _ (fv_mem_hat hv), ?_⟩
      have : a • v = (a : E) • v := rfl
      rw [this, fv_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    rwa [← hΛ] at this
end GlobalTheory.UnRep.FullReps
