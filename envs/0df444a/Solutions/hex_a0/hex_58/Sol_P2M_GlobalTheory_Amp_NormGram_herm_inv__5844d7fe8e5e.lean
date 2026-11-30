-- Prove2me | solution 1 for P2M_GlobalTheory_Amp_NormGram_herm_inv__5844d7fe8e5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:21:58.535077+00:00
-- url     : https://prove2.me/submissions/05d949b9-2050-425e-9d58-176121b49840

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberNormalFormEqGramProjection
import Theorems.hex_d1.hex_48.Thm_GlobalTheory_Amp_NormGram_HH
import Theorems.hex_ee.hex_4d.Thm_GlobalTheory_Amp_NormGram_unit_of_UH
import Theorems.hex_90.hex_0d.Thm_GlobalTheory_Amp_NormGram_herm_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormGram
variable {k r : ℕ}
namespace GlobalTheory.Amp.NormGram
theorem _root_.solution {g : Mat k r} (hg : g ∈ GG k r) (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (g⁻¹ *ᵥ v) w = herm (Hpk k r) v (g *ᵥ w) := by
  rw [← herm_iso hg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (unit_of_UH HH hg), Matrix.one_mulVec]
end GlobalTheory.Amp.NormGram
