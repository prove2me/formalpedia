-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftCuspidality.periodic_of_LInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:07:16.048107+00:00
-- url     : https://prove2.me/submissions/f8ff749b-e33d-427e-b630-eba0e19567b6

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_ed.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidality
import Theorems.hex_f8.hex_21.Thm_GlobalTheory_CompanionTheory_NewformLiftCuspidality_rationalEmbedding_unipotent
import Theorems.hex_35.hex_6d.Thm_GlobalTheory_CompanionTheory_NewformLiftCuspidality_unipotent_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftCuspidality
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.NewformLiftCuspidality
theorem _root_.solution {X : Type} {φ : G2 → X} (hL : LInv φ) (g : G2) (q : ℚ) (x : 𝔸[ℚ]) :
    φ (uni2 (algebraMap ℚ 𝔸[ℚ] q + x) * g) = φ (uni2 x * g) := by
  rw [unipotent_add, ← rationalEmbedding_unipotent, mul_assoc, hL]
end GlobalTheory.CompanionTheory.NewformLiftCuspidality
