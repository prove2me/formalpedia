-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTestVector.ord_of_mem_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:46.125488+00:00
-- url     : https://prove2.me/submissions/c63b5633-b504-4e81-8b3b-d800c260a51a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
import Theorems.hex_bd.hex_6a.Thm_GroundTheory_LocalField_unitFiltrationUnits_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinTestVector
theorem _root_.solution {v : Fˣ} {m : ℕ} (hv : v ∈ unitFiltrationUnits F m) : ord (v : F) = 0 :=
  mem_unitFiltrationUnits_zero_iff_ord.1 (unitFiltrationUnits_antitone (Nat.zero_le m) hv)
end GlobalTheory.CompanionTheory.RankinTestVector
