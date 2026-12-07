-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhNe.modulus_eq_one_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:21.661333+00:00
-- url     : https://prove2.me/submissions/eb46835c-549f-4663-b651-474086ce528e

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Theorems.hex_66.hex_b1.Thm_GroundTheory_LocalField_modulus_eq_one_iff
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
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WhNe
theorem _root_.solution {n : ℕ} {h : Fˣ} (hh : h ∈ unitFiltrationUnits F n) :
    modulus (h : F) = 1 :=
  modulus_eq_one_iff.mpr ⟨h.ne_zero, mem_unitFiltrationUnits_zero_iff_ord.mp
    (unitFiltrationUnits_antitone (Nat.zero_le n) hh)⟩
end GlobalTheory.CompanionTheory.WhNe
