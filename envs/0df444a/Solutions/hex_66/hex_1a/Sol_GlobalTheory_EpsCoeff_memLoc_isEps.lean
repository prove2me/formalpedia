-- Prove2me | solution 1 for GlobalTheory.EpsCoeff.memLoc_isEps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:17.825696+00:00
-- url     : https://prove2.me/submissions/78068f9c-7ea3-48a3-a1b0-85eb6397b2d6

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKGal
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.EpsCoeff
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.EpsCoeff
theorem _root_.solution {ε : OCb l} (h : IsEps ε) : GlobalTheory.MemLoc.IsEps ε := by
  obtain ⟨h1, δ, hδ, hne⟩ := h
  have : (frobeniusEquiv (OCb l) l).symm ε = δ :=
    (RingEquiv.symm_apply_eq _).2 (by rw [frobeniusEquiv_def, hδ])
  exact ⟨h1, by rw [this]; exact hne⟩
end GlobalTheory.EpsCoeff
