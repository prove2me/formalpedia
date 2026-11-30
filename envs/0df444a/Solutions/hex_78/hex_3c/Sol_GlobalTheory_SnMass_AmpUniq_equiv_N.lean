-- Prove2me | solution 1 for GlobalTheory.SnMass.AmpUniq.equiv_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:23.801128+00:00
-- url     : https://prove2.me/submissions/d2fbf10a-dff5-4564-8ca7-b6210d0aa635

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_50.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitaryStatement
import Definitions.hex_71.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodularStatement
import Definitions.hex_4b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselAmplitudeIndependentOfQuotientMeasure
import Theorems.hex_01.hex_b6.Thm_GlobalTheory_SgInf_isClosedSub_UWset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.AmpUniq
namespace GlobalTheory.SnMass.AmpUniq
theorem _root_.solution {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    {z : Fin (2 * r + k + 1) → ℂ} {ψ : Mat k r → ℂ} {π : Mat k r → (Wp →L[ℂ] Wp)} {Φ : Mat k r → Wp}
    (hπ : IsURepOn (UWset k r z) π) (hΦ : IsSPsiEquiv z ψ π Φ) {n : Mat k r} (hn : n ∈ Nset k r)
    {x : Mat k r} (hx : x ∈ GG k r) : Φ (n * x) = ψ n • Φ x := by
  have h1 : (1 : Mat k r) ∈ UWset k r z := (isClosedSub_UWset (k := k) (r := r) z).2.2.1
  have e := hΦ 1 h1 n hn x hx
  rw [hπ.1.1, one_mul, ContinuousLinearMap.one_apply] at e
  exact e
end GlobalTheory.SnMass.AmpUniq
