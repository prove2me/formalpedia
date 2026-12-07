-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RInvL.row_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:54.878773+00:00
-- url     : https://prove2.me/submissions/b5c028e4-81fe-4d54-bec9-a276effe33f9

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_19.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariant
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RInvL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RInvL
theorem _root_.solution (h : GL (Fin 2) F) (e : h.val 1 1 = 0) : h.val 1 0 ≠ 0 := by
  intro e'
  have hd : (h.val).det ≠ 0 := by
    have := h.isUnit.map (Matrix.detMonoidHom (n := Fin 2) (R := F))
    exact this.ne_zero
  apply hd
  rw [Matrix.det_fin_two, e, e']
  ring
end GlobalTheory.CompanionTheory.RInvL
