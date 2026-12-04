-- Prove2me | solution 1 for GlobalTheory.HatNF.MirrorLift.cpt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:41:52.152377+00:00
-- url     : https://prove2.me/submissions/eeb5467b-aecd-43e7-9c8e-a3f5203553ef

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperatorStatement
import Definitions.hex_90.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetConjugateTopCoefficientStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinorStatement
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnitStatement
import Definitions.hex_93.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RightOperatorDualMemOfInfiniteStatement
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualMatrixFrameFvecStatement
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
omit [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.HatNF.MirrorLift
theorem _root_.solution {k r : ℕ} {Bs : B.RealPlaceData k r Wp Wq} {F F₂ : B.Mat k r → (Wq →L[ℂ] Wp)} (hF : KB.CptCoef Bs F)
    (h : ∀ g ∈ B.GV k r, F₂ g = F g) : KB.CptCoef Bs F₂ := by
  obtain ⟨hs, ⟨R, hR⟩, ⟨ε, hε, hG⟩⟩ := hF
  refine ⟨fun g₀ hg₀ => ?_, ⟨R, fun g hg h' => hR g hg (h g hg ▸ h')⟩,
    ⟨ε, hε, fun g hg h' => hG g hg (h g hg ▸ h')⟩⟩
  obtain ⟨U, F', hU, hgU, hF', he⟩ := hs g₀ hg₀
  exact ⟨U, F', hU, hgU, hF', fun x hx hG => by rw [h x hG, he x hx hG]⟩
end GlobalTheory.HatNF.MirrorLift
