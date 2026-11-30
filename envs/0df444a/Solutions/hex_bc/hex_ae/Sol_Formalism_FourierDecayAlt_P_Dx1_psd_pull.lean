-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.psd_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:27:42.870857+00:00
-- url     : https://prove2.me/submissions/e5b13af4-7a61-4f76-882a-1c3ad22e6b54

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution {α β : Type} [DecidableEq β] (Z : Finset α) (φ : α → β) (R : β → β → ℂ)
    (hR : TB.PSDOn (Z.image φ) R) : TB.PSDOn Z (fun p q => R (φ p) (φ q)) := by
  exact hR.submatrix (fun p : Z => (⟨φ p, Finset.mem_image_of_mem φ p.2⟩ : Z.image φ))
end Formalism.FourierDecayAlt.P.Dx1
