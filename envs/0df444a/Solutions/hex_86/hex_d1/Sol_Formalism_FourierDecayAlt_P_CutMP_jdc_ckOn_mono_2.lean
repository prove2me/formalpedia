-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.jdc_ckOn_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:44:30.815353+00:00
-- url     : https://prove2.me/submissions/9886f8ea-3b6d-4476-b7cf-efaa642c461e

import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_52.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalMeasurabilityWeakThreshold
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution {m : ℕ∞} {UU VV : Set (B.Mat k r)} (h : UU ⊆ VV) {f : B.Mat k r → E₁} (hf : B.CkOn m VV f) :
    B.CkOn m UU f := by
  intro g₀ hg₀
  exact hf g₀ (h hg₀)
end Formalism.FourierDecayAlt.P.CutMP
