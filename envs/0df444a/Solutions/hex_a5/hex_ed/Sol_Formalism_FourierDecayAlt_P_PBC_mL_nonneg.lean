-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.mL_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:39:00.324215+00:00
-- url     : https://prove2.me/submissions/391c91a5-ade8-465a-ad3d-26bc4e2b2dea

import Definitions.hex_1c.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocSupStep
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_0f.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution {f : ℕ} (K : ℕ) (L : Fin f → ℝ) (hL : ∀ v, 0 ≤ L v) (σ : crystallineComparison.V f) : 0 ≤ crystallineComparison.mL K L σ := Finset.prod_nonneg fun v _ => by
    unfold crystallineComparison.mfac
    split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one (pow_nonneg (div_nonneg (hL v) (norm_nonneg _)) _)
end Formalism.FourierDecayAlt.P.PBC
