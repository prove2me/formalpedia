-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_scaleSpace_h_279f0bf4c8c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:27:43.483227+00:00
-- url     : https://prove2.me/submissions/50a45845-1b2b-4a9f-91ba-75ec48deb7a8

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
import Theorems.hex_a1.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_hf_smul_a82d5b8e5559

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution (V : HermSpace E N) (n : ℕ) (hn : 0 < n) (x y : Fin N → E) :
    (scaleSpace V n hn).h x y = n * V.h x y :=
  hf_smul _ _ _ _ _
end GroundTheory.Heights₂.Heights.NineStatements
