-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_strictAnti_of_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:06:08.239745+00:00
-- url     : https://prove2.me/submissions/21274345-d7b2-4337-9297-4fcae9af24d7

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open MeasureTheory NumberField Matrix Finset IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S
open scoped TensorProduct InnerProductSpace ComplexOrder
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution {n : ℕ} (f : Fin n → ℝ)
    (h : ∀ (i : Fin n) (hi : i.val + 1 < n), f ⟨i.val + 1, hi⟩ < f i) : StrictAnti f := by
  have key : ∀ (k i : ℕ) (hi : i < n) (hk : i + k + 1 < n), f ⟨i + k + 1, hk⟩ < f ⟨i, hi⟩ := by
    intro k
    induction k with
    | zero => intro i hi hk; exact h ⟨i, hi⟩ hk
    | succ k ih =>
      intro i hi hk
      exact (h ⟨i + k + 1, by omega⟩ hk).trans (ih i hi (by omega))
  intro a b hab
  have hab' : a.val < b.val := hab
  have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ :=
    Fin.ext (show b.val = a.val + (b.val - a.val - 1) + 1 by omega)
  rw [hb]
  exact key _ a.val a.isLt _
end Formalism.MainNotions.S.Inh
