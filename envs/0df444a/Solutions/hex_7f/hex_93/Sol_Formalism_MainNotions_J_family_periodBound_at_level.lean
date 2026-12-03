-- Prove2me | solution 1 for Formalism.MainNotions.J.family_periodBound_at_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:09:51.643257+00:00
-- url     : https://prove2.me/submissions/99a46e1f-f093-40ab-a9a6-5b9629f81d4b

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
import Theorems.hex_b1.hex_b2.Thm_Formalism_MainNotions_J_family_level_column_bound
import Theorems.hex_c3.hex_c0.Thm_Formalism_MainNotions_J_family_pairing_integrality
import Theorems.hex_83.hex_57.Thm_Formalism_MainNotions_WeightDegreeSizes_l2_and_fourth_complement_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hS : ServF Fm)
    (hE : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      ((∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp (Fm.D x i) u) ∧ (∀ u, Formalism.MainNotions.product_first_zeroth_parts.TupleChainSharpColumnValuation (Fm.X x i) (Fm.ex x hx i).tw u) ∧
        (∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 (Fm.D x i) u)) ∧
      (TwistedChainIntegral (Fm.D x i) (Fm.ex x hx i).tw ∧ PeriodClassSumWeyl (Fm.D x i) ∧
        TwistedPeriodIntegral (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw) ∧
      LevelPrimeCoprimeStabiliser (Fm.D x i) ∧ ServedHasModel (Fm.Gx x i) Fm.GK) {C1 C2 : ℝ} (hCL : FamilyPeriodFormCond Fm C1 C2) (hSg : familySizeBoundAtTypePrime Fm C1)
    (hlin : ∀ x (i : Fm.Ix x), PerColSmul (Fm.D x i)) : familyL2Bound Fm ∧ familyFourthComplement Fm := by
  obtain ⟨x0, hE⟩ := hE
  refine l2_and_fourth_complement_family Fm (family_pairing_integrality Fm ⟨x0, fun x hx hx1 i => ?_⟩) hS
    (family_level_column_bound Fm ⟨x0, fun x hx hx1 i => ?_⟩) hCL hSg hlin
  · obtain ⟨⟨_, _, a⟩, ⟨b, c, d⟩, _, _⟩ := hE x hx hx1 i
    exact ⟨a, b, c, d⟩
  · obtain ⟨⟨a, b, _⟩, _, c, d⟩ := hE x hx hx1 i
    exact ⟨a, b, c, d⟩
end Formalism.MainNotions.J
