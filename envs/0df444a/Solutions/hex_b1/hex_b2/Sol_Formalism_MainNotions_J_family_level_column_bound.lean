-- Prove2me | solution 1 for Formalism.MainNotions.J.family_level_column_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:00:16.518152+00:00
-- url     : https://prove2.me/submissions/b6a4e4e5-92e0-4e5b-ae7c-e9fc7a837dc2

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
import Theorems.hex_cb.hex_83.Thm_Formalism_MainNotions_J_level_column_closed
import Theorems.hex_f0.hex_47.Thm_Formalism_MainNotions_J_sizeData_at_level_primes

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (hE : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      (∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp (Fm.D x i) u) ∧ (∀ u, Formalism.MainNotions.product_first_zeroth_parts.TupleChainSharpColumnValuation (Fm.X x i) (Fm.ex x hx i).tw u) ∧
        LevelPrimeCoprimeStabiliser (Fm.D x i) ∧ ServedHasModel (Fm.Gx x i) Fm.GK) : FamilyLevelPrimeInputs Fm := by
  unfold FamilyLevelPrimeInputs
  obtain ⟨x0, h⟩ := hE
  exact ⟨x0, fun x hx0 hx i => ⟨level_column_closed (h x hx0 hx i).1 (h x hx0 hx i).2.1,
    sizeData_at_level_primes (Fm.params x hx i) (Fm.ex x hx i).fdef (Fm.ex x hx i).err.edef,
    (h x hx0 hx i).2.2.1, (h x hx0 hx i).2.2.2⟩⟩
end Formalism.MainNotions.J
