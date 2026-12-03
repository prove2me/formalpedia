-- Prove2me | solution 1 for Formalism.MainNotions.J.levelPrimeClauses_of_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:52.612483+00:00
-- url     : https://prove2.me/submissions/b90bd82d-4bdc-491b-92de-8a4a2d2b5d4d

import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_f7.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLd
import Theorems.hex_cd.hex_c4.Thm_Formalism_BasicNotions_D7_ram_slopes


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
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (h : ∀ u, product_first_zeroth_parts.Conclusion2 D u) : LevelPrimeBasicClauses D := by
  intro u
  obtain ⟨h1, h2, h3, -⟩ := h u
  obtain ⟨s1, s2, -⟩ := D.ram_slopes u
  refine ⟨?_, ?_, ?_⟩
  · have h1' := congrArg (fun q : ℚ => (q : ℝ)) h1
    push_cast at h1'
    rw [h1']
    ring
  · rw [show (LocalQuadraticParts.MuH D u).mu = (D.fm u).ramLat.mu from s1]
    exact h2
  · rw [show (LocalQuadraticParts.MuH D u).muMax = (D.fm u).ramLat.muMax from s2]
    exact h3
end Formalism.MainNotions.J
