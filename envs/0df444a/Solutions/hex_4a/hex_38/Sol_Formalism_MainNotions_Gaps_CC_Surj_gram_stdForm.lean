-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.gram_stdForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:17:02.275302+00:00
-- url     : https://prove2.me/submissions/ee32d619-a12d-417a-aa02-b2e76350a916

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {k : ℕ}
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution : gram (Formalism.MainNotions.StandardLattice.stdForm E k) = 1 := by
  ext i j
  show ∑ a, star ((Pi.single i 1 : Fin k → E) a) * (Pi.single j 1 : Fin k → E) a = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, star_one, one_mul, Matrix.one_apply, Pi.single_apply]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h
end Formalism.MainNotions.Gaps.CC.Surj
