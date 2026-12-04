-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOnto.good_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:55:21.867815+00:00
-- url     : https://prove2.me/submissions/c4ca07eb-e2b7-4dc8-952f-7d53cd245402

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
  (aa : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
namespace Formalism.L2.SG.Pf.TupOnto
theorem _root_.solution {M N : Matrix (Fin n) (Fin n) E} (hM : Good aa M) (hN : Good aa N) : Good aa (M + N) := by
  intro c b x hx
  rw [Matrix.add_apply, mul_add]
  exact Submodule.add_mem _ (hM c b x hx) (hN c b x hx)
end Formalism.L2.SG.Pf.TupOnto
