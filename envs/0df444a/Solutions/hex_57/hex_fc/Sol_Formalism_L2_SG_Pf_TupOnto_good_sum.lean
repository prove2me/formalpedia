-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOnto.good_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:17:28.474917+00:00
-- url     : https://prove2.me/submissions/a5203984-8074-4dd4-a599-9707ac7b3f13

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
import Theorems.hex_b9.hex_0d.Thm_Formalism_L2_SG_Pf_TupOnto_good_zero
import Theorems.hex_5b.hex_6a.Thm_Formalism_L2_SG_Pf_TupOnto_good_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
theorem _root_.solution {M : ℕ → Matrix (Fin n) (Fin n) E} (hM : ∀ k, Good aa (M k)) (t : Finset ℕ) :
    Good aa (∑ k ∈ t, M k) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact good_zero aa
  | insert k t hk ih => rw [Finset.sum_insert hk]; exact good_add aa (hM k) ih
end Formalism.L2.SG.Pf.TupOnto
