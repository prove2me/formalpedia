-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition.orth_xplus_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:00:42.2711+00:00
-- url     : https://prove2.me/submissions/0e13b602-1a2e-43f5-a993-888f794d0a8f

import Mathlib
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Theorems.hex_b1.hex_f4.Thm_PI_ScalarPairDr_W_mem_orth_Xplus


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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
  {β : S.V ≃ₗ[E] S.V}
namespace Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
theorem _root_.solution {T₀ : E} (G : LFlag S r T₀) {v : S.V} :
    v ∈ orth S (Xplus G) ↔ (∀ a, S.hT (G.fl.e a) v = 0) ∧ S.hT G.fl.z v = 0 :=
  PI.ScalarPairDr.W.mem_orth_Xplus (S := S) G.fl
end Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
