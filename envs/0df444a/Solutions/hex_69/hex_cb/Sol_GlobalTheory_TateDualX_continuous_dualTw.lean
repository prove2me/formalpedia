-- Prove2me | solution 1 for GlobalTheory.TateDualX.continuous_dualTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:50:23.647752+00:00
-- url     : https://prove2.me/submissions/9ceccd55-49c0-4a2a-80bc-fbd18e07c95b

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_87.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsUEqCycLL
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousLoc
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTateDualLocalGaloisRepAtPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.TateDualX
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] {k : ℕ}
namespace GlobalTheory.TateDualX
theorem _root_.solution (c : G →* LLˣ) (M : G →* Matrix (Fin k) (Fin k) LL)
    (hc : Continuous fun g => ((c g : LLˣ) : LL)) (hM : Continuous fun g => M g) :
    Continuous fun g => dualTw c M g :=
  hc.smul (hM.comp continuous_inv).matrix_transpose
end GlobalTheory.TateDualX
