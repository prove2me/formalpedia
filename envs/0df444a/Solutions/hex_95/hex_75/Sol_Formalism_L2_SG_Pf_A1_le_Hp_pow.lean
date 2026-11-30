-- Prove2me | solution 1 for Formalism.L2.SG.Pf.A1_le_Hp_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:39:25.913385+00:00
-- url     : https://prove2.me/submissions/c487783f-b4f0-4ef2-a2dc-451857ead687

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf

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
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hH2 : 2 ≤ P.Hp) : A1 P ≤ P.Hp ^ (22 * (r + 1) ^ 2) := by
  unfold A1
  have hH : 1 ≤ P.Hp := by linarith
  calc 4 * P.Hp ^ (4 * (r + 1)) ≤ P.Hp ^ 2 * P.Hp ^ (4 * (r + 1)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by linarith) _)
    _ = P.Hp ^ (4 * (r + 1) + 2) := by ring
    _ ≤ _ := pow_le_pow_right₀ hH (by nlinarith)
end Formalism.L2.SG.Pf
