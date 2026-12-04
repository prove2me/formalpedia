-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Th.VacIn.ofRec_toRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:53:23.792677+00:00
-- url     : https://prove2.me/submissions/2ea04e9b-8acd-4420-b3c4-bee9ec3e9e9c

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Th
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
variable {R : Ranks} (H : Host R) {ι : Type} [Fintype ι] (emb : ι → H.E →+* ℂ)
variable (D : D7)
variable {D} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace GlobalTheory.Mem.Col2.Th
namespace VacIn
theorem _root_.solution (V : VacIn D.host (TaylorLogMetric.embT D) cc δ) : VacIn.ofRec V.toRec = V := rfl
end VacIn
end GlobalTheory.Mem.Col2.Th
