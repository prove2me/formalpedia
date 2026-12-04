-- Prove2me | solution 1 for Formalism.L2.Ker.KS.supp_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:28:21.484586+00:00
-- url     : https://prove2.me/submissions/75e0a15b-b7ec-4771-b7d9-b22cae22b37d

import Definitions.hex_b0.hex_dc.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapVal
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
import Definitions.hex_27.hex_d1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LiftOneFormsToCompatibleApply
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_e8.hex_97.Thm_Formalism_L2_Ker_yFinite
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual)
variable {D : D7}
variable {γ₀ : IsoK D} (k : KapChoice γ₀)
namespace Formalism.L2.Ker.KS
theorem _root_.solution : (Function.mulSupport fun q : {q : ℕ // q.Prime ∧ SplitK D q} => k.rt q ^ (-(k.yP q))).Finite := by
  have h := (yFinite D γ₀ k).preimage (f := fun q : {q : ℕ // q.Prime ∧ SplitK D q} => (q : ℕ)) Subtype.val_injective.injOn
  refine h.subset fun q hq => ?_
  refine ⟨q.2.1, q.2.2, fun h0 => hq ?_⟩
  show k.rt q ^ (-(k.yP q)) = 1
  rw [h0, neg_zero, zpow_zero]
end Formalism.L2.Ker.KS
