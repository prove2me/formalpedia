-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.U_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:05.473707+00:00
-- url     : https://prove2.me/submissions/7d706f4d-eed7-459f-a385-f978f419f673

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
import Theorems.hex_8d.hex_fa.Thm_Formalism_MainNotions_LemmaBAlt_E_mem
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_0a.hex_72.Thm_Formalism_GrowthSums_KapPrime_u2
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (he : Function.Injective e) (s : ℤ) (u : Module.End F (MvPolynomial (Fin N × Fin k) F))
    (hu : u ∈ Umon (glOpsE F LL S e)) (f : MvPolynomial (Fin N × Fin k) F)
    (hf : f ∈ TotSub F LL S e s) : u f ∈ TotSub F LL S e s := by
  unfold Umon at hu
  induction hu using Submonoid.closure_induction generalizing f with
  | mem u hu =>
    obtain ⟨ab, rfl⟩ := hu
    exact E_mem LL S e he s _ _ f hf
  | one => exact hf
  | mul u1 u2 _ _ h1 h2 => exact h1 _ (h2 _ hf)
end Formalism.MainNotions.LemmaBAlt
