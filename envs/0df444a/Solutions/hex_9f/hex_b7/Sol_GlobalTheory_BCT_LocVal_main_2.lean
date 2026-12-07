-- Prove2me | solution 2 for GlobalTheory.BCT.LocVal.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:44:06.110102+00:00
-- url     : https://prove2.me/submissions/0669b792-cee1-4108-8884-35b90e659f2c

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryLocalPointEqMapRational
import Theorems.hex_03.hex_8d.Thm_GlobalTheory_BCT_LocVal_map_mem_UL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.LocVal
namespace GlobalTheory.BCT.LocVal
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, ∀ (γ : UE E n) (w : Pl E),
    ((locPt w γ : UL n w) : GLw n w) = Matrix.GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) (γ : GL (Fin n) E) := by
  intro E _ _ _ _ n γ w
  unfold locPt toSub
  rw [dif_pos (map_mem_UL γ w)]
end GlobalTheory.BCT.LocVal
