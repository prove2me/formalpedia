-- Prove2me | solution 1 for GlobalTheory.BCT.inf_mu_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:48:29.857481+00:00
-- url     : https://prove2.me/submissions/12e940fc-ee66-4879-9d20-cbb340475622

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_6c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMInfinityComponentGlobalUnit
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_1d.hex_0c.Thm_GlobalTheory_CuspRep_NormTriv_infId_pInf
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_CuspRep_pInf_algebraMap
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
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
open GlobalTheory GlobalTheory.BCT
namespace GlobalTheory.BCT
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (μ : HChar E) (e : InfinitePlace E → ℤ),
    IsMu μ e → ∀ k : Eˣ, ((μ.inf k : ℂˣ) : ℂ) = ∏ v : InfinitePlace E, (v.embedding (k : E) / (‖v.embedding (k : E)‖ : ℂ)) ^ e v := by
  intro E _ _ _ μ e hμ k
  have h1 : μ.inf k = chiInf μ (Units.map (GlobalTheory.CuspRep.pInf E).toMonoidHom (Neutral.B1.diagUnits E k)) := by
    rw [chiInf, MonoidHom.comp_apply, GlobalTheory.CuspRep.NormTriv.infId_pInf]
    change μ.1 (Formalism.L2.Host.infDiag k) = _
    rw [Formalism.L2.Host.infDiag, MonoidHom.finsetProd_apply]
    rfl
  rw [h1, hμ.2.2.2.2]
  refine Finset.prod_congr rfl fun v _ => ?_
  have : (Units.map (GlobalTheory.CuspRep.pInf E).toMonoidHom (Neutral.B1.diagUnits E k)).1 v = v.embedding (k : E) :=
    GlobalTheory.CuspRep.pInf_algebraMap (k : E) v
  rw [this]
end GlobalTheory.BCT
