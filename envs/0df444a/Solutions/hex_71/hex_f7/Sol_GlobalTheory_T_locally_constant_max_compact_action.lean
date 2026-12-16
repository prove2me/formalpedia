-- Prove2me | solution 1 for GlobalTheory.T.locally_constant_max_compact_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:57:00.232557+00:00
-- url     : https://prove2.me/submissions/9081c5a0-6a9c-44b7-9ba3-952131eca99a

import Mathlib
import Definitions.hex_ef.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantMaxCompactAction
import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ab.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantMaxCompactActionStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d1.hex_95.Thm_GlobalTheory_KPartLocConst_locOp_kpart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a a' : ℕ}
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K → ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F B.v₁),
      IsLocallyConstant (fun k : KAt K (evFin F B.v₁) => locOp B.v₁ (om' (k.1, 1)) φ) ∧
        (Set.range fun k : KAt K (evFin F B.v₁) => locOp B.v₁ (om' (k.1, 1)) φ).Finite := by
  first | exact @GlobalTheory.KPartLocConst.locOp_kpart | exact GlobalTheory.KPartLocConst.locOp_kpart | (intros; apply GlobalTheory.KPartLocConst.locOp_kpart <;> assumption)
end _root_.GlobalTheory.T
