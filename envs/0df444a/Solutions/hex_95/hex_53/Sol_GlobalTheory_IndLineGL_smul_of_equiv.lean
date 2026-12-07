-- Prove2me | solution 1 for GlobalTheory.IndLineGL.smul_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:13:17.047475+00:00
-- url     : https://prove2.me/submissions/6b3118fd-3ad9-400e-8174-fa09f9bff467

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {G V V' Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.IndLineGL
theorem _root_.solution {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} (φ : ρ.Equiv ρ') {z : G} {c : ℂ}
    (h : ∀ y, ρ' z y = c • y) (x : V) : ρ z x = c • x := by
  apply φ.toLinearEquiv.injective
  have h1 := Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap z x
  rw [Representation.Equiv.toLinearEquiv_apply, h1, h, map_smul, Representation.Equiv.toLinearEquiv_apply]
end GlobalTheory.IndLineGL
