-- Prove2me | solution 1 for GlobalTheory.T.schwartz_bruhat_restriction_and_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:56.556999+00:00
-- url     : https://prove2.me/submissions/16ae1318-8ee5-4dfc-b428-dccf45a8c282

import Mathlib
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_c2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProductStatement
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d3.hex_6b.Thm_GlobalTheory_ThK_AdaptEv_sb_restrL_prodVac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [TopologicalSpace R] [Zero R] [T1Space R] {κ ι κ₁ : Type} [Fintype κ] [Fintype ι] [Fintype κ₁] (eq : κ ≃ ι ⊕ κ₁),
    (∀ g ∈ SB (κ → R), restrL eq g ∈ SB (κ₁ → R)) ∧ ∀ A ∈ SB (ι → R), ∀ φ ∈ SB (κ₁ → R), prodVac eq A φ ∈ SB (κ → R) := by
  first | exact @GlobalTheory.ThK.AdaptEv.sb_restrL_prodVac | exact GlobalTheory.ThK.AdaptEv.sb_restrL_prodVac | (intros; apply GlobalTheory.ThK.AdaptEv.sb_restrL_prodVac <;> assumption)
end _root_.GlobalTheory.T
