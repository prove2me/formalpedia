-- Prove2me | solution 1 for GlobalTheory.Mass.FiniteClasses.of_isCompact_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:15.385838+00:00
-- url     : https://prove2.me/submissions/50d9af7e-794b-4dce-989c-ec3cc49831f5

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_63.hex_38.Thm_GlobalTheory_Mass_FiniteClasses_of_le
import Theorems.hex_79.hex_76.Thm_GlobalTheory_Mass_FiniteClasses_of_ge
import Theorems.hex_1a.hex_f5.Thm_GlobalTheory_Mass_relIndex_ne_zero_of_isOpen
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
variable {G : Type} [Group G]
variable {Γ K K' : Subgroup G}
namespace GlobalTheory.Mass
namespace FiniteClasses
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] (h : FiniteClasses Γ K)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) (hc' : IsCompact (K' : Set G))
    (ho' : IsOpen (K' : Set G)) : FiniteClasses Γ K' := by
  refine (h.of_le (K' := K' ⊓ K) inf_le_right ?_).of_ge inf_le_left ?_
  · rw [Subgroup.inf_relIndex_right]; exact relIndex_ne_zero_of_isOpen hc ho'
  · rw [Subgroup.inf_relIndex_left]; exact relIndex_ne_zero_of_isOpen hc' ho
end FiniteClasses
end GlobalTheory.Mass
