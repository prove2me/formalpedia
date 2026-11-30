-- Prove2me | solution 1 for GlobalTheory.Mass.FiniteClasses.classMass_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:54:10.370271+00:00
-- url     : https://prove2.me/submissions/180c8c60-5f77-401d-b5f0-b6d8f7e4dcff

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_26.hex_eb.Thm_GlobalTheory_Mass_FiniteClasses_stabOrder_pos
import Theorems.hex_1a.hex_de.Thm_GlobalTheory_Mass_FiniteClasses_inv_card_le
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
theorem _root_.solution (h : FiniteClasses Γ K) : 0 < classMass Γ K :=
  lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast h.stabOrder_pos (DoubleCoset.mk Γ K 1))) (h.inv_card_le 1)
end FiniteClasses
end GlobalTheory.Mass
