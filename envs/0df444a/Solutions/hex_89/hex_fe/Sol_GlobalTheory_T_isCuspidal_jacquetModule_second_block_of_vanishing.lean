-- Prove2me | solution 1 for GlobalTheory.T.isCuspidal_jacquetModule_second_block_of_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:08:00.068514+00:00
-- url     : https://prove2.me/submissions/344e1635-f732-4e0f-8c28-3757d39f5a1d

import Mathlib
import Definitions.hex_9e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalJacquetModuleSecondBlockOfVanishing
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_e7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalJacquetModuleSecondBlockOfVanishingStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_42.hex_db.Thm_P2M_GlobalTheory_JacMinCuspGL_isCuspidal_jac__inr_8bd6afc242ab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b n : ℕ) (h : a + b = n) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → (∀ (r t : ℕ) (h' : r + t = n), 0 < t → t < b → Subsingleton (Jacquet π (unipRad k (two (stdSum h'))))) → IsCuspidal (k := k) (n := Fin b) ((jac₂ (stdSum h) π).comp (MonoidHom.inr (GL (Fin a) k) (GL (Fin b) k))) := by
  first | exact @GlobalTheory.JacMinCuspGL.isCuspidal_jac₂_inr | exact GlobalTheory.JacMinCuspGL.isCuspidal_jac₂_inr | (intros; apply GlobalTheory.JacMinCuspGL.isCuspidal_jac₂_inr <;> assumption)
end _root_.GlobalTheory.T
