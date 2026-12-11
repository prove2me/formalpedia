-- Prove2me | solution 1 for GlobalTheory.T.dieudonne_modules_free_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:45:59.940945+00:00
-- url     : https://prove2.me/submissions/208a11de-0098-4312-8aa0-4694940fab1c

import Mathlib
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFinite
import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_17.hex_bd.Thm_GlobalTheory_PDivGroup_free_finite_omega_ext_of_isDiscreteValuationRing
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BarsottiTateDieudonne.WittModule → ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (h : (p : R) = 0) (G : PDivGroup p R), Module.Free R G.omega ∧ Module.Finite R G.omega ∧ Module.Free R G.dual.omega ∧ Module.Finite R G.dual.omega ∧ Module.Free R G.VecExt ∧ Module.Finite R G.VecExt ∧ Module.Free R G.RigExt ∧ Module.Finite R G.RigExt := by
  first | exact @GlobalTheory.PDivGroup.free_finite_omega_ext_of_isDiscreteValuationRing | exact GlobalTheory.PDivGroup.free_finite_omega_ext_of_isDiscreteValuationRing | (intros; apply GlobalTheory.PDivGroup.free_finite_omega_ext_of_isDiscreteValuationRing <;> assumption)
end _root_.GlobalTheory.T
