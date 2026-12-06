-- Prove2me | solution 1 for GlobalTheory.T.cartan_skew_hermitian_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:07.143193+00:00
-- url     : https://prove2.me/submissions/8d16596e-d931-422c-a4b7-d718e7c880e5

import Mathlib
import Definitions.hex_98.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanSkewHermitianNormalForm
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_9b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanSkewHermitianNormalFormStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6c.hex_16.Thm_GlobalTheory_CartanFrame_frame
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (M θ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ), star z = -z → z ≠ 0 → (∀ i j, star (M j i) = -M i j) → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsCartan (Complex.I • M) θ → ∃ (ε : Fin n → Bool) (P : Matrix (Fin n) (Fin n) ℂ), IsUnit P ∧ Pᴴ * (z • M.map star) * P = Formalism.REAL.Jm ε ∧ ∃ c : ℂ, c ≠ 0 ∧ P * Formalism.REAL.Jm ε = c • (θ * P) := by
  first | exact @GlobalTheory.CartanFrame.frame | exact GlobalTheory.CartanFrame.frame | (intros; apply GlobalTheory.CartanFrame.frame <;> assumption)
end _root_.GlobalTheory.T
