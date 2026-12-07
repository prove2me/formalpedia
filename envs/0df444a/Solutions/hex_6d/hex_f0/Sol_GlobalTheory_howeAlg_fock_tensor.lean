-- Prove2me | solution 1 for GlobalTheory.howeAlg_fock_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:41:04.337952+00:00
-- url     : https://prove2.me/submissions/7df15f50-b362-48e8-9225-74fdc388a6f9

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweQuotientFiniteLengthFockPolynomialsStatement
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthTensorProductFactorsStatement
import Definitions.hex_8c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityCharactersFockTensorProduct
import Theorems.hex_e7.hex_32.Thm_GlobalTheory_T_howeQuotientFiniteLength_fockPolynomials
import Theorems.hex_ff.hex_3a.Thm_GlobalTheory_T_howe_finite_length_tensor_product_factors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (T : Type) [Fintype T] [DecidableEq T] (P Q R S : T → ℕ) (x : T → ℂ), HoweAlg (fun w => actAt (V := fun w => Formalism.BasicNotions.TH.Pol (P w) (Q w) (R w) (S w)) w (fockAct2 (P w) (Q w) (R w) (S w))) (tensAny fun w => coinv (P w) (Q w) (R w) (S w) (x w)) := by
  intro T _ _ P Q R S x
  exact GlobalTheory.T.howe_finite_length_tensor_product_factors T (fun w => Formalism.BasicNotions.TH.Pol (P w) (Q w) (R w) (S w)) _ _ (fun w => fockAct2 (P w) (Q w) (R w) (S w)) (fun w => coinv (P w) (Q w) (R w) (S w) (x w)) (fun w => GlobalTheory.T.howeQuotientFiniteLength_fockPolynomials (P w) (Q w) (R w) (S w) (x w))
end GlobalTheory
