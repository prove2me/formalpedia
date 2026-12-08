-- Prove2me | solution 3 for GlobalTheory.HilbChart.mk_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:22:00.293625+00:00
-- url     : https://prove2.me/submissions/3b992fd5-40b3-47ba-bfa5-979bf9166080

import Mathlib
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbChart
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {N r : ℕ}
  (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {S : Type} [CommRing S] [Algebra A S]
theorem solution (J : Ideal (S ⊗[A] B)) (s : S) (y : S ⊗[A] B) :
    Ideal.Quotient.mk J (s • y) = s • Ideal.Quotient.mk J y := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Ideal.Quotient.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
