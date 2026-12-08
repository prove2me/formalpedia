-- Prove2me | solution 3 for GlobalTheory.GammaAct.tensorEquiv_symm_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:57:13.094072+00:00
-- url     : https://prove2.me/submissions/6ce678d0-5c8f-446d-acdc-ce690f54bd69

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphismStatement
import Definitions.hex_a4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTiltAutomorphismTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GammaAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
variable (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ]
theorem solution (G : PreTilt O p ≃+* PreTilt O p) (a : Ainf p O) (l : Λ) :
    (tensorEquiv Λ G).symm (a ⊗ₜ l) = (wittEquiv G).symm a ⊗ₜ l := by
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
  | (try unfold tensorEquiv; try unfold symm; try unfold wittEquiv; first | rfl | ring | abel | norm_num | simp_all | grind)
