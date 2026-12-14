-- Prove2me | solution 3 for GlobalTheory.HTCPoly.mem_vanJ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:05:08.772043+00:00
-- url     : https://prove2.me/submissions/3318471b-55e4-4217-812f-50a0ebf4871f

import Mathlib
import Definitions.hex_4d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateWeightGradedStatement
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishAtHodgeTateCocharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.HTCPoly
variable {C n : Type} [Field C] [Fintype n] [DecidableEq n]
variable {Γ : Type} [Group Γ] [MulSemiringAction Γ C]
theorem solution (ρ : Γ →* Matrix.GeneralLinearGroup n C) (P : Matrix n n C)
    (φ : ((n × n) →₀ ℕ) →₀ C) :
    φ ∈ vanJ ρ P ↔ ∀ γ, eval (fun ij : n × n => ((ρ γ : Matrix n n C) * P) ij.1 ij.2)
      (AddMonoidAlgebra.ofCoeff φ : MvPolynomial (n × n) C) = 0 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop) | grind | aesop
