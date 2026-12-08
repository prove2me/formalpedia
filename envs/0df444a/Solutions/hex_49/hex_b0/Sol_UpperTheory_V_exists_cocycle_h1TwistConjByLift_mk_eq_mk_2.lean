-- Prove2me | solution 2 for UpperTheory.V.exists_cocycle_h1TwistConjByLift_mk_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:05:10.402265+00:00
-- url     : https://prove2.me/submissions/da91afa5-e50b-40d2-8e61-7619db8d0c9c

import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open UpperTheory UpperTheory.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable {τ : F ≃+* F} {σ : Ω ≃+* Ω}
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
theorem solution (D : LData F Ω l) (e : ℤ) (h : IsLift τ σ) (z : Z1 (qzTw D e)) :
    ∃ z' : Z1 (qzTw D e), h1TwistConjByLift D e h (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' ∧
      ∀ g, z'.1 g = twScal l σ e • z.1 (conjGS D h g) := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold qzTw; try unfold Submodule.Quotient.mk; try unfold twScal; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
