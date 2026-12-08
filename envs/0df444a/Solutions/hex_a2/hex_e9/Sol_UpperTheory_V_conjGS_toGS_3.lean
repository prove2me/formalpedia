-- Prove2me | solution 3 for UpperTheory.V.conjGS_toGS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:24:39.872041+00:00
-- url     : https://prove2.me/submissions/7edc0012-5abf-45cd-9de1-614a932d28fe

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
theorem solution (D : LData F Ω l) (h : IsLift τ σ) (g : G F Ω) :
    conjGS D h (toGS Ω _ g) = toGS Ω _ (conjGal h g) := by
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
  | (try unfold conjGS; try unfold toGS; try unfold conjGal; first | rfl | ring | abel | norm_num | simp_all | grind)
