-- Prove2me | solution 3 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.Vi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:21.31749+00:00
-- url     : https://prove2.me/submissions/4e918e48-d209-4677-a8af-b1e5dfa4728e

import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] (Tt : TateTr ℓ) {r : ℕ}
theorem solution (Vm : Matrix (Fin r) (Fin r) Tt.Om) (w : ℤ_[ℓ]ˣ) (j : ℤ) (t q : Fin r) :
    Tt.Vi Vm w j t q = algebraMap ℤ_[ℓ] Tt.Om ((w ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * Vm q t := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
