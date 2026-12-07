-- Prove2me | solution 2 for GlobalTheory.UnitaryStd.basis_repr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:28.201849+00:00
-- url     : https://prove2.me/submissions/c224b047-74e8-4baa-9605-9cf058e73ec3

import Mathlib
import Definitions.hex_75.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryStd
variable {r g : ℕ}
variable {E : Type} [Field E] [NumberField E] (ρ : 𝓞 E →+* Matrix (Fin r) (Fin r) ℤ) (g : ℕ)
variable {ρ g}
variable (ρ g)
theorem solution (x : Lat ρ g) (p : Fin r × (Fin g ⊕ Fin g)) :
    (basis ρ g).repr x p = Sum.elim (x p.1).1 (x p.1).2 p.2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
