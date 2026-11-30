-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.Phi_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:01:22.149116+00:00
-- url     : https://prove2.me/submissions/96af2cbd-844e-4e8c-95a1-1cf132ff806c

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Definitions.hex_68.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbTriang
import Definitions.hex_b7.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbAflat
import Theorems.hex_44.hex_a4.Thm_PositivityTheory_HtPt_Rb_Phi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N]
variable {p f n : ℕ} {b : Module.Basis (Fin n) F N} {σ : MulChar F R}
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (l : Fin n × Fin f → R) (i : Fin n) (hl : ∀ j, j.1 < i → l j = 0) (x : N)
    (hx : x ∈ flagSub b i) : Phi C p f b σ l x = 0 := by
  rw [Phi_apply, Finset.sum_eq_zero, map_zero]
  intro j _
  by_cases h : j.1 < i
  · rw [hl j h, zero_mul]
  · have : b.repr x j.1 = 0 := by
      by_contra h0
      exact h (b.repr_support_subset_of_mem_span _ hx (Finsupp.mem_support_iff.2 h0))
    rw [this, MulChar.map_zero, mul_zero]
end PositivityTheory.HtPt.Rb
