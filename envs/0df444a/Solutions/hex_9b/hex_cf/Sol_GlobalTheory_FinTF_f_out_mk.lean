-- Prove2me | solution 1 for GlobalTheory.FinTF.f_out_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:54:44.156688+00:00
-- url     : https://prove2.me/submissions/cd9920e8-2252-405d-aabe-4987d1b16a93

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem solution {K : Subgroup G} (f : G → ℂ) (hfr : ∀ g, ∀ k ∈ K, f (g * k) = f g) (g : G) :
    f (QuotientGroup.mk g : G ⧸ K).out = f g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [hh]
  exact hfr g h h.2

