-- Prove2me | solution 3 for Formalism.DivisionValues.SemilocalBasisHermitianTwistDivisors.mem_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:18:06.739083+00:00
-- url     : https://prove2.me/submissions/a6b18394-b8a4-45df-a843-440dbe87878c

import Mathlib
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.DivisionValues
open Formalism.DivisionValues.SemilocalBasisHermitianTwistDivisors
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem solution (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    x ∈ A w ↔ ∃ (a s : 𝓞 K) (_ : s ∈ Formalism.HermitianLatticesTheory.hcompl (K := K) w.asIdeal),
      x = algebraMap (𝓞 K) K a * (algebraMap (𝓞 K) K s)⁻¹ := by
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
  | (try unfold w.asIdeal; try unfold algebraMap; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
