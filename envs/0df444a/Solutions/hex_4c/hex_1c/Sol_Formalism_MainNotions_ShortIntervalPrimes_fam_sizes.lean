-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.fam_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:05:07.352979+00:00
-- url     : https://prove2.me/submissions/3be4481f-b530-4b5c-b634-52d3025154a7

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField Filter Topology MeasureTheory
variable {eps : ℝ}
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    (x ^ (2 + 8 * eps - eps / 100) ≤ ((Fm.D x i).R.n : ℝ) ∧
      ((Fm.D x i).R.n : ℝ) ≤ x ^ (2 + 8 * eps + eps / 100)) ∧
    (x ^ (-(eps / 100)) * Real.sqrt (x * x ^ (-(eps / 8))) ≤ ((Fm.D x i).R.m : ℝ) ∧
      ((Fm.D x i).R.m : ℝ) ≤ x ^ (eps / 100) * Real.sqrt (x * x ^ (-(eps / 8)))) ∧
    (x ^ (9 / 2 + 10 * eps - eps / 100) ≤ ((Fm.D x i).R.k : ℝ) ∧
      ((Fm.D x i).R.k : ℝ) ≤ x ^ (9 / 2 + 10 * eps + eps / 100)) := by
  obtain ⟨hN, hM, hK, -⟩ := Fm.sizes x hx i
  have hxx := Fm.L_x x i hx
  have he := Fm.L_eps x i
  unfold SizeN at hN
  unfold SizeM at hM
  unfold SizeK at hK
  unfold szTh at hN hM hK
  unfold Scale.delta1 at hM
  rw [hxx, he] at hN hM hK
  exact ⟨hN, hM, hK⟩
end Formalism.MainNotions.ShortIntervalPrimes
