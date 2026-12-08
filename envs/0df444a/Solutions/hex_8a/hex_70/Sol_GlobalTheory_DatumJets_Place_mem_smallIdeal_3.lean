-- Prove2me | solution 3 for GlobalTheory.DatumJets.Place.mem_smallIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:10.500965+00:00
-- url     : https://prove2.me/submissions/edcbb2bd-4665-43ba-8289-74a65fa0ebca

import Mathlib
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypotheses
import Definitions.hex_f3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFacts
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H
noncomputable section
open GlobalTheory GlobalTheory.DatumJets GlobalTheory.DatumJets.Place
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
theorem solution (ι : K →+* ℂ_[p]) (y : 𝓞 K) : y ∈ smallIdeal ι ↔ ‖ι (y : K)‖ < 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
