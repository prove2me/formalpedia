-- Prove2me | solution 1 for GlobalTheory.ShFam.ParamTwo.hasPar_wholeSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:27:37.05175+00:00
-- url     : https://prove2.me/submissions/1213607c-09da-49a7-a2e1-05aaa501fe54

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ParamTwo
open GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
namespace GlobalTheory.ShFam.ParamTwo
theorem _root_.solution {E : Type} [Field E] (a : ℕ → Bool) (R : ℝ) {g : ℕ} (k : Fin g ⊕ Fin g) :
    HasPar R (wholeSym (E := E) a (some R) k) := by
  intro b hb
  cases k <;>
    · have := Finsupp.support_single_subset hb
      rw [Finset.mem_singleton] at this
      subst this
      rfl
end GlobalTheory.ShFam.ParamTwo
