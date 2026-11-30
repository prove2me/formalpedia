-- Prove2me | solution 1 for GlobalTheory.PoincarePotOn.exp_one_le_rComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:24:24.299038+00:00
-- url     : https://prove2.me/submissions/62c655ee-5ca5-40fd-af45-b9f7ba9ba532

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.PoincarePotOn
namespace GlobalTheory.PoincarePotOn
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ}
    (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (hB : IsBoundary A L s D) (i : Fin m) (y : X) : Real.exp 1 ≤ rComp L s i y := by
  have h0 : 0 ≤ normSec (L i) (s i) y := by unfold normSec; positivity
  have h1 : normSec (L i) (s i) y ≤ 1 := (hB i).2.2.2 y
  have h2 : Real.log (normSec (L i) (s i) y ^ 2) ≤ 0 :=
    Real.log_nonpos (by positivity) (pow_le_one₀ h0 h1)
  unfold rComp
  linarith
end GlobalTheory.PoincarePotOn
