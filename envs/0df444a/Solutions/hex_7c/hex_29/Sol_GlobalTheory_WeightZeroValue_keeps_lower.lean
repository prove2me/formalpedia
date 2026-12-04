-- Prove2me | solution 1 for GlobalTheory.WeightZeroValue.keeps_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:31:31.362315+00:00
-- url     : https://prove2.me/submissions/c121d9f5-d0af-4570-9f0a-cdcdc633d71b

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvectionEq
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_WeightZeroSectionValueConjPoint
import Theorems.hex_2f.hex_38.Thm_GlobalTheory_WeightZeroValue_evR_bor
import Theorems.hex_00.hex_45.Thm_GlobalTheory_Frames_frBor_calculus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
namespace GlobalTheory.WeightZeroValue
theorem _root_.solution {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0)
    {g : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ} (h0 : ∀ τ i j, i < j → g τ i j = 0)
    (hd : ∀ τ i, g τ i i ≠ 0) : Keeps σ f g := fun y y' h => by
  let t : Ix Dw → ℂˣ := fun i => match i with
    | none => 1
    | some p => Units.mk0 _ (hd p.1 p.2)
  exact evR_bor (t := t) hf (((frBor_calculus E H Dw l Xo c _ y y' y').1 t).2 ⟨g, h0, fun _ _ => rfl, h⟩)
end GlobalTheory.WeightZeroValue
