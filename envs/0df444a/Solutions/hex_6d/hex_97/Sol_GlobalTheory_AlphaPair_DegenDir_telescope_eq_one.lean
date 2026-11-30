-- Prove2me | solution 1 for GlobalTheory.AlphaPair.DegenDir.telescope_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:49:21.712639+00:00
-- url     : https://prove2.me/submissions/2c124310-58f4-49da-8a77-1c9549b9e04c

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection
import Theorems.hex_b1.hex_75.Thm_GlobalTheory_AlphaPair_DegenDir_telescope

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
namespace GlobalTheory.AlphaPair.DegenDir
theorem _root_.solution {Gp R : Type} [CommGroup Gp] [CommRing R] (θ : Gp → Gp → Gp → Rˣ) (x y : Gp) (f : ℕ → Rˣ)
    (w : Rˣ) (t : R) (ht : t ^ 2 = 0) (B : ℕ → R) (β : R)
    (h : ∀ i, (θ (x ^ i) x y * f i * w).val = (1 + t * (B (i + 1) - B i - β)) * (f (i + 1)).val) (p : ℕ)
    (hp : (p : R) = 0) (hf : f p = f 0) (hB : B p = B 0) : cubN θ p 1 x y * w ^ p = 1 := by
  have e := telescope θ x y f w t ht B β h p
  rw [hp, hf, hB, sub_self, zero_mul, sub_zero, mul_zero, add_zero, _root_.one_mul, Units.val_inj,
    mul_right_comm] at e
  exact mul_eq_right.1 e
end GlobalTheory.AlphaPair.DegenDir
