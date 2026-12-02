-- Prove2me | solution 1 for GlobalTheory.SW.DblVac.eq_zero_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:25:18.621632+00:00
-- url     : https://prove2.me/submissions/c010e19e-6226-4ad9-836a-9bb5dfc27b7d

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_e0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RelIndexDualSubmoduleInfOfSelfDual
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblVac
namespace GlobalTheory.SW.DblVac
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (P : V → Prop)
    (pa : ∀ x y, P x → P y → P (x + y)) (ps : ∀ (c : ℂ) x, P x → P (c • x)) (B : V → V → ℂ)
    (h1 : ∀ x x' y, P x → P x' → P y → B (x + x') y = B x y + B x' y)
    (h2 : ∀ x y y', P x → P y → P y' → B x (y + y') = B x y + B x y')
    (hs : ∀ (a b : ℂ) x y, P x → P y → B (a • x) (b • y) = a * conj b * B x y)
    (h0 : ∀ x, P x → B x x = 0) {x y : V} (hx : P x) (hy : P y) : B x y = 0 := by
  have hsr : ∀ (b : ℂ) u v, P u → P v → B u (b • v) = conj b * B u v := by
    intro b u v hu hv
    have h' := hs 1 b u v hu hv
    rwa [one_smul, one_mul] at h'
  have hsl : ∀ (a : ℂ) u v, P u → P v → B (a • u) v = a * B u v := by
    intro a u v hu hv
    have h' := hs a 1 u v hu hv
    rwa [one_smul, map_one, mul_one] at h'
  have hIy := ps I y hy
  have hxy := pa x y hx hy
  have hxIy := pa x _ hx hIy
  have e1 := h0 (x + y) hxy
  have e2 := h0 (x + I • y) hxIy
  rw [h1 x y _ hx hy hxy, h2 x x y hx hx hy, h2 y x y hy hx hy, h0 x hx, h0 y hy] at e1
  rw [h1 x (I • y) _ hx hIy hxIy, h2 x x (I • y) hx hx hIy, h2 (I • y) x (I • y) hIy hx hIy,
    h0 x hx, h0 _ hIy, hsr I x y hx hy, hsl I y x hy hx, Complex.conj_I] at e2
  have h2I : (2 * I) * B x y = 0 := by linear_combination I * e1 - e2
  rcases mul_eq_zero.mp h2I with h | h
  · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · exact h
end GlobalTheory.SW.DblVac
