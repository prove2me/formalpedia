-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.interPoly_prod_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:17:23.96803+00:00
-- url     : https://prove2.me/submissions/f2ba141a-2c56-4239-8a81-e1fc2e50de1c

import Mathlib
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Theorems.hex_fb.hex_fe.Thm_GlobalTheory_ProjVar_Var_interPoly_prod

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F) {κ : Type} (Δ : κ → Y.Dv)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution [Fintype κ] (a : Fin Y.dim → κ → ℤ) :
    Y.interPoly Δ (∏ i, ∑ x, C (a i x : ℝ) * MvPolynomial.X x) = Y.inter fun i => ∑ x, a i x • Δ x := by
  classical
  rw [Fintype.prod_sum, map_sum, ← interForm_apply, MultilinearMap.map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [interForm_apply]
  have e1 : (∏ i, C (a i (p i) : ℝ) * MvPolynomial.X (p i) : MvPolynomial κ ℝ) =
      ((∏ i, a i (p i) : ℤ) : ℝ) • ∏ i, MvPolynomial.X (p i) := by
    rw [Finset.prod_mul_distrib, ← map_prod, C_mul']
    push_cast
    rfl
  rw [e1, map_smul, interPoly_prod, smul_eq_mul]
  rw [show (fun i => a i (p i) • Δ (p i)) = fun i => a i (p i) • (Δ ∘ p) i from rfl, inter_zsmul]
  push_cast
  rfl
end GlobalTheory.ProjVar.Var
