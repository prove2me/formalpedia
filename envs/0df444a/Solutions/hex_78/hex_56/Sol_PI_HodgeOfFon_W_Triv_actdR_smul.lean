-- Prove2me | solution 1 for PI.HodgeOfFon.W.Triv.actdR_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:03:30.218373+00:00
-- url     : https://prove2.me/submissions/b582b109-d7ec-4517-98f5-4bfb0cfed353

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.HodgeOfFon PI.HodgeOfFon.W PI.HodgeOfFon.W.Triv
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
namespace PI.HodgeOfFon.W.Triv
theorem _root_.solution (g : G) (c : Qp) (β : BdR) : PD.actdR g (c • β) = c • PD.actdR g β := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply Qp K BdR c,
    AlgEquiv.commutes]
end PI.HodgeOfFon.W.Triv
