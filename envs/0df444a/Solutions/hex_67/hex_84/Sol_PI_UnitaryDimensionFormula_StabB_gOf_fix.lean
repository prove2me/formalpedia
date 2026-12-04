-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.StabB.gOf_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:44:56.773945+00:00
-- url     : https://prove2.me/submissions/8af80d8e-235c-4842-b9b4-34b8f59c80b4

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds
import Theorems.hex_8c.hex_59.Thm_PI_UnitaryDimensionFormula_StabB_crd_gOf
import Theorems.hex_68.hex_8b.Thm_PI_UnitaryDimensionFormula_StabB_crd_injective
import Theorems.hex_25.hex_90.Thm_PI_UnitaryDimensionFormula_StabB_incl_mulVec
import Theorems.hex_1f.hex_19.Thm_PI_UnitaryDimensionFormula_StabB_incl_injective
import Theorems.hex_a2.hex_46.Thm_PI_UnitaryDimensionFormula_StabB_matOf_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.StabB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace PI.UnitaryDimensionFormula.StabB
theorem _root_.solution (u : D.what₂.Word) (η : Hfin X u) (hη : η ∈ (iotaF X u).range) (v : (VS D).V)
    (hv : X.crd v ∈ fixSet X u) : gOf X (matOf X (η : X.B.I.Gf)) v = v := by
  apply crd_injective X
  rw [crd_gOf]
  apply incl_injective X.B.I
  rw [← incl_mulVec, ← (matOf_spec X u η hη).2]
  have hH := η.2
  unfold Hfin at hH
  unfold Formalism.L2.SG.PoincareInHH.HfinS at hH
  exact hH _ hv
end PI.UnitaryDimensionFormula.StabB
