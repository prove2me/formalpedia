-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.StabB.gOf_stabF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:03:20.701152+00:00
-- url     : https://prove2.me/submissions/db542e8e-82ca-4912-ba5d-16b2c71ff816

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds
import Theorems.hex_2f.hex_e0.Thm_PI_UnitaryDimensionFormula_StabB_gOf_isom
import Theorems.hex_a2.hex_46.Thm_PI_UnitaryDimensionFormula_StabB_matOf_spec
import Theorems.hex_67.hex_84.Thm_PI_UnitaryDimensionFormula_StabB_gOf_fix
import Theorems.hex_94.hex_cd.Thm_PI_UnitaryDimensionFormula_StabB_gOf_e
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
theorem _root_.solution (u : D.what₂.Word) (η : Hfin X u) (hη : η ∈ (iotaF X u).range) :
    gOf X (matOf X (η : X.B.I.Gf)) ∈ stabF D (X.Fu u) := by
  have he : ∀ i, gOf X (matOf X (η : X.B.I.Gf)) ((X.Fu u).e i) = (X.Fu u).e i := by
    intro i; rw [X.Fu_e]; exact gOf_e X u η hη i
  refine ⟨gOf_isom X _ (matOf_spec X u η hη).1, fun j => ?_, ?_⟩
  · unfold FlagG.Xa
    rw [Submodule.map_span, Set.image_image]
    congr 1
    exact Set.image_congr fun i _ => he i
  · rw [X.flagZVector]
    exact gOf_fix X u η hη _ (Or.inr rfl)
end PI.UnitaryDimensionFormula.StabB
