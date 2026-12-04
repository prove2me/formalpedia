-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.StabB.matOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:01:49.275149+00:00
-- url     : https://prove2.me/submissions/b7c57c28-491e-47ca-9feb-448952061188

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds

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
    matOf X (η : X.B.I.Gf) ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J ∧
      X.B.I.fmat (η : X.B.I.Gf) = (matOf X (η : X.B.I.Gf) : Matrix _ _ _).map
        (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) := by
  obtain ⟨γ, rfl⟩ := hη
  have hγ := γ.2
  unfold Gam at hγ
  have h1 := hγ.1
  unfold Formalism.MainNotions.LeviCoordinates.rr_GF at h1
  have h2 : (γ : X.B.I.Ginf × X.B.I.Gf) ∈ X.B.I.GFset := h1
  unfold Formalism.MainNotions.S.AutInst.GFset at h2
  obtain ⟨M, hM, -, hf⟩ := h2
  unfold matOf
  split_ifs with h
  · exact h.choose_spec
  · exact (h ⟨M, hM, hf⟩).elim
end PI.UnitaryDimensionFormula.StabB
