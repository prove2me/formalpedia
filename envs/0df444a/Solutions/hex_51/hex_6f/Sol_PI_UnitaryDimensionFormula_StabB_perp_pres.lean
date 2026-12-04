-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.StabB.perp_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:01.894354+00:00
-- url     : https://prove2.me/submissions/1301c272-a02b-4fdc-964d-16fef44ca8b0

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds
import Theorems.hex_a5.hex_24.Thm_PI_UnitaryDimensionFormula_StabB_fix_span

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
variable {T : D.host.E}
namespace PI.UnitaryDimensionFormula.StabB
theorem _root_.solution (F0 : FlagG (VS D) D.R.rS T) (g : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hiso : g ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hg : ∀ a, g (F0.e a) = F0.e a) :
    ∀ y ∈ perpS (VS D) F0.X, g y ∈ perpS (VS D) F0.X := by
  intro y hy
  unfold perpS at hy ⊢
  have hy' : ∀ x ∈ F0.X, (VS D).hT x y = 0 := hy
  have h2 : ∀ x y, (VS D).hT (g x) (g y) = (VS D).hT x y := hiso
  show ∀ x ∈ F0.X, (VS D).hT x (g y) = 0
  intro x hx
  have hgx : g x = x := fix_span F0 g hg x hx
  have h3 := h2 x y
  rw [hgx] at h3
  rw [h3]
  exact hy' x hx
end PI.UnitaryDimensionFormula.StabB
