-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.classFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:22:17.140465+00:00
-- url     : https://prove2.me/submissions/6b7b5c31-2fb7-4f79-b9fd-c816715d0dd3

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_f6.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_GammaOneEqProd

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.MainNotions.S.Cnt
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
variable {u : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (cs : ColSys X u what₂) (hR : ColReps hK cs) :
    Formalism.L2.SG.PoincareInHH.Cut.ClassFin X u hK := by
  have hs : Function.Surjective
      (fun ρ : cs.Cl => DoubleCoset.mk (iotaF X u).range (Ku X u hK) (cs.h ρ)) := by
    intro q
    induction q using Quotient.inductionOn' with
    | h h =>
      obtain ⟨ρ, ⟨γ, κ, hh⟩, _⟩ := hR h
      refine ⟨ρ, ?_⟩
      show DoubleCoset.mk _ _ _ = DoubleCoset.mk _ _ _
      rw [DoubleCoset.eq]
      exact ⟨iotaF X u γ, ⟨γ, rfl⟩, κ, κ.2, hh⟩
  exact Finite.of_surjective _ hs
end PI.UnitaryDimensionFormula
