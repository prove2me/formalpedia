-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.card_cl_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:23:39.797538+00:00
-- url     : https://prove2.me/submissions/4ed16c82-d667-4383-94e3-97fe10133ac4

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
theorem _root_.solution (cs : ColSys X u what₂) :
    (Fintype.card cs.Cl : ℝ) = ∑ Λ ∈ what₂, ((fib cs Λ).card : ℝ) := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset cs.Cl)) (t := what₂) (f := cs.lamOf)
    (fun ρ _ => cs.lam_mem ρ)
  rw [Finset.card_univ] at h
  rw [h, Nat.cast_sum]
  rfl
end PI.UnitaryDimensionFormula
