-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.indW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:06:14.203719+00:00
-- url     : https://prove2.me/submissions/a6993836-53cd-4669-8a6f-f9cf30eaaa36

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) {c c' : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    {hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT} {hX : ∀ x ∈ F0.X, c x = x}
    {hc' : c' ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT} {hX' : ∀ x ∈ F0.X, c' x = x}
    (h : ⇑(indW F0 c hc hX) = ⇑(indW F0 c' hc' hX')) : ∀ x ∈ perpS (VS D) F0.X, c x - c' x ∈ F0.X := by
  intro x hx
  have h1 := congrFun h (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [indW_mk, indW_mk, Submodule.Quotient.eq] at h1
  exact h1
end Formalism.L2.SG.Pf.FinXP
