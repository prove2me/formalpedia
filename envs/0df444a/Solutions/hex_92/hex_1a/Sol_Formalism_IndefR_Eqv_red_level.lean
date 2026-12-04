-- Prove2me | solution 1 for Formalism.IndefR.Eqv.red_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:40.404648+00:00
-- url     : https://prove2.me/submissions/d2d209bb-515e-4506-8456-d61862cf51a8

import Definitions.hex_0f.hex_b1.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedTheta
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Theorems.hex_14.hex_cc.Thm_Formalism_IndefR_Eqv_redPerp_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {r : ℕ} (C : Matrix (Fin T.rank) (Fin r) D.host.E)
    (μ : Measure (Mx D r S.rank)) (𝓕 : Set (Mx D r S.rank)) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    ∃ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) ∧ ∀ u ∈ U, IsPerpA S T C u →
      u.map (infPart D) = 0 → heisO ψ S T u (Red ψ S T C μ 𝓕 f) = Red ψ S T C μ 𝓕 f := by
  obtain ⟨U, hU, hUf⟩ := hf.level
  refine ⟨U, hU, fun u hu hperp hinf => ?_⟩
  rw [← redPerp_holds ψ S T r C μ 𝓕 u hperp f, hUf u hu hinf]
end Formalism.IndefR.Eqv
