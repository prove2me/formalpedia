-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.mapLF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:54:24.740338+00:00
-- url     : https://prove2.me/submissions/7bbefcb6-cd83-49ba-97f5-0f13509c0903

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Theorems.hex_4e.hex_1d.Thm_Formalism_L2_SG_Pf_Act_flagG_ext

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    {T : D.host.E} (F F' : FlagG (VS D) D.R.rS T) (he : ∀ a, γ (F.e a) = F'.e a) (hz : γ F.z = F'.z) :
    mapLF γ (lf D F) = lf D F' := by
  unfold mapLF
  rw [dif_pos hγ]
  have hfl : Formalism.L2.SG.TermOp.mapFlag γ hγ F = F' := flagG_ext (funext he) hz
  show (⟨Formalism.L2.SG.TermOp.mapFlag γ hγ F, γ F.z⟩ : LFlag (VS D) D.R.rS T) = ⟨F', F'.z⟩
  rw [hfl, hz]
end Formalism.L2.SG.Pf.Act
