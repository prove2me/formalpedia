-- Prove2me | solution 1 for Formalism.IndefR.Eqv.theta_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:34:48.525943+00:00
-- url     : https://prove2.me/submissions/0e460bc2-061f-4296-8bb8-4438de5369fe

import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_fb.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedContinuous
import Theorems.hex_55.hex_dc.Thm_Formalism_IndefR_Fin_psi_norm
import Theorems.hex_6a.hex_7b.Thm_Formalism_IndefR_PHeisFC_FD_sub_compact
import Theorems.hex_9b.hex_5c.Thm_Formalism_IndefR_PHeisFC_exU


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
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (S T : HSp D) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) : ∃ B : ℝ, ∀ w, ‖f w‖ ≤ B := by
  obtain ⟨K, hK, hFK⟩ := Formalism.IndefR.PHeisFC.FD_sub_compact T S
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.cont.norm.continuousOn)
  refine ⟨B, fun w => ?_⟩
  obtain ⟨g, hg, -⟩ := Formalism.IndefR.PHeisFC.exU T S w
  obtain ⟨γ, hγ⟩ := g.2
  have h1 : f (g +ᵥ w) = ψ (-(symplOH S T (ratW T S γ) w)) * f w := by
    rw [AddSubgroup.vadd_def, vadd_eq_add, ← hγ]
    exact hf.quasi γ w
  have h2 := hB _ (hFK hg)
  rw [h1, norm_mul, Formalism.IndefR.Fin.psi_norm hψ, one_mul, norm_norm] at h2
  exact h2
end Formalism.IndefR.Eqv
