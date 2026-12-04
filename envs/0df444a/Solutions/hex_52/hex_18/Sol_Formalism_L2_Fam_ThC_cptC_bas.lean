-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.cptC_bas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:36.054153+00:00
-- url     : https://prove2.me/submissions/564c071f-70ee-4bd7-ad1d-be8b1ed75c21

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Theorems.hex_6a.hex_7a.Thm_Formalism_L2_Fam_ThC_cpt_bas_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (V : HSp D) (hV : V.SigOK) (τ : D.what₂.Tau) (a : Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2)
    (i j : Fin V.rank) : (cptC V τ * (basC V).map (tauE D τ)) a i ≠ 0 → (cptC V τ * (basC V).map (tauE D τ)) a j ≠ 0 → i = j := by
  unfold cptC
  rw [dif_pos hV]
  exact (cpt_bas_ex V hV τ).choose_spec.2 a i j
end Formalism.L2.Fam.ThC
