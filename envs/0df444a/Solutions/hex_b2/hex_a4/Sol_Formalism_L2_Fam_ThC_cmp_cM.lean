-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.cmp_cM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:04:01.992098+00:00
-- url     : https://prove2.me/submissions/751413fb-13e0-46d6-939a-ad71703276a4

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
import Theorems.hex_ca.hex_9e.Thm_Formalism_L2_Fam_ThC_cmpAt_cA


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
variable {V W : HSp D}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (τ : D.what₂.Tau) {m n : ℕ} (M : Matrix (Fin m) (Fin n) (AE D)) :
    (cM M).map (cmpAt D τ) = ((M.map (cmpAt D τ))ᴴ)ᵀ := by
  ext i j
  exact cmpAt_cA τ _
end Formalism.L2.Fam.ThC
