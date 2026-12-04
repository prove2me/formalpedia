-- Prove2me | solution 1 for Formalism.IndefR.Fin.bdd_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:20:29.079649+00:00
-- url     : https://prove2.me/submissions/86f5e8f1-628b-4ab7-bb99-f17a6af5d28a

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_20.hex_83.Thm_Formalism_IndefR_Fin_exists_rat_shift
import Theorems.hex_6a.hex_7b.Thm_Formalism_IndefR_PHeisFC_FD_sub_compact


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
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution {E' : Type*} [NormedAddCommGroup E'] (g : MO S T → E') (hg : Continuous g)
    (hp : ∀ a z, ‖g (ratW T S a + z)‖ = ‖g z‖) : ∃ C, ∀ z, ‖g z‖ ≤ C := by
  obtain ⟨K, hK, hFK⟩ := Formalism.IndefR.PHeisFC.FD_sub_compact T S
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, fun z => ?_⟩
  obtain ⟨a, ha⟩ := exists_rat_shift S T z
  rw [← hp a z]
  exact hC _ (hFK ha)
end Formalism.IndefR.Fin
