-- Prove2me | solution 1 for Formalism.IndefR.Fin.heis_shift_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:21:27.127149+00:00
-- url     : https://prove2.me/submissions/1014d058-a6f5-49d6-906e-f5117e5ec3a3

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5a.hex_45.Thm_Formalism_IndefR_Fin_symplOH_add_right
import Theorems.hex_63.hex_ad.Thm_Formalism_IndefR_Fin_symplOH_swap
import Theorems.hex_0f.hex_fa.Thm_Formalism_IndefR_Fin_symplOH_two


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
variable {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {f : MO S T → ℂ} (hf : IsThetaFunO ψ S T f) (w z : MO S T)
    (a : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    ψ (symplOH S T (ratW T S a) w) * heisO ψ S T (w + ratW T S a) f z =
      ψ (symplOH S T z w) * ψ (symplO S T z (ratW T S a)) * f (z + w) := by
  have key : symplOH S T (ratW T S a) w + symplOH S T z (w + ratW T S a) +
      -symplOH S T (ratW T S a) (z + w) = symplOH S T z w + symplO S T z (ratW T S a) := by
    rw [symplOH_add_right, symplOH_add_right, symplOH_swap S T z (ratW T S a), ← symplOH_two]
    ring
  calc ψ (symplOH S T (ratW T S a) w) * heisO ψ S T (w + ratW T S a) f z
      = ψ (symplOH S T (ratW T S a) w) * (ψ (symplOH S T z (w + ratW T S a)) *
          (ψ (-symplOH S T (ratW T S a) (z + w)) * f (z + w))) := by
        show _ * (ψ _ * f (z + (w + ratW T S a))) = _
        rw [show z + (w + ratW T S a) = ratW T S a + (z + w) by abel, hf.1 a (z + w)]
    _ = ψ (symplOH S T (ratW T S a) w + symplOH S T z (w + ratW T S a) +
          -symplOH S T (ratW T S a) (z + w)) * f (z + w) := by
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        ring
    _ = _ := by rw [key, AddChar.map_add_eq_mul]
end Formalism.IndefR.Fin
