-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ioD_Eplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T12:49:08.232428+00:00
-- url     : https://prove2.me/submissions/47c4fdd6-ca7e-4e37-9369-3e23fad210ba

import Definitions.hex_30.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoBlockNeZero
import Definitions.hex_78.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDScalLast
import Theorems.hex_bd.hex_13.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_scalLast
import Theorems.hex_b7.hex_3a.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] (β : GlobalTheory X) (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution :
    ioD O C0 CE1 CE2 mu X β j ((BDk C0 CE1 CE2 mu X β j).Eplus O (r := X.m)) = hTop O X (topEnd X j) := by
  unfold hTop hKey
  rw [Fin.sum_univ_succ]
  unfold BlockData.Eplus scalZ scalS xiVar
  rw [map_add, map_mul, map_sum, ioD_scalLast, ioD_scalLast]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, ioD_end β j 0 (by omega) _ (by rfl), ioD_end β j 1 (by omega) _ (by rfl)]
  rfl
end Formalism.MainNotions.ColumnSystems.Pf
