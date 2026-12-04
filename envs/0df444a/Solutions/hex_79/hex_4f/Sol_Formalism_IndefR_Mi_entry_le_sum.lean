-- Prove2me | solution 1 for Formalism.IndefR.Mi.entry_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:03:31.645579+00:00
-- url     : https://prove2.me/submissions/eff4bac6-6b7d-4c32-8cfe-b2274ef9a2c5

import Definitions.hex_e6.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_Continuous
import Definitions.hex_c6.hex_47.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormInfLeOfEntries
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {D : D7}
namespace Formalism.IndefR.Mi
theorem _root_.solution {m n : ℕ} (f : Fin m → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i : Fin m) (j : Fin n) :
    f i j ≤ ∑ i', ∑ j', f i' j' :=
  (Finset.single_le_sum (fun j' _ => hf i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' => ∑ j', f i' j') (fun i' _ => Finset.sum_nonneg fun j' _ => hf i' j')
      (Finset.mem_univ i))
end Formalism.IndefR.Mi
