-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelProjection.secR_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:13:18.120237+00:00
-- url     : https://prove2.me/submissions/dfb6a8c6-362e-4d6e-b848-7bc42db3e43c

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelProjection
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
variable {K A B : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
namespace Formalism.L2.KerInert.SecondKernelProjection
theorem _root_.solution (R : Submodule K (A × B)) (a : R.map (LinearMap.fst K A B)) : ((a : A), secR R a) ∈ R := by
  have hs := Classical.choose_spec (LinearMap.exists_rightInverse_of_surjective (projR R)
    (LinearMap.range_eq_top.2 (projR_surj R)))
  set s := Classical.choose (LinearMap.exists_rightInverse_of_surjective (projR R)
    (LinearMap.range_eq_top.2 (projR_surj R))) with hsdef
  have h1 : projR R (s a) = a := LinearMap.congr_fun hs a
  have h2 : ((s a : R) : A × B).1 = (a : A) := congrArg Subtype.val h1
  have h3 : ((a : A), secR R a) = ((s a : R) : A × B) := Prod.ext h2.symm rfl
  rw [h3]
  exact (s a).2
end Formalism.L2.KerInert.SecondKernelProjection
