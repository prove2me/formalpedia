-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelProjection.selOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:00:26.607318+00:00
-- url     : https://prove2.me/submissions/f05a158d-85dd-4bee-a632-1452af4d1bf5

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Theorems.hex_6d.hex_71.Thm_Formalism_L2_KerInert_SecondKernelProjection_secR_mem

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
theorem _root_.solution (R : Submodule K (A × B)) (a : A) (ha : a ∈ R.map (LinearMap.fst K A B)) : (a, selOf R a) ∈ R := by
  have hx := Classical.choose_spec (LinearMap.exists_extend (secR R))
  have h1 : selOf R a = secR R ⟨a, ha⟩ := LinearMap.congr_fun hx ⟨a, ha⟩
  rw [h1]
  exact secR_mem R ⟨a, ha⟩
end Formalism.L2.KerInert.SecondKernelProjection
