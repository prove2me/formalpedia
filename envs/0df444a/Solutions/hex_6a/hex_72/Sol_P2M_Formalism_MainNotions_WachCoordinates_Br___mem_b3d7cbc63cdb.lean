-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WachCoordinates_Br___mem_b3d7cbc63cdb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:26:23.004887+00:00
-- url     : https://prove2.me/submissions/04c21520-1291-4612-82da-8e134e390bac

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_43.hex_da.Thm_Formalism_MainNotions_WachCoordinates_Br_p_mem
import Theorems.hex_44.hex_a9.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br___p_68154dda0edf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O : Type} [CommRing O] {Bs : Formalism.ExponentWindows.E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {f : PowerSeries O} (hf : f ∈ PsM Bs) : Bs.φ f ∈ PsM Bs := by
  induction hf using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [φ_p]
    exact p_mem _
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
end Formalism.MainNotions.WachCoordinates.Br
