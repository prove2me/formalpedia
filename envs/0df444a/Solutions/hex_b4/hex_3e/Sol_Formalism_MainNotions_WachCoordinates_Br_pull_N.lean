-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.pull_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:44:00.399338+00:00
-- url     : https://prove2.me/submissions/7e230629-7737-4b49-bd53-1bb0eb93cc18

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_dd.hex_56.Thm_Formalism_MainNotions_WachCoordinates_Br_phiIt_N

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
variable (L : Formalism.ExponentWindows.E.Lat Bs n V)
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (hh : ℕ) (h5 : ∀ i, L.P5M i hh) (k : ℕ) :
    ∃ Pr ∈ PsM Bs, ∀ i, ∀ x ∈ L.pull i k, Pr • x ∈ L.N (i + (k : ZMod n)) := by
  obtain ⟨Pr, hPr, h⟩ := phiIt_N L hh h5 k
  refine ⟨Pr, hPr, fun i x hx => ?_⟩
  have : L.pull i k ≤ Formalism.ExponentWindows.E.dv Pr (L.N (i + (k : ZMod n))) := by
    rw [Formalism.ExponentWindows.E.Lat.pull, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact h i u hu
  exact this hx
end Formalism.MainNotions.WachCoordinates.Br
