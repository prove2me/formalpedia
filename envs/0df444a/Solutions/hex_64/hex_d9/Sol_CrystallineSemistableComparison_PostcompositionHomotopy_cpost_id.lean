-- Prove2me | solution 1 for CrystallineSemistableComparison.PostcompositionHomotopy.cpost_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:32.569593+00:00
-- url     : https://prove2.me/submissions/7cf2d556-99c9-4c0d-b3ad-cb378cf395ea

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Theorems.hex_83.hex_cd.Thm_GlobalTheory_EtC_cpost_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.PostcompositionHomotopy
open GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.PostcompositionHomotopy
theorem _root_.solution (K : Cx R) (I : Cx R) (n : ℤ) (x : CohomologyClass K I n) :
    cpost K (Cocycle.ofHom (𝟙 I)) n n (add_zero n) x = x := by
  obtain ⟨α, rfl⟩ := x.mk_surjective
  rw [cpost_mk]
  congr 1
  all_goals (ext p q hpq; simp [zcomp])
end CrystallineSemistableComparison.PostcompositionHomotopy
