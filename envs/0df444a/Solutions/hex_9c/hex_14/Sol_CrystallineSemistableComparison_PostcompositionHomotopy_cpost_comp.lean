-- Prove2me | solution 1 for CrystallineSemistableComparison.PostcompositionHomotopy.cpost_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:28.967489+00:00
-- url     : https://prove2.me/submissions/f8b24429-0321-42e8-a75d-a787fd641fb9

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
theorem _root_.solution (K : Cx R) {I J L : Cx R} (f : I ⟶ J) (g : J ⟶ L) (n : ℤ) (x : CohomologyClass K I n) :
    cpost K (Cocycle.ofHom (f ≫ g)) n n (add_zero n) x =
      cpost K (Cocycle.ofHom g) n n (add_zero n) (cpost K (Cocycle.ofHom f) n n (add_zero n) x) := by
  obtain ⟨α, rfl⟩ := x.mk_surjective
  rw [cpost_mk, cpost_mk, cpost_mk]
  congr 1
end CrystallineSemistableComparison.PostcompositionHomotopy
