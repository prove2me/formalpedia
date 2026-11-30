-- Prove2me | solution 1 for CrystallineSemistableComparison.PostcompositionHomotopy.post_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:11:58.939238+00:00
-- url     : https://prove2.me/submissions/a68aca96-7694-445c-8003-df6e3f2dd12d

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Theorems.hex_64.hex_d9.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_cpost_id
import Theorems.hex_94.hex_30.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_eq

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
theorem _root_.solution (K : Cx R) (F : Shv R) (n : ℤ) (x : HK R K F n) : HK.post R K (𝟙 F) n x = x := by
  rw [post_eq K (𝟙 F) (𝟙 _) (by simp), HomologicalComplex.extendMap_id]
  exact cpost_id K _ n x
end CrystallineSemistableComparison.PostcompositionHomotopy
