-- Prove2me | solution 1 for GlobalTheory.SUVol.TamModel.not_isSReps_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:17:46.549641+00:00
-- url     : https://prove2.me/submissions/b7241bd1-dfbe-4e3e-bcd5-e44a0f703595

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_UCls_isKM_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.TamModel
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.UCls.Model GlobalTheory.SUVol
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Up.Definite
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SUVol.TamModel
theorem _root_.solution (G : Matrix (Fin r) (Fin r) E) (L : Set (Fin r → E)) (M : ℕ)
    (s : Empty → Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)) : ¬ IsSReps G L M s := fun h => by
  obtain ⟨j, -⟩ := h.2.2 1 ⟨(isKM_one _ G L M).1, det_one⟩
  exact j.elim
end GlobalTheory.SUVol.TamModel
