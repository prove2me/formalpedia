-- Prove2me | solution 1 for OpenProblems.QEDE003.keller_trinomial_construction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-29T01:28:33.476135+00:00
-- url     : https://prove2.me/submissions/49187689-24fa-4b21-88c1-5b6f948d9ba2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003
import Definitions.hex_7c.hex_db.Def_QED_E003_TrinomialModel
import Definitions.hex_08.hex_96.Def_QED_E003_KellerLift
import Theorems.hex_30.hex_c8.Thm_OpenProblems_QEDE003_trinomial_parameter_exists
import Theorems.hex_b6.hex_5b.Thm_OpenProblems_QEDE003_kellerLift_isKeller
import Theorems.hex_2a.hex_f3.Thm_OpenProblems_QEDE003_kellerLift_hasTrinomialModel

open OpenProblems.QEDE003

/-- For every `n ≥ 3`, the explicit weighted lift realizes the generic
trinomial as its quotient cover. -/
theorem solution (n : ℕ) (hn : 3 ≤ n) :
    ∃ (F : Fin 3 → Poly3) (α : K3),
      IsKeller F ∧ HasTrinomialModelWith F n α := by
  obtain ⟨lam, hlam⟩ := OpenProblems.QEDE003.trinomial_parameter_exists n hn
  exact ⟨OpenProblems.QEDE003.kellerLift n lam,
    OpenProblems.QEDE003.kellerAlpha n lam,
    OpenProblems.QEDE003.kellerLift_isKeller n hn lam hlam,
    OpenProblems.QEDE003.kellerLift_hasTrinomialModel n hn lam hlam⟩
