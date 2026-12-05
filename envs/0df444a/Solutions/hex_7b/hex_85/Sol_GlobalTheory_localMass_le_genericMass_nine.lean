-- Prove2me | solution 1 for GlobalTheory.localMass_le_genericMass_nine
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:23.29168+00:00
-- url     : https://prove2.me/submissions/2a45f3cb-42d6-437b-a8e2-b6fb32917e55

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassPairingClassBounds
import Definitions.hex_d6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalMassLeGenericMassConstNine
import Theorems.hex_f8.hex_19.Thm_GlobalTheory_mass_pairingClass_bounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
theorem solution : ∀ k r : ℕ, 4 * r + 7 ≤ k → Formalism.L2.SG.FamDefs.LocalLowerBoundAllCosets k r 9 := by
  intro k r hk F _ _ _ E _ _ _ _ M hM V _ _ H hV P hP R d0 h0 d t ht Y0 hZ
  exact GlobalTheory.mass_pairingClass_bounds M hM H r k P hk hV hP R d0 h0 d t ht Y0 _ rfl hZ _ rfl
