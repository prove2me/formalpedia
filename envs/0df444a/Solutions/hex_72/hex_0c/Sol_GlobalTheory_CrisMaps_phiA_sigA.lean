-- Prove2me | solution 1 for GlobalTheory.CrisMaps.phiA_sigA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:45:48.059147+00:00
-- url     : https://prove2.me/submissions/f0ec066a-5e1f-4282-9556-8cfd3817f29d

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Theorems.hex_b1.hex_f2.Thm_GlobalTheory_CrisMaps_phiA_eq
import Theorems.hex_ea.hex_a5.Thm_GlobalTheory_CrisMaps_sigA_eq
import Theorems.hex_4b.hex_e1.Thm_FrobeniusGalois_Bridge_CrisMaps_frob_gal
import Theorems.hex_14.hex_a3.Thm_GlobalTheory_CrisMaps_frob_gal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CrisMaps
theorem _root_.solution (g : Per.Gq l) (x : Per.Acris l) : phiA l (sigA g x) = sigA g (phiA l x) := by
  rw [phiA_eq, sigA_eq]; exact frob_gal g x
end GlobalTheory.CrisMaps
