-- Prove2me | solution 1 for GlobalTheory.MemLoc.mu_dvd_of_theta_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:36:00.705886+00:00
-- url     : https://prove2.me/submissions/603669e4-91b4-4c8c-a11a-f8ce0e086283

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero
import Theorems.hex_ec.hex_00.Thm_GlobalTheory_MemLoc_KerAll_dvd_of_step
import Theorems.hex_11.hex_be.Thm_GlobalTheory_MemLoc_KerAll_iter_eq
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_MemLoc_KerAll_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.MemLoc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ e : Per.Fl l, IsEps e → ∀ a : Per.Ainf l, (∀ n : ℕ, Per.θ l ((Per.φA l)^[n] a) = 0) → mu e ∣ a := by
  intro l _ e he a ha
  refine KerAll.dvd_of_step (l : Per.Ainf l) (mu e) (fun a => ∀ n, Per.θ l (KerAll.ph n a) = 0)
    (KerAll.step he) a fun n => ?_
  have := ha n
  rwa [KerAll.iter_eq] at this
end GlobalTheory.MemLoc
